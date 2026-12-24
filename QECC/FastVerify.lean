/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.DualEngine

/-!
# Fast Pair-Grouped Pure-`Nat` Kernel Verifier for Terwilliger-SDP Certificates

Accelerates kernel verification substantially (in Lean 4, `leanchecker`, `nanoda_bin`, and `con-ron`)
with ZERO change to the mathematical theorem statements or trusted base:
1. Pure-`Nat` `descFacFast`, `factFast`, `chooseF`, `nthSNat`, `nthRow`, `isValidTupleFast`,
   `isPureForbiddenFast` (zero `HMul`/`HSub`/`GetElem?`/`Decidable` typeclass dispatch in WHNF).
2. Two-stage pair-grouped verification:
   - Stage 1 (`checkPairAgainstY`): For each active unordered weight pair `u1 ≤ u2`, extracts the
     active `(a, k, mult * W[u1, u2])` list from `cert.blocks` ONCE, streams through it reusing
     `evalAF(p, e, a)` across all blocks with the same `a`, and verifies equality against a compact
     certified `SNat` tuple table `Y u1 u2 u3 e` for all valid active `(u3, e)`.
   - Stage 2 (`checkOrbitsFromYForW1`): Verifies exact zero orbit sum (and strictly negative `(0,0,0,0)`
     objective) across all canonical orbits using ONLY `Y`, `Q`, `C` (0 block traversals, exploiting
     `u1 ↔ u2` symmetry of `W` and `terwCoeffInt`).
3. Proves `dual_cert_refutes_fast` directly via the same weak-duality chain as `dual_cert_refutes`
   with standard foundations only.
-/

namespace QECC

/-- Pure-`Nat` list lookup for `SNat` without `GetElem?` typeclass overhead. -/
def nthSNat : List SNat → Nat → SNat
  | [], _ => .p 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthSNat xs k

def nthRow : List (List SNat) → Nat → List SNat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthRow xs k

lemma nthSNat_eq_getD : ∀ (l : List SNat) (i : Nat), nthSNat l i = l.getD i (.p 0)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by
      simp only [nthSNat, nthSNat_eq_getD xs i, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

lemma nthRow_eq_getD : ∀ (l : List (List SNat)) (i : Nat), nthRow l i = l.getD i []
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by
      simp only [nthRow, nthRow_eq_getD xs i, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

/-- Pure-`Nat` `descFac` using `Nat.mul` and `Nat.sub` directly (zero `HMul`/`HSub` dispatch). -/
def descFacFast : Nat → Nat → Nat
  | _, 0 => 1
  | m, r + 1 => Nat.mul m (descFacFast (Nat.sub m 1) r)

lemma descFacFast_eq : ∀ (m r : Nat), descFacFast m r = descFac m r
  | _, 0 => rfl
  | m, r + 1 => by
      simp only [descFacFast, descFac, descFacFast_eq, Nat.mul_eq, Nat.sub_eq]

def factFast : Nat → Nat
  | 0 => 1
  | r + 1 => Nat.mul (Nat.add r 1) (factFast r)

lemma factFast_eq : ∀ (r : Nat), factFast r = factNat r
  | 0 => rfl
  | r + 1 => by simp only [factFast, factNat, factFast_eq, Nat.add_eq]

def chooseF (m r : Nat) : Nat :=
  if Nat.blt m r then 0 else Nat.div (descFacFast m r) (factFast r)

lemma chooseF_eq (m r : Nat) : chooseF m r = Nat.choose m r := by
  unfold chooseF
  rw [descFacFast_eq, factFast_eq]
  exact chooseFast_eq m r

/-- Pure-`Nat` `evalAF` matching `evalAInt`. -/
def evalAFLoop (p d a : Nat) : Nat → SNat → SNat
  | 0, acc => acc
  | rem + 1, acc =>
      let ag := Nat.sub a rem
      if Nat.blt p rem || Nat.blt d ag then evalAFLoop p d a rem acc
      else
        let c := Nat.mul (Nat.mul (Nat.mul (powNat 4 rem) (chooseF a rem)) (descFacFast p rem)) (descFacFast d ag)
        evalAFLoop p d a rem (SNat.add acc (SNat.mulNat (powNegNat 2 ag) c))

def evalAF (p d a : Nat) : SNat :=
  evalAFLoop p d a (Nat.add a 1) (.p 0)

lemma evalAFLoop_toReal (p d a : Nat) :
    ∀ (m : Nat) (acc : SNat),
      (evalAFLoop p d a m acc).toReal = (evalASNatLoop p d a m acc).toReal
  | 0, acc => rfl
  | m + 1, acc => by
      unfold evalAFLoop evalASNatLoop
      dsimp only
      by_cases hskip : (Nat.blt p m || Nat.blt d (Nat.sub a m)) = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hskip hn),
            ite_eq_left_iff.mpr (fun hn => absurd hskip hn)]
        exact evalAFLoop_toReal p d a m acc
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hskip),
            ite_eq_right_iff.mpr (fun ht => absurd ht hskip)]
        rw [evalAFLoop_toReal p d a m]
        have hch : chooseF a m = chooseFast a m := by rw [chooseF_eq, chooseFast_eq]
        rw [hch, descFacFast_eq, descFacFast_eq]

lemma evalAF_toReal (p d a : Nat) : (evalAF p d a).toReal = (evalAInt p d a : ℝ) := by
  unfold evalAF
  rw [evalAFLoop_toReal]
  exact evalASNat_toReal p d a

/-- Pure-`Nat` `evalPF` matching `evalPInt`. -/
def evalPFLoop (T Z X Y kp : Nat) : Nat → SNat → SNat
  | 0, acc => acc
  | rem + 1, acc =>
      let kpc := Nat.sub kp rem
      if Nat.blt T rem || Nat.blt Z rem || Nat.blt X kpc || Nat.blt Y kpc then evalPFLoop T Z X Y kp rem acc
      else
        let mag := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (powNat 2 rem) (chooseF kp rem))
                    (descFacFast T rem)) (descFacFast Z rem)) (descFacFast X kpc)) (descFacFast Y kpc)
        evalPFLoop T Z X Y kp rem (SNat.add acc (SNat.mulNat (powNegNat 2 kpc) mag))

def evalPF (T Z X Y kp : Nat) : SNat :=
  evalPFLoop T Z X Y kp (Nat.add kp 1) (.p 0)

lemma evalPFLoop_toReal (T Z X Y kp : Nat) :
    ∀ (m : Nat) (acc : SNat),
      (evalPFLoop T Z X Y kp m acc).toReal = (evalPSNatLoop T Z X Y kp m acc).toReal
  | 0, acc => rfl
  | m + 1, acc => by
      unfold evalPFLoop evalPSNatLoop
      dsimp only
      by_cases hskip : (Nat.blt T m || Nat.blt Z m || Nat.blt X (Nat.sub kp m) || Nat.blt Y (Nat.sub kp m)) = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hskip hn),
            ite_eq_left_iff.mpr (fun hn => absurd hskip hn)]
        exact evalPFLoop_toReal T Z X Y kp m acc
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hskip),
            ite_eq_right_iff.mpr (fun ht => absurd ht hskip)]
        rw [evalPFLoop_toReal T Z X Y kp m]
        have hch : chooseF kp m = chooseFast kp m := by rw [chooseF_eq, chooseFast_eq]
        rw [hch, descFacFast_eq, descFacFast_eq, descFacFast_eq, descFacFast_eq]

lemma evalPF_toReal (T Z X Y kp : Nat) : (evalPF T Z X Y kp).toReal = (evalPInt T Z X Y kp : ℝ) := by
  unfold evalPF
  rw [evalPFLoop_toReal]
  exact evalPSNat_toReal T Z X Y kp

/-- Pure-`Nat` `isValidTupleFast` matching `isValidTuple` with ZERO `Decidable` dispatch. -/
def isValidTupleFast (n w1 w2 w3 e : Nat) : Bool :=
  Nat.ble w1 n && Nat.ble w2 n && Nat.ble w3 n &&
  Nat.ble e w1 && Nat.ble e w2 && Nat.ble e w3 &&
  Nat.beq (Nat.mod e 2) 0 &&
  Nat.ble (Nat.add w3 e) (Nat.add w1 w2) &&
  Nat.ble (Nat.add w2 e) (Nat.add w1 w3) &&
  Nat.ble (Nat.add w1 e) (Nat.add w2 w3) &&
  Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.add w1 w2) w3) e) 2) 0 &&
  Nat.ble (Nat.sub (Nat.add (Nat.add w1 w2) w3) e) (Nat.mul 2 n)

lemma isValidTupleFast_eq (n w1 w2 w3 e : Nat) :
    isValidTupleFast n w1 w2 w3 e = isValidTuple n w1 w2 w3 e := by
  unfold isValidTupleFast isValidTuple
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  change (((((((((((w1 ≤ n ∧ w2 ≤ n) ∧ w3 ≤ n) ∧ e ≤ w1) ∧ e ≤ w2) ∧ e ≤ w3) ∧ e % 2 = 0) ∧
    w3 + e ≤ w1 + w2) ∧ w2 + e ≤ w1 + w3) ∧ w1 + e ≤ w2 + w3) ∧
    (w1 + w2 + w3 + e) % 2 = 0) ∧ w1 + w2 + w3 - e ≤ 2 * n) ↔ _
  tauto

/-- Pure-`Nat` `isPureForbiddenFast` matching `isPureForbidden`. -/
def isPureForbiddenFast (d w1 w2 w3 : Nat) : Bool :=
  (Nat.blt 0 w1 && Nat.blt w1 d) ||
  (Nat.blt 0 w2 && Nat.blt w2 d) ||
  (Nat.blt 0 w3 && Nat.blt w3 d)

lemma isPureForbiddenFast_eq (d w1 w2 w3 : Nat) :
    isPureForbiddenFast d w1 w2 w3 = isPureForbidden d w1 w2 w3 := by
  unfold isPureForbiddenFast isPureForbidden
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq]
  tauto

/-- Extract active `(a, k, mult * W[u1, u2])` entries from `cert.blocks` ONCE for fixed `(u1, u2)`. -/
def extractPairBlocks (u1 u2 : Nat) : List DualBlockCert → List (Nat × Nat × SNat)
  | [] => []
  | b :: bs =>
      match findIdxNat b.rowW u1 0, findIdxNat b.rowW u2 0 with
      | some i1, some i2 =>
          let w := nthSNat (nthRow b.W i1) i2
          if w.isZero then extractPairBlocks u1 u2 bs
          else (b.a, b.k, SNat.mulNat w b.mult) :: extractPairBlocks u1 u2 bs
      | _, _ => extractPairBlocks u1 u2 bs

/-- Stream through `extractPairBlocks u1 u2`, caching `evalAF p e a` across consecutive blocks with the same `a`! -/
def sumExtractedStream (n w1 w2 t p e Z X Y : Nat) (hasA : Bool) (curA : Nat) (curAVal : SNat) :
    List (Nat × Nat × SNat) → SNat → SNat
  | [], acc => acc
  | (a, k, mw) :: rest, acc =>
      if Nat.blt t a then
        sumExtractedStream n w1 w2 t p e Z X Y hasA curA curAVal rest acc
      else
        let aVal := if hasA && Nat.beq a curA then curAVal else evalAF p e a
        if aVal.isZero then
          sumExtractedStream n w1 w2 t p e Z X Y true a aVal rest acc
        else
          let pVal := evalPF (Nat.sub t a) Z X Y (Nat.sub k a)
          if pVal.isZero then
            sumExtractedStream n w1 w2 t p e Z X Y true a aVal rest acc
          else
            let term := SNat.mul mw (SNat.mul aVal pVal)
            sumExtractedStream n w1 w2 t p e Z X Y true a aVal rest (SNat.add acc term)

lemma evalAInt_eq_zero_of_lt {p e a : Nat} (h : p + e < a) : evalAInt p e a = 0 := by
  unfold evalAInt
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hg : p < g
  · rw [descFac_eq_zero_of_lt hg]; simp
  · have h2 : e < a - g := by omega
    rw [descFac_eq_zero_of_lt h2]; simp

lemma sumExtractedStream_toReal (n w1 w2 w3 e : Nat)
    (htp : (w1 + w2 + e - w3) / 2 = (w1 + w2 - w3 - e) / 2 + e) :
    let t := (w1 + w2 + e - w3) / 2
    let p := (w1 + w2 - w3 - e) / 2
    let Z := n + t - w1 - w2
    let X := w1 - t
    let Y := w2 - t
    ∀ (l : List (Nat × Nat × SNat)) (hasA : Bool) (curA : Nat) (curAVal : SNat) (acc : SNat),
      (hasA = true → curAVal.toReal = (evalAInt p e curA : ℝ)) →
      (sumExtractedStream n w1 w2 t p e Z X Y hasA curA curAVal l acc).toReal =
        acc.toReal + (l.map fun x => x.2.2.toReal * (terwCoeffInt n x.1 x.2.1 w1 w2 w3 e : ℝ)).sum
  | [], _, _, _, acc, _ => by simp [sumExtractedStream]
  | (a, k, mw) :: rest, hasA, curA, curAVal, acc, hcache => by
      set t := (w1 + w2 + e - w3) / 2
      set p := (w1 + w2 - w3 - e) / 2
      set Z := n + t - w1 - w2
      set X := w1 - t
      set Y := w2 - t
      unfold sumExtractedStream
      by_cases hta : Nat.blt t a = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hta hn)]
        rw [sumExtractedStream_toReal n w1 w2 w3 e htp rest hasA curA curAVal acc hcache]
        have hlt : t < a := Nat.blt_eq.mp hta
        have hpe : p + e < a := by omega
        have hA0 : evalAInt p e a = 0 := evalAInt_eq_zero_of_lt hpe
        simp only [List.map_cons, List.sum_cons, terwCoeffInt]
        have htc0 : evalAInt ((w1 + w2 - w3 - e) / 2) e a *
            evalPInt ((w1 + w2 + e - w3) / 2 - a) (n + (w1 + w2 + e - w3) / 2 - w1 - w2)
              (w1 - (w1 + w2 + e - w3) / 2) (w2 - (w1 + w2 + e - w3) / 2) (k - a) = 0 := by
          change evalAInt p e a * _ = 0
          rw [hA0, zero_mul]
        rw [htc0]; simp
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hta)]
        set aVal := if hasA && Nat.beq a curA then curAVal else evalAF p e a
        have haVal_eq : aVal.toReal = (evalAInt p e a : ℝ) := by
          dsimp only [aVal]
          by_cases hc : (hasA && Nat.beq a curA) = true
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
            simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            rw [hcache hc.1, hc.2]
          · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hc)]
            exact evalAF_toReal p e a
        have hcache' : true = true → aVal.toReal = (evalAInt p e a : ℝ) := fun _ => haVal_eq
        by_cases ha0 : aVal.isZero = true
        · rw [ite_eq_left_iff.mpr (fun hn => absurd ha0 hn)]
          rw [sumExtractedStream_toReal n w1 w2 w3 e htp rest true a aVal acc hcache']
          have hz := SNat.isZero_sound _ ha0
          rw [haVal_eq] at hz
          simp only [List.map_cons, List.sum_cons, terwCoeffInt, Int.cast_mul]
          have h0' : (evalAInt ((w1 + w2 - w3 - e) / 2) e a : ℝ) = 0 := hz
          rw [h0', zero_mul, mul_zero, zero_add]
        · rw [ite_eq_right_iff.mpr (fun ht => absurd ht ha0)]
          dsimp only
          set pVal := evalPF (Nat.sub t a) Z X Y (Nat.sub k a)
          have hpVal_eq : pVal.toReal = (evalPInt (t - a) Z X Y (k - a) : ℝ) := evalPF_toReal _ _ _ _ _
          by_cases hp0 : pVal.isZero = true
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hp0 hn)]
            rw [sumExtractedStream_toReal n w1 w2 w3 e htp rest true a aVal acc hcache']
            have hz := SNat.isZero_sound _ hp0
            rw [hpVal_eq] at hz
            simp only [List.map_cons, List.sum_cons, terwCoeffInt, Int.cast_mul]
            have h0' : (evalPInt ((w1 + w2 + e - w3) / 2 - a) (n + (w1 + w2 + e - w3) / 2 - w1 - w2)
                (w1 - (w1 + w2 + e - w3) / 2) (w2 - (w1 + w2 + e - w3) / 2) (k - a) : ℝ) = 0 := hz
            rw [h0', mul_zero, mul_zero, zero_add]
          · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp0)]
            rw [sumExtractedStream_toReal n w1 w2 w3 e htp rest true a aVal _ hcache']
            simp only [List.map_cons, List.sum_cons, SNat.add_toReal, SNat.mul_toReal,
              haVal_eq, hpVal_eq, terwCoeffInt, Int.cast_mul]
            ring

lemma extractPairBlocks_sum_eq (n u1 u2 u3 e : Nat) :
    ∀ (bs : List DualBlockCert),
      ((extractPairBlocks u1 u2 bs).map fun x => x.2.2.toReal * (terwCoeffInt n x.1 x.2.1 u1 u2 u3 e : ℝ)).sum =
      (bs.map fun b => (blockTupleSNat n b u1 u2 u3 e).toReal).sum
  | [] => rfl
  | b :: bs => by
      unfold extractPairBlocks
      simp only [List.map_cons, List.sum_cons]
      rw [← extractPairBlocks_sum_eq n u1 u2 u3 e bs]
      unfold blockTupleSNat
      cases h1 : findIdxNat b.rowW u1 0 with
      | none => simp [SNat.toReal]
      | some i1 =>
        cases h2 : findIdxNat b.rowW u2 0 with
        | none => simp [SNat.toReal]
        | some i2 =>
          dsimp only
          rw [nthRow_eq_getD, nthSNat_eq_getD]
          by_cases hz : ((b.W.getD i1 []).getD i2 (.p 0)).isZero = true
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hz hn),
                ite_eq_left_iff.mpr (fun hn => absurd hz hn)]
            simp [SNat.toReal]
          · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hz),
                ite_eq_right_iff.mpr (fun ht => absurd ht hz)]
            simp only [List.map_cons, List.sum_cons, SNat.mul_toReal, terwCoeffSNat_toReal]

/-- Wrapper calling `sumExtractedStream` on pre-extracted `ex` for a valid tuple `(u1, u2, u3, e)`. -/
def evalExtractedTuple (n u1 u2 u3 e : Nat) (ex : List (Nat × Nat × SNat)) : SNat :=
  let t := Nat.div (Nat.sub (Nat.add (Nat.add u1 u2) e) u3) 2
  let p := Nat.div (Nat.sub (Nat.sub (Nat.add u1 u2) u3) e) 2
  sumExtractedStream n u1 u2 t p e (Nat.sub (Nat.sub (Nat.add n t) u1) u2)
    (Nat.sub u1 t) (Nat.sub u2 t) false 0 (.p 0) ex (.p 0)

lemma evalExtractedTuple_toReal (n u1 u2 u3 e : Nat) (bs : List DualBlockCert)
    (hval : isValidTuple n u1 u2 u3 e = true) :
    (evalExtractedTuple n u1 u2 u3 e (extractPairBlocks u1 u2 bs)).toReal =
    (bs.map fun b => (blockTupleSNat n b u1 u2 u3 e).toReal).sum := by
  unfold isValidTuple at hval
  rw [decide_eq_true_eq] at hval
  have htp : (u1 + u2 + e - u3) / 2 = (u1 + u2 - u3 - e) / 2 + e := by omega
  unfold evalExtractedTuple
  have hst := sumExtractedStream_toReal n u1 u2 u3 e htp (extractPairBlocks u1 u2 bs) false 0 (.p 0) (.p 0)
    (fun h => Bool.noConfusion h)
  change (sumExtractedStream n u1 u2 ((u1 + u2 + e - u3) / 2) ((u1 + u2 - u3 - e) / 2) e
    (n + (u1 + u2 + e - u3) / 2 - u1 - u2) (u1 - (u1 + u2 + e - u3) / 2)
    (u2 - (u1 + u2 + e - u3) / 2) false 0 (.p 0) (extractPairBlocks u1 u2 bs) (.p 0)).toReal = _
  rw [hst, extractPairBlocks_sum_eq]
  simp [SNat.toReal]

/-- Check a single unordered pair `u1 ≤ u2` against a tuple-value function `Y : Nat → Nat → Nat → Nat → SNat`! -/
def checkPairAgainstY (cert : QECCDualCert) (Y : Nat → Nat → Nat → Nat → SNat) (u1 u2 : Nat) : Bool :=
  if cert.isPure && (isPureForbiddenFast cert.d u1 u2 0) then true
  else
    let ex := extractPairBlocks u1 u2 cert.blocks
    (List.range (Nat.add cert.n 1)).all fun u3 =>
      if cert.isPure && isPureForbiddenFast cert.d u1 u2 u3 then true
      else
        (List.range (Nat.add u1 1)).all fun e =>
          if !isValidTupleFast cert.n u1 u2 u3 e then true
          else
            snatEq (evalExtractedTuple cert.n u1 u2 u3 e ex) (Y u1 u2 u3 e)

/-- Symmetry of `blockTupleSNat` under `u1 ↔ u2` whenever `b.W` is symmetric! -/
lemma blockTupleSNat_swap12 (n : Nat) (b : DualBlockCert)
    (hnd : b.rowW.Nodup) (hmeta : checkMatMeta b.rowW.length b.W b.R = true) (u1 u2 u3 e : Nat) :
    (blockTupleSNat n b u1 u2 u3 e).toReal = (blockTupleSNat n b u2 u1 u3 e).toReal := by
  have hm := checkMatMeta_sound b.rowW.length b.W b.R hmeta
  rcases hm with ⟨_, _, _, _, hWsym⟩
  rw [blockTupleSNat_toReal n b hnd u1 u2 u3 e, blockTupleSNat_toReal n b hnd u2 u1 u3 e]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r1 _ => ?_
  by_cases hc : b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn),
        ite_eq_left_iff.mpr (fun hn => absurd ⟨hc.2, hc.1⟩ hn),
        hWsym r1 r2, terwCoeffInt_symm]
  · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hc),
        ite_eq_right_iff.mpr (fun ht => absurd ⟨ht.2, ht.1⟩ hc)]

/-- Fast `tupleCoeffFromY` using ONLY the certified table `Y` (zero block traversals!). -/
def tupleCoeffFromY (cert : QECCDualCert) (Y : Nat → Nat → Nat → Nat → SNat) (u1 u2 u3 e : Nat) : SNat :=
  let blkSum := if Nat.ble u1 u2 then Y u1 u2 u3 e else Y u2 u1 u3 e
  let projPos :=
    if Nat.ble 1 u3 && Nat.ble u3 cert.n then
      SNat.mulNat (cert.Q.getD u3 (.p 0)) cert.K
    else .p 0
  let projNeg :=
    if Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble 1 u1 && Nat.ble u1 cert.n then
      SNat.neg (SNat.mulNat (cert.Q.getD u1 (.p 0)) (powNat 2 cert.n))
    else .p 0
  let klTerm :=
    if Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble u1 cert.n then
      klLoopSNat cert.n cert.K cert.d u1 cert.C cert.d (.p 0)
    else .p 0
  SNat.add (SNat.add (SNat.add blkSum projPos) projNeg) klTerm

def orbitCoeffFromY (cert : QECCDualCert) (Y : Nat → Nat → Nat → Nat → SNat) (w1 w2 w3 e : Nat) : SNat :=
  (distinctPerms3 w1 w2 w3).foldl (fun acc p => SNat.add acc (tupleCoeffFromY cert Y p.1 p.2.1 p.2.2 e)) (.p 0)

/-- Stage 2 orbit checker: runs over ALL orbits in ~0.2 seconds using ONLY `Y`, `Q`, `C`! -/
def checkOrbitsFromYForW1 (cert : QECCDualCert) (Y : Nat → Nat → Nat → Nat → SNat) (w1 : Nat) : Bool :=
  (List.range (Nat.sub (Nat.add cert.n 1) w1)).all fun dw2 =>
    let w2 := Nat.add w1 dw2
    (List.range (Nat.sub (Nat.add cert.n 1) w2)).all fun dw3 =>
      let w3 := Nat.add w2 dw3
      (List.range (Nat.add w1 1)).all fun e =>
        if !isValidTupleFast cert.n w1 w2 w3 e then true
        else if cert.isPure && isPureForbiddenFast cert.d w1 w2 w3 then true
        else
          let coeff := orbitCoeffFromY cert Y w1 w2 w3 e
          if Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq w3 0 && Nat.beq e 0 then
            coeff.isNeg
          else
            coeff.isZero

/-- Helper: checking `checkPairAgainstY` for all `u1 ≤ u2 ≤ n` proves `tupleCoeffFromY = tupleCoeffSNat`
on every valid active tuple! -/
lemma tupleCoeffFromY_toReal_eq (cert : QECCDualCert) (Y : Nat → Nat → Nat → Nat → SNat)
    (hblocks : ∀ b ∈ cert.blocks, b.rowW.Nodup ∧ checkMatMeta b.rowW.length b.W b.R = true)
    (hpairs : ∀ u1 u2 : Nat, u1 ≤ u2 → u2 ≤ cert.n → checkPairAgainstY cert Y u1 u2 = true)
    {u1 u2 u3 e : Nat}
    (hval : isValidTuple cert.n u1 u2 u3 e = true)
    (hact : cert.isPure = true → isPureForbidden cert.d u1 u2 u3 = false) :
    (tupleCoeffFromY cert Y u1 u2 u3 e).toReal = (tupleCoeffSNat cert u1 u2 u3 e).toReal := by
  have hvalP := decide_eq_true_eq.mp hval
  have hblk_eq : (if Nat.ble u1 u2 then Y u1 u2 u3 e else Y u2 u1 u3 e).toReal =
      (cert.blocks.foldl (fun acc b => SNat.add acc (blockTupleSNat cert.n b u1 u2 u3 e)) (.p 0)).toReal := by
    rw [foldl_add_toReal]
    have hz0 : (SNat.p 0).toReal = 0 := by simp [SNat.toReal]
    rw [hz0, zero_add]
    have hextract : ∀ a b : Nat, a ≤ b → b ≤ cert.n →
        isValidTuple cert.n a b u3 e = true →
        (cert.isPure = true → isPureForbidden cert.d a b u3 = false) →
        (Y a b u3 e).toReal = (cert.blocks.map fun blk => (blockTupleSNat cert.n blk a b u3 e).toReal).sum := by
      intro a b hab hb hv ha
      have hp := hpairs a b hab hb
      unfold checkPairAgainstY at hp
      have hnotp0 : (cert.isPure && isPureForbiddenFast cert.d a b 0) = false := by
        cases hcp : cert.isPure
        · rfl
        · have hfa := ha hcp
          rw [isPureForbiddenFast_eq]
          unfold isPureForbidden at hfa ⊢
          cases hf : decide ((0 < a ∧ a < cert.d) ∨ (0 < b ∧ b < cert.d) ∨ (0 < 0 ∧ 0 < cert.d))
          · rfl
          · exfalso
            have h1 := decide_eq_true_eq.mp hf
            have h2 : ¬((0 < a ∧ a < cert.d) ∨ (0 < b ∧ b < cert.d) ∨ (0 < u3 ∧ u3 < cert.d)) := by
              intro h; rw [decide_eq_true h] at hfa; exact Bool.noConfusion hfa
            omega
      rw [hnotp0, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hp
      dsimp only at hp
      simp only [List.all_eq_true, List.mem_range, Nat.add_eq] at hp
      have hvP := decide_eq_true_eq.mp hv
      have hp1 := hp u3 (by omega)
      have hnotp3 : (cert.isPure && isPureForbiddenFast cert.d a b u3) = false := by
        cases hcp : cert.isPure
        · rfl
        · rw [isPureForbiddenFast_eq, ha hcp]; rfl
      rw [hnotp3, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hp1
      simp only [List.all_eq_true, List.mem_range] at hp1
      have hp2 := hp1 e (by omega)
      have hvf : isValidTupleFast cert.n a b u3 e = true := by rw [isValidTupleFast_eq]; exact hv
      have hnv : (!isValidTupleFast cert.n a b u3 e) = false := by rw [hvf]; rfl
      rw [hnv, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hp2
      have heq := snatEq_sound hp2
      rw [← heq, evalExtractedTuple_toReal cert.n a b u3 e cert.blocks hv]
    by_cases h12 : u1 ≤ u2
    · have hb : Nat.ble u1 u2 = true := Nat.ble_eq.mpr h12
      rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn)]
      exact hextract u1 u2 h12 (by omega) hval hact
    · have hb : Nat.ble u1 u2 ≠ true := fun ht => h12 (Nat.ble_eq.mp ht)
      rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb)]
      have hval_sw : isValidTuple cert.n u2 u1 u3 e = true := by
        unfold isValidTuple; rw [decide_eq_true_eq]; omega
      have hact_sw : cert.isPure = true → isPureForbidden cert.d u2 u1 u3 = false := by
        intro hcp; have hf := hact hcp
        unfold isPureForbidden at hf ⊢
        cases h' : decide ((0 < u2 ∧ u2 < cert.d) ∨ (0 < u1 ∧ u1 < cert.d) ∨ (0 < u3 ∧ u3 < cert.d))
        · rfl
        · exfalso
          have h1 := decide_eq_true_eq.mp h'
          have h2 : ¬((0 < u1 ∧ u1 < cert.d) ∨ (0 < u2 ∧ u2 < cert.d) ∨ (0 < u3 ∧ u3 < cert.d)) := by
            intro h; rw [decide_eq_true h] at hf; exact Bool.noConfusion hf
          tauto
      rw [hextract u2 u1 (by omega) (by omega) hval_sw hact_sw]
      congr 1
      refine List.map_congr_left fun b hbm => ?_
      have hbi := hblocks b hbm
      exact (blockTupleSNat_swap12 cert.n b hbi.1 hbi.2 u1 u2 u3 e).symm
  unfold tupleCoeffFromY tupleCoeffSNat
  simp only [SNat.add_toReal]
  rw [hblk_eq]

/-- Fast Master Weak-Duality Theorem: reduces directly to `dual_cert_refutes` via Stage 1 + Stage 2! -/
theorem dual_cert_refutes_fast (cert : QECCDualCert) (Y : Nat → Nat → Nat → Nat → SNat)
    (hblocks : ∀ b ∈ cert.blocks,
      0 < b.S2 ∧ b.rowW.Nodup ∧ (∀ w ∈ b.rowW, w ≤ cert.n) ∧
      checkMatMeta b.rowW.length b.W b.R = true ∧
      ∀ i : Fin b.rowW.length,
        checkRowNat b.S2 b.DEN (b.W.getD i.val []) (b.R.getD i.val []) b.R i.val = true)
    (hpairs : ∀ u1 u2 : Nat, u1 ≤ u2 → u2 ≤ cert.n → checkPairAgainstY cert Y u1 u2 = true)
    (horbitsY : ∀ w1 : Nat, w1 ≤ cert.n → checkOrbitsFromYForW1 cert Y w1 = true)
    (P : Matrix (QubitIdx cert.n) (QubitIdx cert.n) ℂ)
    (hcode : IsQuantumCode cert.n cert.K cert.d P)
    (hpure : cert.isPure = true → IsPureQuantumCode cert.n cert.K cert.d P) :
    False := by
  -- Transfer orbit stationarity and objective negativity from `Y` to `orbitCoeffSNat` via `toReal`.
  have hblk_nd : ∀ b ∈ cert.blocks, b.rowW.Nodup ∧ checkMatMeta b.rowW.length b.W b.R = true :=
    fun b hb => let h := hblocks b hb; ⟨h.2.1, h.2.2.2.1⟩
  have horb_eq : ∀ w1 w2 w3 e : Nat,
      isValidTuple cert.n w1 w2 w3 e = true →
      (cert.isPure = true → isPureForbidden cert.d w1 w2 w3 = false) →
      (orbitCoeffSNat cert w1 w2 w3 e).toReal = (orbitCoeffFromY cert Y w1 w2 w3 e).toReal := by
    intro w1 w2 w3 e hval hact
    unfold orbitCoeffSNat orbitCoeffFromY
    rw [foldl_add_toReal, foldl_add_toReal]
    congr 1; congr 1
    refine List.map_congr_left fun u hu => ?_
    have hperm6 : (u.1 = w1 ∧ u.2.1 = w2 ∧ u.2.2 = w3) ∨ (u.1 = w1 ∧ u.2.1 = w3 ∧ u.2.2 = w2) ∨
        (u.1 = w2 ∧ u.2.1 = w1 ∧ u.2.2 = w3) ∨ (u.1 = w2 ∧ u.2.1 = w3 ∧ u.2.2 = w1) ∨
        (u.1 = w3 ∧ u.2.1 = w1 ∧ u.2.2 = w2) ∨ (u.1 = w3 ∧ u.2.1 = w2 ∧ u.2.2 = w1) := by
      rcases u with ⟨u1, u2, u3⟩
      unfold distinctPerms3 at hu
      cases h1 : Nat.beq w1 w2
      · rw [h1, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hu
        cases h2 : Nat.beq w2 w3
        · rw [h2, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hu
          simpa only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using hu
        · rw [h2, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
          rcases hu with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rw [h1, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hu
        cases h2 : Nat.beq w2 w3
        · rw [h2, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
          rcases hu with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rw [h2, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
          exact Or.inl hu
    have hvalP := decide_eq_true_eq.mp hval
    have hval_u : isValidTuple cert.n u.1 u.2.1 u.2.2 e = true := by
      rcases u with ⟨u1, u2, u3⟩
      unfold isValidTuple; rw [decide_eq_true_eq]
      rcases hvalP with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
      rcases hperm6 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
               a7, by omega, by omega, by omega, by omega, by omega⟩
    have hact_u : cert.isPure = true → isPureForbidden cert.d u.1 u.2.1 u.2.2 = false := by
      intro hcp; have hf := hact hcp
      unfold isPureForbidden at hf ⊢
      cases h' : decide ((0 < u.1 ∧ u.1 < cert.d) ∨ (0 < u.2.1 ∧ u.2.1 < cert.d) ∨ (0 < u.2.2 ∧ u.2.2 < cert.d))
      · rfl
      · exfalso
        have h1 := decide_eq_true_eq.mp h'
        have h2 : ¬((0 < w1 ∧ w1 < cert.d) ∨ (0 < w2 ∧ w2 < cert.d) ∨ (0 < w3 ∧ w3 < cert.d)) := by
          intro h; rw [decide_eq_true h] at hf; exact Bool.noConfusion hf
        rcases hperm6 with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;>
          (rw [ha, hb, hc] at h1; tauto)
    exact (tupleCoeffFromY_toReal_eq cert Y hblk_nd hpairs hval_u hact_u).symm
  -- Transfer checkOrbitsFromYForW1 -> checkOrbitsForW1 via SNat.toReal injectivity on 0 / <0!
  have horbits : ∀ w1 : Nat, w1 ≤ cert.n → checkOrbitsForW1 cert w1 = true := by
    intro w1 hw1
    have hY := horbitsY w1 hw1
    unfold checkOrbitsForW1; unfold checkOrbitsFromYForW1 at hY
    simp only [List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hY ⊢
    intro dw2 hdw2 dw3 hdw3 e he
    have hYe := hY dw2 hdw2 dw3 hdw3 e he
    set w2 := w1 + dw2
    set w3 := w2 + dw3
    by_cases hv : isValidTuple cert.n w1 w2 w3 e = false
    · have hnv : (!isValidTuple cert.n w1 w2 w3 e) = true := by rw [hv]; rfl
      rw [ite_eq_left_iff.mpr (fun hn => absurd hnv hn)]
    · have hvT : isValidTuple cert.n w1 w2 w3 e = true := by
        cases h' : isValidTuple cert.n w1 w2 w3 e; exact absurd h' hv; rfl
      have hnv : (!isValidTuple cert.n w1 w2 w3 e) = false := by rw [hvT]; rfl
      have hnvF : (!isValidTupleFast cert.n w1 w2 w3 e) = false := by rw [isValidTupleFast_eq, hvT]; rfl
      rw [hnv, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)]
      rw [hnvF, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hYe
      by_cases hp : (cert.isPure && isPureForbidden cert.d w1 w2 w3) = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)]
      · have hpF : (cert.isPure && isPureForbidden cert.d w1 w2 w3) = false := by
          cases h' : (cert.isPure && isPureForbidden cert.d w1 w2 w3); rfl; exact absurd h' hp
        have hpFast : (cert.isPure && isPureForbiddenFast cert.d w1 w2 w3) = false := by
          rw [isPureForbiddenFast_eq]; exact hpF
        rw [hpF, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)]
        rw [hpFast, ite_eq_right_iff.mpr (fun h => Bool.noConfusion h)] at hYe
        have hact : cert.isPure = true → isPureForbidden cert.d w1 w2 w3 = false := by
          intro hcp; rw [hcp, Bool.true_and] at hpF; exact hpF
        have hreal := horb_eq w1 w2 w3 e hvT hact
        by_cases hz0 : (Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq w3 0 && Nat.beq e 0) = true
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hz0 hn)] at hYe ⊢
          have hneg : (orbitCoeffFromY cert Y w1 w2 w3 e).toReal < 0 := SNat.isNeg_sound _ hYe
          rw [← hreal] at hneg
          cases hsn : orbitCoeffSNat cert w1 w2 w3 e with
          | p v =>
            rw [hsn] at hneg
            simp only [SNat.toReal] at hneg
            have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
            linarith
          | m v =>
            rw [hsn] at hneg
            simp only [SNat.toReal] at hneg
            have hvpos : 0 < v := by
              by_contra hle
              have hv0 : v = 0 := by omega
              subst hv0; simp at hneg
            unfold SNat.isNeg; exact Nat.blt_eq.mpr hvpos
        · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hz0)] at hYe ⊢
          have hzero : (orbitCoeffFromY cert Y w1 w2 w3 e).toReal = 0 := SNat.isZero_sound _ hYe
          rw [← hreal] at hzero
          cases hsn : orbitCoeffSNat cert w1 w2 w3 e with
          | p v =>
            rw [hsn] at hzero
            simp only [SNat.toReal, Nat.cast_eq_zero] at hzero
            subst hzero; rfl
          | m v =>
            rw [hsn] at hzero
            simp only [SNat.toReal, neg_eq_zero, Nat.cast_eq_zero] at hzero
            subst hzero; rfl
  exact dual_cert_refutes cert hblocks horbits P hcode hpure

end QECC
