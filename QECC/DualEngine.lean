/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import QECC.TerwilligerPSD
public import QECC.CholeskyNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pure-Nat Weak-Duality Contradiction Engine for Quantum Error-Correcting Codes

Combines:
1. `choleskyNat_frob_nonneg`: proves $\sum_{i,j} W_{ij} E_{ij} \ge 0$ directly from
   `CholeskyNat` (`S2 * W = DEN * R * Rᵀ + D` with diagonally dominant `D`; `DEN = 1` across shipped certificates) and quadratic-form PSD of `E`,
   requiring zero spectral theory or eigenvalue decomposition;
2. `SNat`-based pure-`Nat` orbit stationarity verifier `orbitCoeffSNat` / `checkOrbitsForW1`
   checking exact zero stationarity on every active canonical orbit `o ≠ (0, 0, 0, 0)` and
   strict negativity of the objective coefficient on `(0, 0, 0, 0)`;
3. `dual_cert_refutes`: derives `False` directly from `IsQuantumCode n K d Π` (or
   `IsPureQuantumCode n K d Π` when `pure = true`) and the verified pure-`Nat`
   certificate checks.
-/

@[expose] public section

namespace QECC

open scoped BigOperators

/-! ### Part 1: Elementary CholeskyNat Frobenius Inner-Product Positivity (Zero Spectral Theory!) -/

/-- Exact signed-magnitude `SNat` addition, subtraction, multiplication, and comparison in pure `Nat`. -/
@[inline] def SNat.neg : SNat → SNat
  | .p n => .m n
  | .m n => .p n

@[inline] def SNat.add : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.add a b)
  | .m a, .m b => .m (Nat.add a b)
  | .p a, .m b => if Nat.ble b a then .p (Nat.sub a b) else .m (Nat.sub b a)
  | .m a, .p b => if Nat.ble a b then .p (Nat.sub b a) else .m (Nat.sub a b)

@[inline] def SNat.mul : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.mul a b)
  | .m a, .m b => .p (Nat.mul a b)
  | .p a, .m b => .m (Nat.mul a b)
  | .m a, .p b => .m (Nat.mul a b)

@[inline] def SNat.mulNat (s : SNat) (k : Nat) : SNat :=
  match s with
  | .p a => .p (Nat.mul a k)
  | .m a => .m (Nat.mul a k)

@[inline] def SNat.ofInt (z : ℤ) : SNat :=
  if 0 ≤ z then .p z.toNat else .m (-z).toNat

@[inline] def SNat.isZero : SNat → Bool
  | .p n => Nat.beq n 0
  | .m n => Nat.beq n 0

@[inline] def SNat.isNeg : SNat → Bool
  | .p _ => false
  | .m n => Nat.blt 0 n

lemma SNat.neg_toReal (x : SNat) : x.neg.toReal = -x.toReal := by
  cases x <;> simp [SNat.neg, SNat.toReal]

lemma SNat.add_toReal (x y : SNat) : (SNat.add x y).toReal = x.toReal + y.toReal := by
  cases x with
  | p a =>
    cases y with
    | p b => simp [SNat.add, SNat.toReal, Nat.add_eq]
    | m b =>
      unfold SNat.add
      by_cases h : b ≤ a
      · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]; ring
      · have hlt : a < b := Nat.lt_of_not_ge h
        have hb : Nat.ble b a = false := by
          cases h' : Nat.ble b a
          · rfl
          · exact absurd (Nat.ble_eq.mp h') h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt.le]; ring
  | m a =>
    cases y with
    | p b =>
      unfold SNat.add
      by_cases h : a ≤ b
      · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
        simp only [hb, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub h]; ring
      · have hlt : b < a := Nat.lt_of_not_ge h
        have hb : Nat.ble a b = false := by
          cases h' : Nat.ble a b
          · rfl
          · exact absurd (Nat.ble_eq.mp h') h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hlt.le]; ring
    | m b => simp [SNat.add, SNat.toReal, Nat.add_eq]; ring

lemma SNat.mul_toReal (x y : SNat) : (SNat.mul x y).toReal = x.toReal * y.toReal := by
  cases x <;> cases y <;> simp [SNat.mul, SNat.toReal, Nat.mul_eq]

lemma SNat.mulNat_toReal (x : SNat) (k : Nat) : (SNat.mulNat x k).toReal = x.toReal * (k : ℝ) := by
  cases x <;> simp [SNat.mulNat, SNat.toReal, Nat.mul_eq]

lemma SNat.ofInt_toReal (z : ℤ) : (SNat.ofInt z).toReal = (z : ℝ) := by
  unfold SNat.ofInt
  split_ifs with h
  · simp only [SNat.toReal]
    have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h
    exact_mod_cast h1
  · simp only [SNat.toReal]
    have hneg : 0 ≤ -z := by omega
    have h1 : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg hneg
    have h2 : ((-z).toNat : ℝ) = ((-z : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith

lemma SNat.isZero_sound (x : SNat) (h : x.isZero = true) : x.toReal = 0 := by
  cases x <;> simp [SNat.isZero, SNat.toReal, Nat.beq_eq] at h ⊢ <;> simp [h]

lemma SNat.isNeg_sound (x : SNat) (h : x.isNeg = true) : x.toReal < 0 := by
  cases x with
  | p n => simp [SNat.isNeg] at h
  | m n =>
    simp only [SNat.isNeg, Nat.blt_eq] at h
    simp only [SNat.toReal]
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h
    linarith

/-- Symmetric diagonally dominant matrix `D` has nonnegative Frobenius product with any PSD `E`. -/
lemma diagDom_frob_nonneg {m : Nat} (D E : Fin m → Fin m → ℝ)
    (hDsym : ∀ i j, D i j = D j i)
    (hEsym : ∀ i j, E i j = E j i)
    (hEpsd : ∀ v : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, v i * v j * E i j)
    (hdom : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |D i j| ≤ D i i) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, D i j * E i j := by
  -- Helper: E i i ≥ 0 and |2 * E i j| ≤ E i i + E j j (i.e. E i i + E j j ± 2 E i j ≥ 0)
  have hE_diag : ∀ i : Fin m, 0 ≤ E i i := by
    intro i
    have h := hEpsd (fun k => if k = i then 1 else 0)
    simpa [Finset.sum_ite_eq'] using h
  have hE_pair : ∀ (i j : Fin m) (s : ℝ), s = 1 ∨ s = -1 →
      0 ≤ E i i + E j j + 2 * s * E i j := by
    intro i j s hs
    by_cases hij : i = j
    · subst hij
      rcases hs with rfl | rfl
      · linarith [hE_diag i]
      · linarith
    · have h := hEpsd (fun k => if k = i then 1 else if k = j then s else 0)
      have hexp : ∑ a : Fin m, ∑ b : Fin m,
          (if a = i then (1 : ℝ) else if a = j then s else 0) *
          (if b = i then (1 : ℝ) else if b = j then s else 0) * E a b =
          E i i + s * E i j + s * E j i + s * s * E j j := by
        have hrow : ∀ a : Fin m,
            ∑ b : Fin m, (if a = i then (1 : ℝ) else if a = j then s else 0) *
              (if b = i then (1 : ℝ) else if b = j then s else 0) * E a b =
            (if a = i then (1 : ℝ) else if a = j then s else 0) * (E a i + s * E a j) := by
          intro a
          have hb : ∑ b : Fin m,
              (if b = i then (1 : ℝ) else if b = j then s else 0) * E a b =
              E a i + s * E a j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hi_term : (if i = i then (1 : ℝ) else if i = j then s else 0) * E a i = E a i := by simp
            rw [hi_term]
            congr 1
            have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_mem]
            have hj_term : (if j = i then (1 : ℝ) else if j = j then s else 0) * E a j = s * E a j := by
              simp [Ne.symm hij]
            rw [hj_term]
            have hrest : ∑ b ∈ (Finset.univ.erase i).erase j,
                (if b = i then (1 : ℝ) else if b = j then s else 0) * E a b = 0 := by
              refine Finset.sum_eq_zero fun b hb => ?_
              simp only [Finset.mem_erase] at hb
              simp [hb.1, hb.2.1]
            rw [hrest, add_zero]
          calc ∑ b : Fin m, (if a = i then (1 : ℝ) else if a = j then s else 0) *
                (if b = i then (1 : ℝ) else if b = j then s else 0) * E a b
              = (if a = i then (1 : ℝ) else if a = j then s else 0) *
                ∑ b : Fin m, (if b = i then (1 : ℝ) else if b = j then s else 0) * E a b := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            _ = _ := by rw [hb]
        simp_rw [hrow]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
            (if a = i then (1 : ℝ) else if a = j then s else 0) * (E a i + s * E a j) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          simp only [Finset.mem_erase] at ha
          simp [ha.1, ha.2.1]
        rw [hrest, add_zero]
        simp only [↓reduceIte, Ne.symm hij]
        ring
      rw [hexp, hEsym j i] at h
      rcases hs with rfl | rfl <;> linarith
  -- Bound each off-diagonal term: D i j * E i j ≥ -|D i j| * (E i i + E j j) / 2
  have hoff : ∀ i j : Fin m, -((|D i j| * E i i + |D i j| * E j j) / 2) ≤ D i j * E i j := by
    intro i j
    by_cases hpos : 0 ≤ D i j
    · rw [abs_of_nonneg hpos]
      have hp := hE_pair i j 1 (Or.inl rfl)
      nlinarith
    · push Not at hpos
      rw [abs_of_neg hpos]
      have hm := hE_pair i j (-1) (Or.inr rfl)
      nlinarith
  -- Split ∑_{i,j} D i j * E i j into diagonal + off-diagonal
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, D i j * E i j =
      (∑ i : Fin m, D i i * E i i) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, D i j * E i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hsplit]
  have hsum_off : -(∑ i : Fin m, (∑ j ∈ Finset.univ.erase i, |D i j|) * E i i) ≤
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, D i j * E i j := by
    have h1 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          -((|D i j| * E i i + |D i j| * E j j) / 2) ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, D i j * E i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hoff i j
    have hsym_sum : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |D i j| * E j j =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |D i j| * E i i := by
      have hite : ∀ (g : Fin m → Fin m → ℝ),
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g i j =
          ∑ i : Fin m, ∑ j : Fin m, if j ≠ i then g i j else 0 := by
        intro g
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp
      rw [hite, hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Ne.symm hij, hDsym i j]
    have hcalc : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          -((|D i j| * E i i + |D i j| * E j j) / 2) =
        -(∑ i : Fin m, (∑ j ∈ Finset.univ.erase i, |D i j|) * E i i) := by
      have hdiv : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            -((|D i j| * E i i + |D i j| * E j j) / 2) =
          -(1 / 2 : ℝ) * ((∑ j ∈ Finset.univ.erase i, |D i j| * E i i) +
                          (∑ j ∈ Finset.univ.erase i, |D i j| * E j j)) := by
        intro i
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hdiv, ← Finset.mul_sum, Finset.sum_add_distrib, hsym_sum]
      have hmul : ∑ i : Fin m, (∑ j ∈ Finset.univ.erase i, |D i j|) * E i i =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |D i j| * E i i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      rw [hmul]; ring
    linarith
  have hdiag_ge : ∑ i : Fin m, (∑ j ∈ Finset.univ.erase i, |D i j|) * E i i ≤
      ∑ i : Fin m, D i i * E i i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdom i) (hE_diag i)
  linarith

/-- Frobenius inner product of any `CholeskyNat`-certified matrix `W` with any PSD matrix `E` is `≥ 0`! -/
theorem choleskyNat_frob_nonneg {S2 DEN m : Nat} (hS2 : 0 < S2)
    (W R : List (List SNat))
    (hmeta : checkMatMeta m W R = true)
    (hrows : ∀ i : Fin m, checkRowNat S2 DEN (W.getD i.val []) (R.getD i.val []) R i.val = true)
    (E : Fin m → Fin m → ℝ)
    (hEsym : ∀ i j, E i j = E j i)
    (hEpsd : ∀ v : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, v i * v j * E i j) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, matEntry W i.val j.val * E i j := by
  have hm := checkMatMeta_sound m W R hmeta
  rcases hm with ⟨hWlen, hRlen, hWrows, hRrows, hWsym⟩
  -- Define residual D i j = S2 * W_{i,j} - DEN * (R Rᵀ)_{i,j}
  let D : Fin m → Fin m → ℝ := fun i j => resEntry S2 DEN W R i.val j.val
  have hDsym : ∀ i j, D i j = D j i := fun i j => by
    simp only [D, resEntry, hWsym i j, dotReal_comm]
  -- Extract diagonal dominance of D from checkRowNat_sound!
  have hdom : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |D i j| ≤ D i i := by
    intro i
    have hchk := checkRowNat_sound S2 DEN W R i.val
      (by omega) (by omega) (by have := hWrows i; omega) (hrows i)
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, |D i j| =
        ∑ j : Fin W.length, if j.val = i.val then 0 else |resEntry S2 DEN W R i.val j.val| := by
      have heq1 : ∑ j ∈ Finset.univ.erase i, |D i j| =
          ∑ j : Fin m, if j.val = i.val then 0 else |resEntry S2 DEN W R i.val j.val| := by
        have hf : Finset.univ.erase i = Finset.univ.filter (fun j : Fin m => j ≠ i) := by
          ext j; simp
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · simp [hj]
        · have hne : j.val ≠ i.val := fun hv => hj (Fin.ext hv)
          simp [hj, hne, D]
      rw [heq1]
      exact Finset.sum_equiv (Fin.castOrderIso hWlen.symm).toEquiv (fun _ => by simp) fun j _ => by simp
    rw [hsum_eq]
    exact hchk
  -- Term 1: ∑_{i,j} (R Rᵀ)_{i,j} * E_{i,j} ≥ 0
  have hRR : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, dotReal (R.getD i.val []) (R.getD j.val []) * E i j := by
    have hdot : ∀ i j : Fin m,
        dotReal (R.getD i.val []) (R.getD j.val []) =
        ∑ c : Fin m, getSNatR (R.getD i.val []) c.val * getSNatR (R.getD j.val []) c.val := by
      intro i j
      exact dotReal_eq_sum_fin (R.getD i.val []) (R.getD j.val []) m (hRrows i)
    simp_rw [hdot, Finset.sum_mul]
    have hswap : ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin m,
          getSNatR (R.getD i.val []) c.val * getSNatR (R.getD j.val []) c.val * E i j =
        ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m,
          getSNatR (R.getD i.val []) c.val * getSNatR (R.getD j.val []) c.val * E i j := by
      trans (∑ i : Fin m, ∑ c : Fin m, ∑ j : Fin m,
          getSNatR (R.getD i.val []) c.val * getSNatR (R.getD j.val []) c.val * E i j)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    exact Finset.sum_nonneg fun c _ => hEpsd (fun i => getSNatR (R.getD i.val []) c.val)
  -- Term 2: ∑_{i,j} D_{i,j} * E_{i,j} ≥ 0
  have hD : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, D i j * E i j :=
    diagDom_frob_nonneg D E hDsym hEsym hEpsd hdom
  -- Combine: S2 * ∑ W_{i,j} E_{i,j} = DEN * ∑ (R Rᵀ)_{i,j} E_{i,j} + ∑ D_{i,j} E_{i,j} ≥ 0
  have hcomb : (S2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, matEntry W i.val j.val * E i j =
      (DEN : ℝ) * (∑ i : Fin m, ∑ j : Fin m, dotReal (R.getD i.val []) (R.getD j.val []) * E i j) +
      (∑ i : Fin m, ∑ j : Fin m, D i j * E i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [D, resEntry]; ring
  have hS2pos : (0 : ℝ) < (S2 : ℝ) := Nat.cast_pos.mpr hS2
  have hDENnn : (0 : ℝ) ≤ (DEN : ℝ) := Nat.cast_nonneg DEN
  have hDENRR : 0 ≤ (DEN : ℝ) * ∑ i : Fin m, ∑ j : Fin m, dotReal (R.getD i.val []) (R.getD j.val []) * E i j :=
    mul_nonneg hDENnn hRR
  nlinarith

/-! ### Part 2: Terwilliger Block Symmetry & Dual Certificate Data Structure -/

lemma terwCoeffInt_symm (n a k w1 w2 w3 e : Nat) :
    terwCoeffInt n a k w1 w2 w3 e = terwCoeffInt n a k w2 w1 w3 e := by
  unfold terwCoeffInt
  dsimp only
  have h1 : w1 + w2 + e - w3 = w2 + w1 + e - w3 := by omega
  have h2 : w1 + w2 - w3 - e = w2 + w1 - w3 - e := by omega
  rw [h1, h2]
  congr 1
  unfold evalPInt
  refine Finset.sum_congr rfl fun c _ => ?_
  have h3 : n + (w2 + w1 + e - w3) / 2 - w1 - w2 = n + (w2 + w1 + e - w3) / 2 - w2 - w1 := by omega
  rw [h3]
  ring

/-- Concrete block entry in a rational Terwilliger dual certificate. -/
structure DualBlockCert where
  a : Nat
  k : Nat
  rowW : List Nat
  mult : Nat           -- positive integer block scale factor `blockMult(a, k) = 2^{2n-a-k} (n+a-2k)!`
  W : List (List SNat) -- integer symmetric matrix (all entries multiplied by common denom)
  R : List (List SNat) -- integer Cholesky factor for `CholeskyNat`
  S2 : Nat             -- Cholesky scale squared `S^2 > 0`
  DEN : Nat            -- dummy/denom param for `checkRowNat`

/-- Complete integer-scaled Terwilliger dual certificate for `((n, K, d))_2` (general or pure).
All rational coefficients have been cleared by a single common positive integer denominator,
with `K` and `2^n` absorbed cleanly into the KL and projector integer weights:
- Block term: `∑ b, (b.mult : ℝ) * ∑ u, ∑ v, matEntry b.W u v * E^{(b)}_{u,v}`
- KL term: `∑ j < d, C_j * (K * ∑_i K_j(i;n) A_i - 2^n * A_j)`
  (Notice multiplying KL by `2^n` makes EVERY KL coefficient a PURE INTEGER!!)
- Projector term: `∑ k ∈ 1..n, Q_k * (K * ∑_{w1,w2,e} matWeight4(w1,w2,k,e) - 2^n * A_k)`
  (Notice multiplying Projector by `K` makes EVERY Projector coefficient a PURE INTEGER!!) -/
structure QECCDualCert where
  n : Nat
  K : Nat
  d : Nat
  isPure : Bool
  blocks : List DualBlockCert
  C : List SNat   -- length d: C_j for 0 ≤ j < d (multiplies `K * ∑ K_j(i;n) A_i - 2^n A_j`)
  Q : List SNat   -- length n + 1: Q_k for 0 ≤ k ≤ n (Q_0 unused/0; multiplies `K * ∑ matWeight4(w1,w2,k,e) - 2^n A_k`)

/-- Pure-integer Krawtchouk polynomial $K_j(i; n) \in \mathbb{Z}$. -/
def krawtchoukInt (n j i : Nat) : ℤ :=
  ∑ a ∈ Finset.range (j + 1),
    ((-1 : ℤ) ^ a) * ((3 : ℤ) ^ (j - a)) * ((Nat.choose i a : ℤ) * (Nat.choose (n - i) (j - a) : ℤ))

lemma krawtchoukInt_cast (n j i : Nat) : (krawtchoukInt n j i : ℝ) = krawtchoukR n j i := by
  unfold krawtchoukInt krawtchoukR
  push_cast
  rfl

/-- Canonical representative of an unordered triple `(w1, w2, w3)`. -/
def canonTriple (w1 w2 w3 : Nat) : Nat × Nat × Nat :=
  let (a, b) := if w1 ≤ w2 then (w1, w2) else (w2, w1)
  if b ≤ w3 then (a, b, w3)
  else if a ≤ w3 then (a, w3, b)
  else (w3, a, b)

lemma matWeight4_eq_canon {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (w1 w2 w3 e : Nat) :
    let c := canonTriple w1 w2 w3
    matWeight4 K P w1 w2 w3 e = matWeight4 K P c.1 c.2.1 c.2.2 e := by
  dsimp only
  unfold canonTriple
  by_cases h1 : w1 ≤ w2
  · simp only [h1, ↓reduceIte]
    split_ifs
    · rfl
    · exact matWeight4_swap23 hcode w1 w2 w3 e
    · rw [matWeight4_swap23 hcode w1 w2 w3 e, matWeight4_swap12 hcode w1 w3 w2 e]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact matWeight4_swap12 hcode w1 w2 w3 e
    · rw [matWeight4_swap12 hcode w1 w2 w3 e, matWeight4_swap23 hcode w2 w1 w3 e]
    · rw [matWeight4_swap12 hcode w1 w2 w3 e, matWeight4_swap23 hcode w2 w1 w3 e,
          matWeight4_swap12 hcode w2 w3 w1 e]

/-- Distinct permutations of a sorted triple `(a ≤ b ≤ c)` (1, 3, or 6 triples) using pure `Nat.beq`. -/
def distinctPerms3 (a b c : Nat) : List (Nat × Nat × Nat) :=
  if Nat.beq a b then
    if Nat.beq b c then [(a, b, c)]
    else [(a, b, c), (a, c, b), (c, a, b)]
  else if Nat.beq b c then
    [(a, b, c), (b, a, c), (b, c, a)]
  else
    [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

/-- Check whether `(w1, w2, w3, e)` is a geometrically admissible even-parity tuple relevant to orbit cancellation. -/
def isValidTuple (n w1 w2 w3 e : Nat) : Bool :=
  decide (w1 ≤ n ∧ w2 ≤ n ∧ w3 ≤ n ∧ e ≤ w1 ∧ e ≤ w2 ∧ e ≤ w3 ∧
          e % 2 = 0 ∧
          w3 + e ≤ w1 + w2 ∧ w2 + e ≤ w1 + w3 ∧ w1 + e ≤ w2 + w3 ∧
          (w1 + w2 + w3 + e) % 2 = 0 ∧
          w1 + w2 + w3 - e ≤ 2 * n)

lemma matWeight4_invalid_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) {w1 w2 w3 e : Nat}
    (hinv : isValidTuple n w1 w2 w3 e = false) :
    matWeight4 K P w1 w2 w3 e = 0 := by
  by_cases hodd : Odd e
  · exact matWeight4_odd_zero hcode hodd
  · unfold matWeight4
    refine Finset.sum_eq_zero fun ab hab => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rcases hab with ⟨hw1, hw2, hw3, he⟩
    have hcards := pauli_bucket_cards ab.1 ab.2
    rcases hcards with ⟨htpe, hw3eq, hX, hY, hZ⟩
    have hw1le : pauliWeight ab.1 ≤ n := pauliWeight_le ab.1
    have hw2le : pauliWeight ab.2 ≤ n := pauliWeight_le ab.2
    have hw3le : pauliWeight (pauliXor ab.1 ab.2) ≤ n := pauliWeight_le _
    have hev : e % 2 = 0 := by
      rcases Nat.even_or_odd e with ⟨r, hr⟩ | ho
      · omega
      · exact absurd ho hodd
    have hXcard : (Finset.univ.filter fun i : Fin n => ab.1 i ≠ 0 ∧ ab.2 i = 0).card ≤ pauliWeight ab.1 := by
      unfold pauliWeight; exact Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
    have htle1 : overlapCount ab.1 ab.2 ≤ pauliWeight ab.1 := by
      unfold overlapCount pauliWeight; exact Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
    have htle2 : overlapCount ab.1 ab.2 ≤ pauliWeight ab.2 := by
      unfold overlapCount pauliWeight; exact Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
    have htle_n : pauliWeight ab.1 + pauliWeight ab.2 ≤ n + overlapCount ab.1 ab.2 := by
      have hU : (Finset.univ.filter fun i : Fin n => ab.1 i ≠ 0) ∪
                (Finset.univ.filter fun i : Fin n => ab.2 i ≠ 0) ⊆ Finset.univ := Finset.subset_univ _
      have hcu := Finset.card_union_add_card_inter
        (Finset.univ.filter fun i : Fin n => ab.1 i ≠ 0)
        (Finset.univ.filter fun i : Fin n => ab.2 i ≠ 0)
      have hinter : ((Finset.univ.filter fun i : Fin n => ab.1 i ≠ 0) ∩
                     (Finset.univ.filter fun i : Fin n => ab.2 i ≠ 0)).card = overlapCount ab.1 ab.2 := by
        unfold overlapCount; congr 1; ext i; simp
      have hcardle : ((Finset.univ.filter fun i : Fin n => ab.1 i ≠ 0) ∪
                      (Finset.univ.filter fun i : Fin n => ab.2 i ≠ 0)).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card hU
          _ = n := by simp
      unfold pauliWeight at *
      omega
    have hvalid : isValidTuple n w1 w2 w3 e = true := by
      unfold isValidTuple
      rw [decide_eq_true_eq]
      omega
    rw [hvalid] at hinv
    exact absurd hinv (by decide)

/-- Integer coefficient contributed by a single ordered tuple `(u1, u2, u3, e)` to the dual sum! -/
def tupleCoeffInt (cert : QECCDualCert) (u1 u2 u3 e : Nat) : ℤ :=
  -- 1. Terwilliger block contributions:
  --    ∑ b ∈ cert.blocks, b.mult * (W[idx1, idx2] if u1, u2 in b.rowW) * terwCoeffInt n b.a b.k u1 u2 u3 e
  let blkSum : ℤ := cert.blocks.foldl (fun acc b =>
    match b.rowW.idxOf? u1, b.rowW.idxOf? u2 with
    | some idx1, some idx2 =>
        let wInt := ((b.W.getD idx1 []).getD idx2 (.p 0)).toInt
        if wInt = 0 then acc
        else acc + (b.mult : ℤ) * wInt * terwCoeffInt cert.n b.a b.k u1 u2 u3 e
    | _, _ => acc) 0
  -- 2. Projector term: for k = u3 ≥ 1, Q_k * K; and on A_k representative (k, k, 0, 0), subtract Q_k * 2^n!
  let projPos : ℤ :=
    if 1 ≤ u3 ∧ u3 ≤ cert.n then
      (cert.Q.getD u3 (.p 0)).toInt * (cert.K : ℤ)
    else 0
  let projNeg : ℤ :=
    if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ 1 ≤ u1 ∧ u1 ≤ cert.n then
      -((cert.Q.getD u1 (.p 0)).toInt * ((2 : ℤ) ^ cert.n))
    else 0
  -- 3. Knill-Laflamme term on A_i representative (i, i, 0, 0):
  --    ∑ j < d, C_j * (K * K_j(i; n) - 2^n * δ_{i,j})
  let klTerm : ℤ :=
    if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ u1 ≤ cert.n then
      (List.range cert.d).foldl (fun acc j =>
        let cj := (cert.C.getD j (.p 0)).toInt
        if cj = 0 then acc
        else
          let kw := (cert.K : ℤ) * krawtchoukInt cert.n j u1 -
                    if u1 = j then ((2 : ℤ) ^ cert.n) else 0
          acc + cj * kw) 0
    else 0
  blkSum + projPos + projNeg + klTerm

/-- Total integer coefficient on a canonical orbit `(w1 ≤ w2 ≤ w3, e)` summed over its distinct permutations. -/
def orbitCoeffInt (cert : QECCDualCert) (w1 w2 w3 e : Nat) : ℤ :=
  (distinctPerms3 w1 w2 w3).foldl (fun acc p => acc + tupleCoeffInt cert p.1 p.2.1 p.2.2 e) 0

/-- Pure boolean check that an orbit is skipped by `isPure` (weights touching `1..d-1`). -/
def isPureForbidden (d w1 w2 w3 : Nat) : Bool :=
  decide ((0 < w1 ∧ w1 < d) ∨ (0 < w2 ∧ w2 < d) ∨ (0 < w3 ∧ w3 < d))

/-! ### Part 3: Pure-`Nat` (`SNat`) Orbit Checker & Weak-Duality Contradiction Theorems -/

/-- Pure-`Nat` `SNat` power of a small signed integer `(-2)^k` or `4^k` or `2^k` or `(-1)^k`. -/
def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul (powNat b k) b

lemma powNat_eq (b k : Nat) : powNat b k = b ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powNat, ih, Nat.pow_succ, Nat.mul_eq]

def powNegNat (b k : Nat) : SNat :=
  if Nat.beq (Nat.mod k 2) 0 then .p (powNat b k) else .m (powNat b k)

lemma powNegNat_toReal (b k : Nat) : (powNegNat b k).toReal = (-(b : ℝ)) ^ k := by
  unfold powNegNat
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have hmod : Nat.beq (Nat.mod (r + r) 2) 0 = true := by
      rw [Nat.beq_eq]; change (r + r) % 2 = 0; omega
    simp only [hmod, ↓reduceIte, SNat.toReal, powNat_eq, Nat.cast_pow]
    rw [show r + r = 2 * r by omega, pow_mul, pow_mul, neg_sq]
  · subst hr
    have hmod : Nat.beq (Nat.mod (2 * r + 1) 2) 0 = false := by
      cases h : Nat.beq (Nat.mod (2 * r + 1) 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp h; change (2 * r + 1) % 2 = 0 at this; omega
    simp only [hmod, Bool.false_eq_true, ↓reduceIte, SNat.toReal, powNat_eq, Nat.cast_pow]
    rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
    ring

/-- Fast $O(r)$ pure-`Nat` factorial and binomial coefficient (avoids exponential Pascal recursion in kernels!). -/
def factNat : Nat → Nat
  | 0 => 1
  | r + 1 => Nat.mul (r + 1) (factNat r)

lemma factNat_eq (r : Nat) : factNat r = Nat.factorial r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [factNat, ih, Nat.factorial_succ, Nat.mul_eq]

lemma descFac_eq_descFactorial : ∀ (m r : Nat), descFac m r = Nat.descFactorial m r
  | _, 0 => rfl
  | 0, r + 1 => by simp [descFac]
  | m + 1, r + 1 => by
      rw [descFac, Nat.add_sub_cancel, descFac_eq_descFactorial m r, Nat.succ_descFactorial_succ]

lemma descFac_eq_zero_of_lt {m r : Nat} (h : m < r) : descFac m r = 0 := by
  rw [descFac_eq_descFactorial]
  exact Nat.descFactorial_eq_zero_iff_lt.mpr h

def chooseFast (m r : Nat) : Nat :=
  if Nat.blt m r then 0 else Nat.div (descFac m r) (factNat r)

lemma chooseFast_eq (m r : Nat) : chooseFast m r = Nat.choose m r := by
  unfold chooseFast
  by_cases h : m < r
  · have hb : Nat.blt m r = true := Nat.blt_eq.mpr h
    rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn)]
    exact (Nat.choose_eq_zero_of_lt h).symm
  · have hb : Nat.blt m r ≠ true := fun ht => h (Nat.blt_eq.mp ht)
    rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb)]
    rw [descFac_eq_descFactorial, factNat_eq, Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_div_right (Nat.choose m r) (Nat.factorial_pos r)

/-- Fast $O(a)$ pure-`Nat` `SNat` evaluator for `evalAInt` with zero-term skipping. -/
def evalASNatLoop (p d a : Nat) : Nat → SNat → SNat
  | 0, acc => acc
  | rem + 1, acc =>
      let g := rem
      let ag := Nat.sub a g
      if Nat.blt p g || Nat.blt d ag then
        evalASNatLoop p d a rem acc
      else
        let c := Nat.mul (Nat.mul (Nat.mul (powNat 4 g) (chooseFast a g)) (descFac p g)) (descFac d ag)
        let term := SNat.mulNat (powNegNat 2 ag) c
        evalASNatLoop p d a rem (SNat.add acc term)

def evalASNat (p d a : Nat) : SNat :=
  evalASNatLoop p d a (Nat.add a 1) (.p 0)

lemma evalASNatLoop_toReal (p d a : Nat) :
    ∀ (m : Nat) (acc : SNat),
      (evalASNatLoop p d a m acc).toReal =
        acc.toReal + ∑ g ∈ Finset.range m,
          ((-2 : ℝ) ^ (a - g)) * ((4 : ℝ) ^ g) * (Nat.choose a g : ℝ) *
          (descFac p g : ℝ) * (descFac d (a - g) : ℝ)
  | 0, acc => by simp [evalASNatLoop]
  | m + 1, acc => by
      unfold evalASNatLoop
      dsimp only
      by_cases hskip : (Nat.blt p m || Nat.blt d (Nat.sub a m)) = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hskip hn)]
        rw [evalASNatLoop_toReal p d a m acc, Finset.sum_range_succ]
        simp only [Bool.or_eq_true, Nat.blt_eq, Nat.sub_eq] at hskip
        rcases hskip with h1 | h2
        · rw [descFac_eq_zero_of_lt h1]; simp
        · rw [descFac_eq_zero_of_lt h2]; simp
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hskip)]
        simp only [evalASNatLoop_toReal p d a m, SNat.add_toReal, SNat.mulNat_toReal,
          powNegNat_toReal, powNat_eq, chooseFast_eq, Nat.sub_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_pow,
          Finset.sum_range_succ]
        ring

lemma evalASNat_toReal (p d a : Nat) : (evalASNat p d a).toReal = (evalAInt p d a : ℝ) := by
  unfold evalASNat evalAInt
  rw [Nat.add_eq, evalASNatLoop_toReal]
  simp only [SNat.toReal, Nat.cast_zero, zero_add]
  push_cast
  rfl

def evalPSNatLoop (T Z X Y kp : Nat) : Nat → SNat → SNat
  | 0, acc => acc
  | rem + 1, acc =>
      let c := rem
      let kpc := Nat.sub kp c
      if Nat.blt T c || Nat.blt Z c || Nat.blt X kpc || Nat.blt Y kpc then
        evalPSNatLoop T Z X Y kp rem acc
      else
        let mag := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (powNat 2 c) (chooseFast kp c))
                    (descFac T c)) (descFac Z c)) (descFac X kpc)) (descFac Y kpc)
        let term := SNat.mulNat (powNegNat 2 kpc) mag
        evalPSNatLoop T Z X Y kp rem (SNat.add acc term)

def evalPSNat (T Z X Y kp : Nat) : SNat :=
  evalPSNatLoop T Z X Y kp (Nat.add kp 1) (.p 0)

lemma evalPSNatLoop_toReal (T Z X Y kp : Nat) :
    ∀ (m : Nat) (acc : SNat),
      (evalPSNatLoop T Z X Y kp m acc).toReal =
        acc.toReal + ∑ c ∈ Finset.range m,
          ((-2 : ℝ) ^ (kp - c)) * ((2 : ℝ) ^ c) * (Nat.choose kp c : ℝ) *
          (descFac T c : ℝ) * (descFac Z c : ℝ) *
          (descFac X (kp - c) : ℝ) * (descFac Y (kp - c) : ℝ)
  | 0, acc => by simp [evalPSNatLoop]
  | m + 1, acc => by
      unfold evalPSNatLoop
      dsimp only
      by_cases hskip : (Nat.blt T m || Nat.blt Z m || Nat.blt X (Nat.sub kp m) || Nat.blt Y (Nat.sub kp m)) = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hskip hn)]
        rw [evalPSNatLoop_toReal T Z X Y kp m acc, Finset.sum_range_succ]
        simp only [Bool.or_eq_true, Nat.blt_eq, Nat.sub_eq] at hskip
        rcases hskip with ((h1 | h2) | h3) | h4
        · rw [descFac_eq_zero_of_lt h1]; simp
        · rw [descFac_eq_zero_of_lt h2]; simp
        · rw [descFac_eq_zero_of_lt h3]; simp
        · rw [descFac_eq_zero_of_lt h4]; simp
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hskip)]
        simp only [evalPSNatLoop_toReal T Z X Y kp m, SNat.add_toReal, SNat.mulNat_toReal,
          powNegNat_toReal, powNat_eq, chooseFast_eq, Nat.sub_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_pow,
          Finset.sum_range_succ]
        ring

lemma evalPSNat_toReal (T Z X Y kp : Nat) :
    (evalPSNat T Z X Y kp).toReal = (evalPInt T Z X Y kp : ℝ) := by
  unfold evalPSNat evalPInt
  rw [Nat.add_eq, evalPSNatLoop_toReal]
  simp only [SNat.toReal, Nat.cast_zero, zero_add]
  push_cast
  rfl

/-- Pure-`Nat` `SNat` Terwilliger kernel coefficient matching `terwCoeffInt` with zero short-circuit. -/
def terwCoeffSNat (n a k w1 w2 w3 e : Nat) : SNat :=
  let t := Nat.div (Nat.sub (Nat.add (Nat.add w1 w2) e) w3) 2
  let p := Nat.div (Nat.sub (Nat.sub (Nat.add w1 w2) w3) e) 2
  let aVal := evalASNat p e a
  if aVal.isZero then .p 0
  else SNat.mul aVal
    (evalPSNat (Nat.sub t a) (Nat.sub (Nat.sub (Nat.add n t) w1) w2)
      (Nat.sub w1 t) (Nat.sub w2 t) (Nat.sub k a))

lemma terwCoeffSNat_toReal (n a k w1 w2 w3 e : Nat) :
    (terwCoeffSNat n a k w1 w2 w3 e).toReal = (terwCoeffInt n a k w1 w2 w3 e : ℝ) := by
  unfold terwCoeffSNat terwCoeffInt
  dsimp only
  by_cases hz : (evalASNat (Nat.div (Nat.sub (Nat.sub (Nat.add w1 w2) w3) e) 2) e a).isZero = true
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hz hn)]
    have h0 := SNat.isZero_sound _ hz
    rw [evalASNat_toReal] at h0
    simp only [SNat.toReal, Nat.cast_zero, Int.cast_mul]
    have h0' : (evalAInt (((w1 + w2) - w3 - e) / 2) e a : ℝ) = 0 := h0
    rw [h0', zero_mul]
  · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hz)]
    rw [SNat.mul_toReal, evalASNat_toReal, evalPSNat_toReal, Int.cast_mul]
    rfl

/-- Pure-`Nat` `SNat` quaternary Krawtchouk polynomial $K_j(i; n)$ using fast $O(j)$ `chooseFast`. -/
def krawtchoukSNatLoop (n j i : Nat) : Nat → SNat → SNat
  | 0, acc => acc
  | rem + 1, acc =>
      let a := rem
      let ja := Nat.sub j a
      if Nat.blt i a || Nat.blt (Nat.sub n i) ja then
        krawtchoukSNatLoop n j i rem acc
      else
        let mag := Nat.mul (Nat.mul (powNat 3 ja) (chooseFast i a)) (chooseFast (Nat.sub n i) ja)
        let term := SNat.mulNat (powNegNat 1 a) mag
        krawtchoukSNatLoop n j i rem (SNat.add acc term)

def krawtchoukSNat (n j i : Nat) : SNat :=
  krawtchoukSNatLoop n j i (Nat.add j 1) (.p 0)

lemma krawtchoukSNatLoop_toReal (n j i : Nat) :
    ∀ (m : Nat) (acc : SNat),
      (krawtchoukSNatLoop n j i m acc).toReal =
        acc.toReal + ∑ a ∈ Finset.range m,
          ((-1 : ℝ) ^ a) * ((3 : ℝ) ^ (j - a)) * ((Nat.choose i a : ℝ) * (Nat.choose (n - i) (j - a) : ℝ))
  | 0, acc => by simp [krawtchoukSNatLoop]
  | m + 1, acc => by
      unfold krawtchoukSNatLoop
      dsimp only
      by_cases hskip : (Nat.blt i m || Nat.blt (Nat.sub n i) (Nat.sub j m)) = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hskip hn)]
        rw [krawtchoukSNatLoop_toReal n j i m acc, Finset.sum_range_succ]
        simp only [Bool.or_eq_true, Nat.blt_eq, Nat.sub_eq] at hskip
        rcases hskip with h1 | h2
        · rw [Nat.choose_eq_zero_of_lt h1]; simp
        · rw [Nat.choose_eq_zero_of_lt h2]; simp
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hskip)]
        simp only [krawtchoukSNatLoop_toReal n j i m, SNat.add_toReal, SNat.mulNat_toReal,
          powNegNat_toReal, powNat_eq, chooseFast_eq, Nat.sub_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_one, Finset.sum_range_succ]
        ring

lemma krawtchoukSNat_toReal (n j i : Nat) : (krawtchoukSNat n j i).toReal = krawtchoukR n j i := by
  unfold krawtchoukSNat krawtchoukR
  rw [Nat.add_eq, krawtchoukSNatLoop_toReal]
  simp only [SNat.toReal, Nat.cast_zero, zero_add]

/-- Pure-`Nat` index lookup in `rowW`. -/
def findIdxNat : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, target, idx => if Nat.beq x target then some idx else findIdxNat xs target (Nat.add idx 1)

lemma findIdxNat_sound : ∀ (l : List Nat) (target idx res : Nat),
    findIdxNat l target idx = some res →
    idx ≤ res ∧ res - idx < l.length ∧ l.getD (res - idx) 0 = target
  | [], _, _, _, h => by simp [findIdxNat] at h
  | x :: xs, target, idx, res, h => by
      unfold findIdxNat at h
      by_cases hxt : x = target
      · have hb : Nat.beq x target = true := Nat.beq_eq.mpr hxt
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨le_rfl, by simp, by simp [hxt]⟩
      · have hb : Nat.beq x target = false := by
          cases h' : Nat.beq x target
          · rfl
          · exact absurd (Nat.beq_eq.mp h') hxt
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        have ih := findIdxNat_sound xs target (Nat.add idx 1) res h
        rw [Nat.add_eq] at ih
        refine ⟨by omega, by simp; omega, ?_⟩
        have hsub : res - idx = (res - (idx + 1)) + 1 := by omega
        rw [hsub]
        simpa using ih.2.2

lemma findIdxNat_none : ∀ (l : List Nat) (target idx : Nat),
    findIdxNat l target idx = none → target ∉ l
  | [], _, _, _ => by simp
  | x :: xs, target, idx, h => by
      unfold findIdxNat at h
      by_cases hxt : x = target
      · have hb : Nat.beq x target = true := Nat.beq_eq.mpr hxt
        simp [hb] at h
      · have hb : Nat.beq x target = false := by
          cases h' : Nat.beq x target
          · rfl
          · exact absurd (Nat.beq_eq.mp h') hxt
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        simp [Ne.symm hxt, findIdxNat_none xs target (Nat.add idx 1) h]

lemma findIdxNat_eq_of_nodup : ∀ (l : List Nat), l.Nodup → ∀ (i : Fin l.length) (idx : Nat),
    findIdxNat l (l.getD i.val 0) idx = some (idx + i.val)
  | [], _, i, _ => Fin.elim0 i
  | x :: xs, _hnd, ⟨0, _⟩, idx => by
      simp [findIdxNat]
  | x :: xs, hnd, ⟨i + 1, hi⟩, idx => by
      rw [List.nodup_cons] at hnd
      have hmem : (x :: xs).getD (i + 1) 0 ∈ xs := by
        have hi' : i < xs.length := by simpa using hi
        have hget : (x :: xs).getD (i + 1) 0 = xs[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rw [hget]
        exact List.getElem_mem hi'
      have hne : x ≠ (x :: xs).getD (i + 1) 0 := fun h => hnd.1 (h ▸ hmem)
      have hb : Nat.beq x ((x :: xs).getD (i + 1) 0) = false := by
        cases h' : Nat.beq x ((x :: xs).getD (i + 1) 0)
        · rfl
        · exact absurd (Nat.beq_eq.mp h') hne
      unfold findIdxNat
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hsub : (x :: xs).getD (i + 1) 0 = xs.getD i 0 := rfl
      rw [hsub]
      have ih := findIdxNat_eq_of_nodup xs hnd.2 ⟨i, by simpa using hi⟩ (Nat.add idx 1)
      dsimp only at ih ⊢
      rw [ih, Nat.add_eq]
      congr 1; omega

/-- Pure-`Nat` `SNat` block contribution for a single ordered tuple `(u1, u2, u3, e)`. -/
def blockTupleSNat (n : Nat) (b : DualBlockCert) (u1 u2 u3 e : Nat) : SNat :=
  match findIdxNat b.rowW u1 0, findIdxNat b.rowW u2 0 with
  | some idx1, some idx2 =>
      let w := (b.W.getD idx1 []).getD idx2 (.p 0)
      if w.isZero then .p 0
      else SNat.mul (SNat.mulNat w b.mult) (terwCoeffSNat n b.a b.k u1 u2 u3 e)
  | _, _ => .p 0

lemma blockTupleSNat_toReal (n : Nat) (b : DualBlockCert) (hnd : b.rowW.Nodup)
    (u1 u2 u3 e : Nat) :
    (blockTupleSNat n b u1 u2 u3 e).toReal =
      (b.mult : ℝ) *
      ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
        if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
          matEntry b.W r1.val r2.val * (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ)
        else 0 := by
  unfold blockTupleSNat
  cases h1 : findIdxNat b.rowW u1 0 with
  | none =>
    have hn1 := findIdxNat_none b.rowW u1 0 h1
    dsimp only
    simp only [SNat.toReal, Nat.cast_zero]
    symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun r2 _ => ?_
    have hmem : b.rowW.getD r1.val 0 ∈ b.rowW := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r1.isLt, Option.getD_some]
      exact List.getElem_mem r1.isLt
    have hne : b.rowW.getD r1.val 0 ≠ u1 := fun h => hn1 (h ▸ hmem)
    exact ite_eq_right_iff.mpr fun h => absurd h.1 hne
  | some idx1 =>
    cases h2 : findIdxNat b.rowW u2 0 with
    | none =>
      have hn2 := findIdxNat_none b.rowW u2 0 h2
      dsimp only
      simp only [SNat.toReal, Nat.cast_zero]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun r2 _ => ?_
      have hmem : b.rowW.getD r2.val 0 ∈ b.rowW := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r2.isLt, Option.getD_some]
        exact List.getElem_mem r2.isLt
      have hne : b.rowW.getD r2.val 0 ≠ u2 := fun h => hn2 (h ▸ hmem)
      exact ite_eq_right_iff.mpr fun h => absurd h.2 hne
    | some idx2 =>
      dsimp only
      have hs1 := findIdxNat_sound b.rowW u1 0 idx1 h1
      have hs2 := findIdxNat_sound b.rowW u2 0 idx2 h2
      simp only [Nat.sub_zero] at hs1 hs2
      let f1 : Fin b.rowW.length := ⟨idx1, hs1.2.1⟩
      let f2 : Fin b.rowW.length := ⟨idx2, hs2.2.1⟩
      have huniq : ∀ (r : Fin b.rowW.length) (idx : Fin b.rowW.length) (u : Nat),
          b.rowW.getD idx.val 0 = u → (b.rowW.getD r.val 0 = u ↔ r = idx) := by
        intro r idx u hidx
        constructor
        · intro hr
          have hget1 : b.rowW[r.val] = u := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.isLt] using hr
          have hget2 : b.rowW[idx.val] = u := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt] using hidx
          have heq := (List.Nodup.getElem_inj_iff hnd).mp (hget1.trans hget2.symm)
          exact Fin.ext heq
        · intro h; subst h; exact hidx
      have hsum : ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
          (if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
            matEntry b.W r1.val r2.val * (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ)
          else 0) =
          matEntry b.W idx1 idx2 * (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) := by
        rw [Finset.sum_eq_single f1]
        · rw [Finset.sum_eq_single f2]
          · exact ite_eq_left_iff.mpr fun h => absurd ⟨hs1.2.2, hs2.2.2⟩ h
          · intro r2 _ hr2
            have hne : b.rowW.getD r2.val 0 ≠ u2 := mt (huniq r2 f2 u2 hs2.2.2).mp hr2
            exact ite_eq_right_iff.mpr fun h => absurd h.2 hne
          · intro hf; exact absurd (Finset.mem_univ f2) hf
        · intro r1 _ hr1
          refine Finset.sum_eq_zero fun r2 _ => ?_
          have hne : b.rowW.getD r1.val 0 ≠ u1 := mt (huniq r1 f1 u1 hs1.2.2).mp hr1
          exact ite_eq_right_iff.mpr fun h => absurd h.1 hne
        · intro hf; exact absurd (Finset.mem_univ f1) hf
      rw [hsum]
      have hmat : ((b.W.getD idx1 []).getD idx2 (.p 0)).toReal = matEntry b.W idx1 idx2 := by
        unfold matEntry getSNatR
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        cases b.W[idx1]? with
        | none => simp [SNat.toReal]
        | some row =>
          simp only [Option.getD_some]
          cases row[idx2]? with
          | none => simp [SNat.toReal]
          | some v => simp
      split_ifs with hz
      · have h0 := SNat.isZero_sound _ hz
        rw [hmat] at h0
        simp [SNat.toReal, h0]
      · rw [SNat.mul_toReal, SNat.mulNat_toReal, terwCoeffSNat_toReal, hmat]
        ring

/-- Pure-`Nat` `SNat` KL term on `A_{u1}` representative `(u1, u1, 0, 0)`. -/
def klLoopSNat (n K d u1 : Nat) (C : List SNat) : Nat → SNat → SNat
  | 0, acc => acc
  | rem + 1, acc =>
      let j := rem
      let cj := C.getD j (.p 0)
      if cj.isZero then klLoopSNat n K d u1 C rem acc
      else
        let kw1 := SNat.mulNat (krawtchoukSNat n j u1) K
        let kw := if Nat.beq u1 j then SNat.add kw1 (.m (powNat 2 n)) else kw1
        klLoopSNat n K d u1 C rem (SNat.add acc (SNat.mul cj kw))

lemma klLoopSNat_toReal (n K d u1 : Nat) (C : List SNat) :
    ∀ (m : Nat) (acc : SNat),
      (klLoopSNat n K d u1 C m acc).toReal =
        acc.toReal + ∑ j ∈ Finset.range m,
          (C.getD j (.p 0)).toReal *
            ((K : ℝ) * krawtchoukR n j u1 - if u1 = j then (2 : ℝ) ^ n else 0)
  | 0, acc => by simp [klLoopSNat]
  | m + 1, acc => by
      unfold klLoopSNat
      dsimp only
      by_cases hz : (C.getD m (.p 0)).isZero = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
        rw [klLoopSNat_toReal n K d u1 C m acc, Finset.sum_range_succ, SNat.isZero_sound _ hz]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
        rw [klLoopSNat_toReal n K d u1 C m, SNat.add_toReal, SNat.mul_toReal, Finset.sum_range_succ]
        have hkw : (if Nat.beq u1 m = true then SNat.add (SNat.mulNat (krawtchoukSNat n m u1) K) (.m (powNat 2 n))
                    else SNat.mulNat (krawtchoukSNat n m u1) K).toReal =
            (K : ℝ) * krawtchoukR n m u1 - if u1 = m then (2 : ℝ) ^ n else 0 := by
          by_cases h : u1 = m
          · have hb : Nat.beq u1 m = true := Nat.beq_eq.mpr h
            rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn), ite_eq_left_iff.mpr (fun hn => absurd h hn),
              SNat.add_toReal, SNat.mulNat_toReal, krawtchoukSNat_toReal, SNat.toReal, powNat_eq,
              Nat.cast_pow, Nat.cast_ofNat]
            ring
          · have hb : Nat.beq u1 m ≠ true := fun ht => h (Nat.beq_eq.mp ht)
            rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb), ite_eq_right_iff.mpr (fun ht => absurd ht h),
              SNat.mulNat_toReal, krawtchoukSNat_toReal, sub_zero]
            ring
        rw [hkw]; ring

/-- Pure-`Nat` `SNat` total dual coefficient on a single ordered tuple `(u1, u2, u3, e)`. -/
def tupleCoeffSNat (cert : QECCDualCert) (u1 u2 u3 e : Nat) : SNat :=
  let blkSum := cert.blocks.foldl (fun acc b => SNat.add acc (blockTupleSNat cert.n b u1 u2 u3 e)) (.p 0)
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

lemma foldl_add_toReal {α : Type*} (f : α → SNat) :
    ∀ (l : List α) (init : SNat),
      (l.foldl (fun acc x => SNat.add acc (f x)) init).toReal =
        init.toReal + (l.map (fun x => (f x).toReal)).sum
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_toReal f xs, SNat.add_toReal]
      ring

/-- Pure-`Nat` `SNat` orbit coefficient summed over distinct permutations of `(w1, w2, w3)`. -/
def orbitCoeffSNat (cert : QECCDualCert) (w1 w2 w3 e : Nat) : SNat :=
  (distinctPerms3 w1 w2 w3).foldl (fun acc p => SNat.add acc (tupleCoeffSNat cert p.1 p.2.1 p.2.2 e)) (.p 0)

/-- Check all active canonical orbits with a given smallest weight `w1`. -/
def checkOrbitsForW1 (cert : QECCDualCert) (w1 : Nat) : Bool :=
  (List.range (Nat.sub (Nat.add cert.n 1) w1)).all fun dw2 =>
    let w2 := Nat.add w1 dw2
    (List.range (Nat.sub (Nat.add cert.n 1) w2)).all fun dw3 =>
      let w3 := Nat.add w2 dw3
      (List.range (Nat.add w1 1)).all fun e =>
        if !isValidTuple cert.n w1 w2 w3 e then true
        else if cert.isPure && isPureForbidden cert.d w1 w2 w3 then true
        else
          let coeff := orbitCoeffSNat cert w1 w2 w3 e
          if Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq w3 0 && Nat.beq e 0 then
            coeff.isNeg
          else
            coeff.isZero

/-- Check that every block in `cert` has valid `rowW` (no duplicates, all weights `≤ n`), `S2 > 0`,
and passes `checkMatMeta` + `checkRowsRange`. -/
def checkBlockAll (n : Nat) (b : DualBlockCert) : Bool :=
  let m := b.rowW.length
  decide (0 < b.S2) &&
  decide b.rowW.Nodup &&
  b.rowW.all (fun w => Nat.ble w n) &&
  checkMatMeta m b.W b.R &&
  checkRowsRange b.S2 b.DEN 0 m b.W b.R

/-- Check a single block's soundness: `0 ≤ b.mult * ∑_{u,v} W_{u,v} E^{(b)}_{u,v}`. -/
lemma block_frob_nonneg {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (b : DualBlockCert)
    (hS2 : 0 < b.S2)
    (hmeta : checkMatMeta b.rowW.length b.W b.R = true)
    (hrows : ∀ i : Fin b.rowW.length,
      checkRowNat b.S2 b.DEN (b.W.getD i.val []) (b.R.getD i.val []) b.R i.val = true) :
    0 ≤ (b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
      matEntry b.W r1.val r2.val *
      ∑ w3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
        (terwCoeffInt n b.a b.k (b.rowW.getD r1.val 0) (b.rowW.getD r2.val 0) w3 e : ℝ) *
        matWeight4 K P (b.rowW.getD r1.val 0) (b.rowW.getD r2.val 0) w3 e := by
  apply mul_nonneg (Nat.cast_nonneg b.mult)
  let rowWfn : Fin b.rowW.length → Nat := fun r => b.rowW.getD r.val 0
  let E : Fin b.rowW.length → Fin b.rowW.length → ℝ := fun r1 r2 =>
    ∑ w3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
      (terwCoeffInt n b.a b.k (rowWfn r1) (rowWfn r2) w3 e : ℝ) *
      matWeight4 K P (rowWfn r1) (rowWfn r2) w3 e
  have hEsym : ∀ r1 r2, E r1 r2 = E r2 r1 := fun r1 r2 => by
    refine Finset.sum_congr rfl fun w3 _ => Finset.sum_congr rfl fun e _ => ?_
    rw [terwCoeffInt_symm, matWeight4_swap12 hcode]
  have hEpsd : ∀ v : Fin b.rowW.length → ℝ, 0 ≤ ∑ r1, ∑ r2, v r1 * v r2 * E r1 r2 :=
    fun v => terwBlock_psd hcode b.rowW.length rowWfn v
  exact choleskyNat_frob_nonneg hS2 b.W b.R hmeta hrows E hEsym hEpsd

lemma distinctPerms3_nodup (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    (distinctPerms3 a b c).Nodup := by
  unfold distinctPerms3
  by_cases h1 : a = b
  · have hb1 : Nat.beq a b = true := Nat.beq_eq.mpr h1
    rw [ite_eq_left_iff.mpr (fun hn => absurd hb1 hn)]
    by_cases h2 : b = c
    · have hb2 : Nat.beq b c = true := Nat.beq_eq.mpr h2
      rw [ite_eq_left_iff.mpr (fun hn => absurd hb2 hn)]
      simp
    · have hb2 : Nat.beq b c ≠ true := fun ht => h2 (Nat.beq_eq.mp ht)
      rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb2)]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      refine ⟨⟨fun h => h2 h.2.1, fun h => h2 (h1 ▸ h.1)⟩, fun h => h2 (h1 ▸ h.1)⟩
  · have hb1 : Nat.beq a b ≠ true := fun ht => h1 (Nat.beq_eq.mp ht)
    rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb1)]
    by_cases h2 : b = c
    · have hb2 : Nat.beq b c = true := Nat.beq_eq.mpr h2
      rw [ite_eq_left_iff.mpr (fun hn => absurd hb2 hn)]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      refine ⟨⟨fun h => h1 h.1, fun h => h1 h.1⟩, fun h => h1 (h2 ▸ h.2.1)⟩
    · have hb2 : Nat.beq b c ≠ true := fun ht => h2 (Nat.beq_eq.mp ht)
      rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb2)]
      have h3 : a ≠ c := by omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      refine ⟨⟨fun h => h2 h.2.1, fun h => h1 h.1, fun h => h1 h.1, fun h => h3 h.1, fun h => h3 h.1⟩,
              ⟨fun h => h1 h.1, fun h => h1 h.1, fun h => h3 h.1, fun h => h3 h.1⟩,
              ⟨fun h => h3 h.2.1, fun h => h2 h.1, fun h => h2 h.1⟩,
              ⟨fun h => h2 h.1, fun h => h2 h.1⟩,
              fun h => h1 h.2.1⟩

lemma distinctPerms3_mem_iff (a b c u1 u2 u3 : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    (u1, u2, u3) ∈ distinctPerms3 a b c ↔ canonTriple u1 u2 u3 = (a, b, c) := by
  have hmem6 : (u1, u2, u3) ∈ distinctPerms3 a b c ↔
      (u1 = a ∧ u2 = b ∧ u3 = c) ∨ (u1 = a ∧ u2 = c ∧ u3 = b) ∨
      (u1 = b ∧ u2 = a ∧ u3 = c) ∨ (u1 = b ∧ u2 = c ∧ u3 = a) ∨
      (u1 = c ∧ u2 = a ∧ u3 = b) ∨ (u1 = c ∧ u2 = b ∧ u3 = a) := by
    unfold distinctPerms3
    by_cases h1 : a = b
    · have hb1 : Nat.beq a b = true := Nat.beq_eq.mpr h1
      rw [ite_eq_left_iff.mpr (fun hn => absurd hb1 hn)]
      by_cases h2 : b = c
      · have hb2 : Nat.beq b c = true := Nat.beq_eq.mpr h2
        rw [ite_eq_left_iff.mpr (fun hn => absurd hb2 hn)]
        subst h1; subst h2
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      · have hb2 : Nat.beq b c ≠ true := fun ht => h2 (Nat.beq_eq.mp ht)
        rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb2)]
        subst h1
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
    · have hb1 : Nat.beq a b ≠ true := fun ht => h1 (Nat.beq_eq.mp ht)
      rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb1)]
      by_cases h2 : b = c
      · have hb2 : Nat.beq b c = true := Nat.beq_eq.mpr h2
        rw [ite_eq_left_iff.mpr (fun hn => absurd hb2 hn)]
        subst h2
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      · have hb2 : Nat.beq b c ≠ true := fun ht => h2 (Nat.beq_eq.mp ht)
        rw [ite_eq_right_iff.mpr (fun ht => absurd ht hb2)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rw [hmem6]
  unfold canonTriple
  by_cases h12 : u1 ≤ u2
  · simp only [h12, ↓reduceIte]
    by_cases h23 : u2 ≤ u3
    · simp only [h23, ↓reduceIte, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          refine ⟨by omega, by omega, by omega⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp only [h23, ↓reduceIte]
      by_cases h13 : u1 ≤ u3
      · simp only [h13, ↓reduceIte, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            refine ⟨by omega, by omega, by omega⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · simp only [h13, ↓reduceIte, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            refine ⟨by omega, by omega, by omega⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · simp only [h12, ↓reduceIte]
    by_cases h13 : u1 ≤ u3
    · simp only [h13, ↓reduceIte, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          refine ⟨by omega, by omega, by omega⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · simp only [h13, ↓reduceIte]
      by_cases h23 : u2 ≤ u3
      · simp only [h23, ↓reduceIte, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            refine ⟨by omega, by omega, by omega⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · simp only [h23, ↓reduceIte, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
            refine ⟨by omega, by omega, by omega⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

/-- Master Weak-Duality Soundness Theorem:
If a certificate `cert` passes all block PSD checks (via `CholeskyNat` + `rowW` metadata) and
all canonical orbit checks (`checkOrbitsForW1` for `w1 = 0..n`), then NO quantum code
`IsQuantumCode cert.n cert.K cert.d Π` (or `IsPureQuantumCode` when `cert.isPure = true`) exists! -/
theorem dual_cert_refutes (cert : QECCDualCert)
    (hblocks : ∀ b ∈ cert.blocks,
      0 < b.S2 ∧ b.rowW.Nodup ∧ (∀ w ∈ b.rowW, w ≤ cert.n) ∧
      checkMatMeta b.rowW.length b.W b.R = true ∧
      ∀ i : Fin b.rowW.length,
        checkRowNat b.S2 b.DEN (b.W.getD i.val []) (b.R.getD i.val []) b.R i.val = true)
    (horbits : ∀ w1 : Nat, w1 ≤ cert.n → checkOrbitsForW1 cert w1 = true)
    (P : Matrix (QubitIdx cert.n) (QubitIdx cert.n) ℂ)
    (hcode : IsQuantumCode cert.n cert.K cert.d P)
    (hpure : cert.isPure = true → IsPureQuantumCode cert.n cert.K cert.d P) :
    False := by
  let n := cert.n
  let K := cert.K
  let d := cert.d
  -- Step 1: Total dual sum L ≥ 0!
  let L_blocks : ℝ := (cert.blocks.map fun b =>
    (b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
      matEntry b.W r1.val r2.val *
      ∑ w3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
        (terwCoeffInt n b.a b.k (b.rowW.getD r1.val 0) (b.rowW.getD r2.val 0) w3 e : ℝ) *
        matWeight4 K P (b.rowW.getD r1.val 0) (b.rowW.getD r2.val 0) w3 e).sum
  let L_proj : ℝ := ∑ k ∈ Finset.Icc 1 n, (cert.Q.getD k (.p 0)).toReal *
    ((K : ℝ) * (∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
      matWeight4 K P u1 u2 k e) - ((2 : ℝ) ^ n) * weightEnumA K P k)
  let L_kl : ℝ := ∑ j ∈ Finset.range d, (cert.C.getD j (.p 0)).toReal *
    ((K : ℝ) * (∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i) -
     ((2 : ℝ) ^ n) * weightEnumA K P j)
  have hLb_nonneg : 0 ≤ L_blocks := by
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    rcases hblocks b hb with ⟨hS2, _, _, hmeta, hrows⟩
    exact block_frob_nonneg hcode b hS2 hmeta hrows
  have hLp_zero : L_proj = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [projector_sum_matWeight4 hcode k]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hcode.1; omega)
    have hsub : (K : ℝ) * (((2 : ℝ) ^ n / (K : ℝ)) * weightEnumA K P k) -
        (2 : ℝ) ^ n * weightEnumA K P k = 0 := by field_simp [hK0]; ring
    rw [hsub, mul_zero]
  have hLkl_zero : L_kl = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hmw := quantum_macwilliams_kl hcode hj
    have h2n0 : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hsub : (K : ℝ) * (∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i) -
        (2 : ℝ) ^ n * weightEnumA K P j = 0 := by
      have h1 := congr_arg (fun z => ((2 : ℝ) ^ n) * z) hmw
      have h2 : (2 : ℝ) ^ n * (((K : ℝ) / (2 : ℝ) ^ n) *
          ∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i) =
          (K : ℝ) * ∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i := by
        field_simp [h2n0]
      linarith
    rw [hsub, mul_zero]
  have hL_nonneg : 0 ≤ L_blocks + L_proj + L_kl := by linarith
  -- Step 2: Expand L_blocks + L_proj + L_kl over all ordered tuples (u1, u2, u3, e) ∈ [0..n]^4!
  have hexp_tuple : L_blocks + L_proj + L_kl =
      ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
      ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
        (tupleCoeffSNat cert u1 u2 u3 e).toReal * matWeight4 K P u1 u2 u3 e := by
    -- Expand each of the 4 parts of tupleCoeffSNat cleanly!
    have hterm : ∀ u1 u2 u3 e : Nat,
        (tupleCoeffSNat cert u1 u2 u3 e).toReal =
        (cert.blocks.map fun b => (blockTupleSNat n b u1 u2 u3 e).toReal).sum +
        (if 1 ≤ u3 ∧ u3 ≤ n then (cert.Q.getD u3 (.p 0)).toReal * (K : ℝ) else 0) +
        (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ 1 ≤ u1 ∧ u1 ≤ n then
          -((cert.Q.getD u1 (.p 0)).toReal * (2 : ℝ) ^ n) else 0) +
        (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ u1 ≤ n then
          ∑ j ∈ Finset.range d, (cert.C.getD j (.p 0)).toReal *
            ((K : ℝ) * krawtchoukR n j u1 - if u1 = j then (2 : ℝ) ^ n else 0) else 0) := by
      intro u1 u2 u3 e
      unfold tupleCoeffSNat
      dsimp only [n, K, d]
      rw [SNat.add_toReal, SNat.add_toReal, SNat.add_toReal, foldl_add_toReal]
      have hz0 : (SNat.p 0).toReal = 0 := by simp [SNat.toReal]
      rw [hz0, zero_add]
      congr 1; congr 1; congr 1
      · by_cases h : 1 ≤ u3 ∧ u3 ≤ cert.n
        · have hb : (Nat.ble 1 u3 && Nat.ble u3 cert.n) = true := by
            simp [Bool.and_eq_true, Nat.ble_eq, h]
          rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
          exact SNat.mulNat_toReal _ _
        · have hb : (Nat.ble 1 u3 && Nat.ble u3 cert.n) = false := by
            cases h' : (Nat.ble 1 u3 && Nat.ble u3 cert.n)
            · rfl
            · simp [Bool.and_eq_true, Nat.ble_eq] at h'; exact absurd h' h
          rw [ite_eq_right_iff.mpr (fun ht => by rw [hb] at ht; exact Bool.noConfusion ht),
              ite_eq_right_iff.mpr (fun ht => absurd ht h)]
          exact hz0
      · by_cases h : u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ 1 ≤ u1 ∧ u1 ≤ cert.n
        · have hb : (Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble 1 u1 && Nat.ble u1 cert.n) = true := by
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; omega
          rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
          rw [SNat.neg_toReal, SNat.mulNat_toReal, powNat_eq, Nat.cast_pow, Nat.cast_ofNat]
        · have hb : (Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble 1 u1 && Nat.ble u1 cert.n) = false := by
            cases h' : (Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble 1 u1 && Nat.ble u1 cert.n)
            · rfl
            · simp [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h'
              exact absurd ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩ h
          rw [ite_eq_right_iff.mpr (fun ht => by rw [hb] at ht; exact Bool.noConfusion ht),
              ite_eq_right_iff.mpr (fun ht => absurd ht h)]
          exact hz0
      · by_cases h : u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ u1 ≤ cert.n
        · have hb : (Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble u1 cert.n) = true := by
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; omega
          rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
          rw [klLoopSNat_toReal, hz0, zero_add]
        · have hb : (Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble u1 cert.n) = false := by
            cases h' : (Nat.beq u3 0 && Nat.beq e 0 && Nat.beq u1 u2 && Nat.ble u1 cert.n)
            · rfl
            · simp [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h'
              exact absurd ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩ h
          rw [ite_eq_right_iff.mpr (fun ht => by rw [hb] at ht; exact Bool.noConfusion ht),
              ite_eq_right_iff.mpr (fun ht => absurd ht h)]
          exact hz0
    simp_rw [hterm, add_mul, Finset.sum_add_distrib]
    -- Match each of the 4 quadruple sums with L_blocks, L_proj (+), L_proj (-), and L_kl!
    have hPart1 : L_blocks =
        ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
        ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
          (cert.blocks.map fun b => (blockTupleSNat n b u1 u2 u3 e).toReal).sum *
          matWeight4 K P u1 u2 u3 e := by
      -- Prove for any list of blocks by induction on blocks!
      have hgen : ∀ (bs : List DualBlockCert),
          (∀ b ∈ bs, b.rowW.Nodup ∧ ∀ w ∈ b.rowW, w ≤ n) →
          (bs.map fun b =>
            (b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
              matEntry b.W r1.val r2.val *
              ∑ w3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                (terwCoeffInt n b.a b.k (b.rowW.getD r1.val 0) (b.rowW.getD r2.val 0) w3 e : ℝ) *
                matWeight4 K P (b.rowW.getD r1.val 0) (b.rowW.getD r2.val 0) w3 e).sum =
          ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
          ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
            (bs.map fun b => (blockTupleSNat n b u1 u2 u3 e).toReal).sum *
            matWeight4 K P u1 u2 u3 e := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b bs' ih =>
          have hb := hbs b List.mem_cons_self
          have hbs' : ∀ b' ∈ bs', b'.rowW.Nodup ∧ ∀ w ∈ b'.rowW, w ≤ n :=
            fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
          rw [ih hbs']
          congr 1
          -- Single block equality!
          simp_rw [blockTupleSNat_toReal n b hb.1]
          have h1 : ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
              ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                ((b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                  if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                    matEntry b.W r1.val r2.val * (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ)
                  else 0) * matWeight4 K P u1 u2 u3 e =
              (b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
                  if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                    matEntry b.W r1.val r2.val *
                    ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                      (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) * matWeight4 K P u1 u2 u3 e
                  else 0 := by
            rw [Finset.mul_sum]
            trans (∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
                (b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                  if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                    matEntry b.W r1.val r2.val *
                    ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                      (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) * matWeight4 K P u1 u2 u3 e
                  else 0)
            · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
              have hinner : ∀ u3 e,
                  ((b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                    if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                      matEntry b.W r1.val r2.val * (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) else 0) *
                    matWeight4 K P u1 u2 u3 e =
                  ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                    (b.mult : ℝ) * (if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                      matEntry b.W r1.val r2.val * ((terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) *
                      matWeight4 K P u1 u2 u3 e) else 0) := by
                intro u3 e
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
                by_cases hc : b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2
                · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn), ite_eq_left_iff.mpr (fun hn => absurd hc hn)]; ring
                · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hc), ite_eq_right_iff.mpr (fun ht => absurd ht hc)]; ring
              simp_rw [hinner]
              trans (∑ u3 ∈ Finset.range (n + 1), ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                  ∑ e ∈ Finset.range (n + 1),
                    (b.mult : ℝ) * (if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                      matEntry b.W r1.val r2.val * ((terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) *
                      matWeight4 K P u1 u2 u3 e) else 0))
              · refine Finset.sum_congr rfl fun u3 _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                trans (∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                    ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                      (b.mult : ℝ) * (if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                        matEntry b.W r1.val r2.val * ((terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) *
                        matWeight4 K P u1 u2 u3 e) else 0))
                · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r1 _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r2 _ => ?_
                  by_cases hc : b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2
                  · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
                    simp_rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn), ← Finset.mul_sum]
                  · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hc)]
                    simp_rw [ite_eq_right_iff.mpr (fun ht => absurd ht hc), mul_zero, Finset.sum_const_zero]
            · -- Swap (u1, u2) inside (r1, r2)
              let g : Fin b.rowW.length → Fin b.rowW.length → Nat → Nat → ℝ := fun r1 r2 u1 u2 =>
                (b.mult : ℝ) * (if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                  matEntry b.W r1.val r2.val *
                  ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                    (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) * matWeight4 K P u1 u2 u3 e else 0)
              have hL : (∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
                  (b.mult : ℝ) * ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                    if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                      matEntry b.W r1.val r2.val *
                      ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                        (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) * matWeight4 K P u1 u2 u3 e else 0) =
                  ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
                  ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length, g r1 r2 u1 u2 := by
                refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
                simp only [g, Finset.mul_sum]
              have hR : (∑ r1 : Fin b.rowW.length, (b.mult : ℝ) * ∑ r2 : Fin b.rowW.length,
                  ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
                    if b.rowW.getD r1.val 0 = u1 ∧ b.rowW.getD r2.val 0 = u2 then
                      matEntry b.W r1.val r2.val *
                      ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                        (terwCoeffInt n b.a b.k u1 u2 u3 e : ℝ) * matWeight4 K P u1 u2 u3 e else 0) =
                  ∑ r1 : Fin b.rowW.length, ∑ r2 : Fin b.rowW.length,
                  ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1), g r1 r2 u1 u2 := by
                refine Finset.sum_congr rfl fun r1 _ => ?_
                simp only [g, Finset.mul_sum]
              rw [hL, hR]
              trans (∑ u1 ∈ Finset.range (n + 1), ∑ r1 : Fin b.rowW.length,
                  ∑ u2 ∈ Finset.range (n + 1), ∑ r2 : Fin b.rowW.length, g r1 r2 u1 u2)
              · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r1 _ => ?_
                trans (∑ u1 ∈ Finset.range (n + 1), ∑ r2 : Fin b.rowW.length,
                    ∑ u2 ∈ Finset.range (n + 1), g r1 r2 u1 u2)
                · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
                · exact Finset.sum_comm
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
          have hw1le : b.rowW.getD r1.val 0 ≤ n := by
            apply hb.2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r1.isLt, Option.getD_some]
            exact List.getElem_mem r1.isLt
          have hw2le : b.rowW.getD r2.val 0 ≤ n := by
            apply hb.2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r2.isLt, Option.getD_some]
            exact List.getElem_mem r2.isLt
          symm
          rw [Finset.sum_eq_single (b.rowW.getD r1.val 0)]
          · rw [Finset.sum_eq_single (b.rowW.getD r2.val 0)]
            · simp only [and_self, ↓reduceIte]
            · intro u2 _ hu2
              exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hu2
            · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hw2le)) hmem
          · intro u1 _ hu1
            refine Finset.sum_eq_zero fun u2 _ => ite_eq_right_iff.mpr fun h => absurd h.1.symm hu1
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hw1le)) hmem
      exact hgen cert.blocks fun b hb => let h := hblocks b hb; ⟨h.2.1, h.2.2.1⟩
    have hPart23 : L_proj =
        (∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
         ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
           (if 1 ≤ u3 ∧ u3 ≤ n then (cert.Q.getD u3 (.p 0)).toReal * (K : ℝ) else 0) *
           matWeight4 K P u1 u2 u3 e) +
        (∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
         ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
           (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ 1 ≤ u1 ∧ u1 ≤ n then
             -((cert.Q.getD u1 (.p 0)).toReal * (2 : ℝ) ^ n) else 0) *
           matWeight4 K P u1 u2 u3 e) := by
      -- Part 2 (positive): move u3 outermost
      have hp_pos : ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
          ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
            (if 1 ≤ u3 ∧ u3 ≤ n then (cert.Q.getD u3 (.p 0)).toReal * (K : ℝ) else 0) *
            matWeight4 K P u1 u2 u3 e =
          ∑ k ∈ Finset.Icc 1 n, (cert.Q.getD k (.p 0)).toReal *
            ((K : ℝ) * ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
              ∑ e ∈ Finset.range (n + 1), matWeight4 K P u1 u2 k e) := by
        have hswap : ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
            ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
              (if 1 ≤ u3 ∧ u3 ≤ n then (cert.Q.getD u3 (.p 0)).toReal * (K : ℝ) else 0) *
              matWeight4 K P u1 u2 u3 e =
            ∑ u3 ∈ Finset.range (n + 1),
              (if 1 ≤ u3 ∧ u3 ≤ n then (cert.Q.getD u3 (.p 0)).toReal * (K : ℝ) else 0) *
              ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
                matWeight4 K P u1 u2 u3 e := by
          trans (∑ u1 ∈ Finset.range (n + 1), ∑ u3 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
              ∑ e ∈ Finset.range (n + 1),
                (if 1 ≤ u3 ∧ u3 ≤ n then (cert.Q.getD u3 (.p 0)).toReal * (K : ℝ) else 0) *
                matWeight4 K P u1 u2 u3 e)
          · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u3 _ => ?_
            simp_rw [Finset.mul_sum]
        rw [hswap]
        have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
          intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          simp only [hk, and_self, ↓reduceIte]; ring
        · intro k hk hnot
          simp only [Finset.mem_range] at hk
          simp only [Finset.mem_Icc] at hnot
          simp [hnot]
      -- Part 3 (negative): collapses to u3 = 0, e = 0, u2 = u1, 1 ≤ u1 ≤ n
      have hp_neg : ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
          ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
            (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ 1 ≤ u1 ∧ u1 ≤ n then
              -((cert.Q.getD u1 (.p 0)).toReal * (2 : ℝ) ^ n) else 0) *
            matWeight4 K P u1 u2 u3 e =
          ∑ k ∈ Finset.Icc 1 n, -((cert.Q.getD k (.p 0)).toReal * ((2 : ℝ) ^ n * weightEnumA K P k)) := by
        have hcoll : ∀ u1 ∈ Finset.range (n + 1),
            ∑ u2 ∈ Finset.range (n + 1), ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
              (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ 1 ≤ u1 ∧ u1 ≤ n then
                -((cert.Q.getD u1 (.p 0)).toReal * (2 : ℝ) ^ n) else 0) *
              matWeight4 K P u1 u2 u3 e =
            if 1 ≤ u1 ∧ u1 ≤ n then
              -((cert.Q.getD u1 (.p 0)).toReal * ((2 : ℝ) ^ n * weightEnumA K P u1)) else 0 := by
          intro u1 hu1
          rw [Finset.sum_eq_single u1]
          · rw [Finset.sum_eq_single 0]
            · rw [Finset.sum_eq_single 0]
              · by_cases h : 1 ≤ u1 ∧ u1 ≤ n
                · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨rfl, rfl, rfl, h.1, h.2⟩ hn),
                      ite_eq_left_iff.mpr (fun hn => absurd h hn)]
                  have hdiag : matWeight4 K P u1 u1 0 0 = weightEnumA K P u1 := matWeight4_diag_eq_weightEnumA hcode u1
                  rw [hdiag]; ring
                · have hn : ¬(0 = 0 ∧ 0 = 0 ∧ u1 = u1 ∧ 1 ≤ u1 ∧ u1 ≤ n) := fun hh => h ⟨hh.2.2.2.1, hh.2.2.2.2⟩
                  rw [ite_eq_right_iff.mpr (fun ht => absurd ht hn),
                      ite_eq_right_iff.mpr (fun ht => absurd ht h), zero_mul]
              · intro e _ he; simp [he]
              · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
            · intro u3 _ hu3; refine Finset.sum_eq_zero fun e _ => by simp [hu3]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
          · intro u2 _ hu2
            refine Finset.sum_eq_zero fun u3 _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hu2]
          · intro hmem; exact absurd hu1 hmem
        rw [Finset.sum_congr rfl hcoll]
        have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
          intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_Icc] at hk; simp [hk]
        · intro k _ hnot; simp only [Finset.mem_Icc] at hnot; simp [hnot]
      rw [hp_pos, hp_neg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hPart4 : L_kl =
        ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
        ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
          (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ u1 ≤ n then
            ∑ j ∈ Finset.range d, (cert.C.getD j (.p 0)).toReal *
              ((K : ℝ) * krawtchoukR n j u1 - if u1 = j then (2 : ℝ) ^ n else 0) else 0) *
          matWeight4 K P u1 u2 u3 e := by
      have hcoll : ∀ u1 ∈ Finset.range (n + 1),
          ∑ u2 ∈ Finset.range (n + 1), ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
            (if u3 = 0 ∧ e = 0 ∧ u1 = u2 ∧ u1 ≤ n then
              ∑ j ∈ Finset.range d, (cert.C.getD j (.p 0)).toReal *
                ((K : ℝ) * krawtchoukR n j u1 - if u1 = j then (2 : ℝ) ^ n else 0) else 0) *
            matWeight4 K P u1 u2 u3 e =
          ∑ j ∈ Finset.range d, (cert.C.getD j (.p 0)).toReal *
            ((K : ℝ) * krawtchoukR n j u1 - if u1 = j then (2 : ℝ) ^ n else 0) *
            weightEnumA K P u1 := by
        intro u1 hu1
        have hu1le : u1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu1)
        rw [Finset.sum_eq_single u1]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨rfl, rfl, rfl, hu1le⟩ hn)]
              have hdiag : matWeight4 K P u1 u1 0 0 = weightEnumA K P u1 := matWeight4_diag_eq_weightEnumA hcode u1
              rw [hdiag, Finset.sum_mul]
            · intro e _ he; simp [he]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
          · intro u3 _ hu3; refine Finset.sum_eq_zero fun e _ => by simp [hu3]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
        · intro u2 _ hu2
          refine Finset.sum_eq_zero fun u3 _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hu2]
        · intro hmem; exact absurd hu1 hmem
      rw [Finset.sum_congr rfl hcoll, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n ∨ n < j := le_or_gt j n
      have h1 : ∑ i ∈ Finset.range (n + 1),
            (cert.C.getD j (.p 0)).toReal *
              ((K : ℝ) * krawtchoukR n j i - if i = j then (2 : ℝ) ^ n else 0) *
              weightEnumA K P i =
          (cert.C.getD j (.p 0)).toReal *
            ((K : ℝ) * (∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i) -
             ((2 : ℝ) ^ n) * (∑ i ∈ Finset.range (n + 1), if i = j then weightEnumA K P i else 0)) := by
        simp only [Finset.mul_sum, mul_sub]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j <;> simp [hij] <;> ring
      rw [h1]
      have htermj : (∑ i ∈ Finset.range (n + 1), if i = j then weightEnumA K P i else 0) =
          weightEnumA K P j := by
        rcases hjle with hle | hgt
        · rw [Finset.sum_ite_eq']
          simp [Finset.mem_range, Nat.lt_succ_of_le hle]
        · rw [Finset.sum_eq_zero]
          · symm; unfold weightEnumA
            refine Finset.sum_eq_zero fun e he => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            have := pauliWeight_le e; omega
          · intro i hi; simp only [Finset.mem_range] at hi
            have : i ≠ j := by omega
            simp [this]
      rw [htermj]
    rw [hPart1, hPart23, hPart4]
    ring
  -- Step 3: Group the quadruple sum by canonical orbit (w1 ≤ w2 ≤ w3 ≤ n, e ≤ w1)!
  -- Every tuple (u1, u2, u3, e) with matWeight4 ≠ 0 is valid (so e ≤ w1) and maps uniquely to its
  -- canonical representative (w1, w2, w3, e) = (canonTriple u1 u2 u3, e)!
  have hgroup :
      ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
      ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
        (tupleCoeffSNat cert u1 u2 u3 e).toReal * matWeight4 K P u1 u2 u3 e =
      ∑ w1 ∈ Finset.range (n + 1),
      ∑ w2 ∈ Finset.Icc w1 n,
      ∑ w3 ∈ Finset.Icc w2 n,
      ∑ e ∈ Finset.range (n + 1),
        (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e := by
    -- Move e outermost on both sides and group the (u1, u2, u3) cube by canonTriple!
    have hmove_e_lhs :
        ∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
        ∑ u3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
          (tupleCoeffSNat cert u1 u2 u3 e).toReal * matWeight4 K P u1 u2 u3 e =
        ∑ e ∈ Finset.range (n + 1),
          ∑ u ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)),
            (tupleCoeffSNat cert u.1 u.2.1 u.2.2 e).toReal * matWeight4 K P u.1 u.2.1 u.2.2 e := by
      simp only [Finset.sum_product]
      trans (∑ u1 ∈ Finset.range (n + 1), ∑ u2 ∈ Finset.range (n + 1),
          ∑ e ∈ Finset.range (n + 1), ∑ u3 ∈ Finset.range (n + 1),
            (tupleCoeffSNat cert u1 u2 u3 e).toReal * matWeight4 K P u1 u2 u3 e)
      · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => Finset.sum_comm
      · trans (∑ u1 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
            ∑ u2 ∈ Finset.range (n + 1), ∑ u3 ∈ Finset.range (n + 1),
              (tupleCoeffSNat cert u1 u2 u3 e).toReal * matWeight4 K P u1 u2 u3 e)
        · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
        · exact Finset.sum_comm
    have hmove_e_rhs :
        ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.Icc w1 n,
        ∑ w3 ∈ Finset.Icc w2 n, ∑ e ∈ Finset.range (n + 1),
          (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e =
        ∑ e ∈ Finset.range (n + 1),
          ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.Icc w1 n, ∑ w3 ∈ Finset.Icc w2 n,
            (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e := by
      trans (∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.Icc w1 n,
          ∑ e ∈ Finset.range (n + 1), ∑ w3 ∈ Finset.Icc w2 n,
            (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e)
      · refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => Finset.sum_comm
      · trans (∑ w1 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
            ∑ w2 ∈ Finset.Icc w1 n, ∑ w3 ∈ Finset.Icc w2 n,
              (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e)
        · refine Finset.sum_congr rfl fun w1 _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hmove_e_lhs, hmove_e_rhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    let S3 := (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1))
    let T3 := S3.filter fun w : Nat × Nat × Nat => w.1 ≤ w.2.1 ∧ w.2.1 ≤ w.2.2
    have hmaps : ∀ u ∈ S3, canonTriple u.1 u.2.1 u.2.2 ∈ T3 := by
      intro ⟨u1, u2, u3⟩ hu
      simp only [S3, T3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu ⊢
      unfold canonTriple
      by_cases h12 : u1 ≤ u2
      · simp only [h12, ↓reduceIte]
        split_ifs <;> simp_all <;> omega
      · simp only [h12, ↓reduceIte]
        split_ifs <;> simp_all <;> omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Nat × Nat × Nat => canonTriple u.1 u.2.1 u.2.2) hmaps]
    -- Rewrite ∑ w ∈ T3 as nested ∑ w1 ∈ range(n+1), ∑ w2 ∈ Icc w1 n, ∑ w3 ∈ Icc w2 n!
    have hT3_eq : ∑ w ∈ T3, ∑ u ∈ S3.filter (fun u => canonTriple u.1 u.2.1 u.2.2 = w),
          (tupleCoeffSNat cert u.1 u.2.1 u.2.2 e).toReal * matWeight4 K P u.1 u.2.1 u.2.2 e =
        ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.Icc w1 n, ∑ w3 ∈ Finset.Icc w2 n,
          (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e := by
      have hfib : ∀ w ∈ T3,
          ∑ u ∈ S3.filter (fun u => canonTriple u.1 u.2.1 u.2.2 = w),
            (tupleCoeffSNat cert u.1 u.2.1 u.2.2 e).toReal * matWeight4 K P u.1 u.2.1 u.2.2 e =
          (orbitCoeffSNat cert w.1 w.2.1 w.2.2 e).toReal * matWeight4 K P w.1 w.2.1 w.2.2 e := by
        intro w hw
        rcases w with ⟨w1, w2, w3⟩
        simp only [T3, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hw
        rcases hw with ⟨⟨hw1, hw2, hw3⟩, hle1, hle2⟩
        have hfilt : S3.filter (fun u => canonTriple u.1 u.2.1 u.2.2 = (w1, w2, w3)) =
            (distinctPerms3 w1 w2 w3).toFinset := by
          ext ⟨u1, u2, u3⟩
          simp only [Finset.mem_filter, List.mem_toFinset, distinctPerms3_mem_iff w1 w2 w3 u1 u2 u3 hle1 hle2]
          constructor
          · intro h; exact h.2
          · intro h; refine ⟨?_, h⟩
            simp only [S3, Finset.mem_product, Finset.mem_range]
            unfold canonTriple at h
            by_cases h12 : u1 ≤ u2
            · simp only [h12, ↓reduceIte] at h
              split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
            · simp only [h12, ↓reduceIte] at h
              split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
        rw [hfilt]
        have hconst : ∀ u ∈ (distinctPerms3 w1 w2 w3).toFinset,
            matWeight4 K P u.1 u.2.1 u.2.2 e = matWeight4 K P w1 w2 w3 e := by
          intro u hu
          rw [List.mem_toFinset, distinctPerms3_mem_iff w1 w2 w3 u.1 u.2.1 u.2.2 hle1 hle2] at hu
          have hc := matWeight4_eq_canon hcode u.1 u.2.1 u.2.2 e
          rw [hu] at hc; exact hc
        have hsum_eq : ∑ u ∈ (distinctPerms3 w1 w2 w3).toFinset,
              (tupleCoeffSNat cert u.1 u.2.1 u.2.2 e).toReal * matWeight4 K P u.1 u.2.1 u.2.2 e =
            (∑ u ∈ (distinctPerms3 w1 w2 w3).toFinset,
              (tupleCoeffSNat cert u.1 u.2.1 u.2.2 e).toReal) * matWeight4 K P w1 w2 w3 e := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu => by rw [hconst u hu]
        rw [hsum_eq]
        congr 1
        unfold orbitCoeffSNat
        rw [foldl_add_toReal]
        simp only [SNat.toReal, Nat.cast_zero, zero_add]
        have hnodup : (distinctPerms3 w1 w2 w3).Nodup := distinctPerms3_nodup w1 w2 w3 hle1 hle2
        rw [List.sum_toFinset _ hnodup]
      rw [Finset.sum_congr rfl hfib]
      -- Now unfold T3 into nested sums!
      unfold T3 S3
      rw [Finset.sum_filter]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun w1 hw1 => ?_
      have hw1le : w1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
      have hsub2 : Finset.Icc w1 n ⊆ Finset.range (n + 1) := by
        intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
      rw [← Finset.sum_subset hsub2]
      · refine Finset.sum_congr rfl fun w2 hw2 => ?_
        simp only [Finset.mem_Icc] at hw2
        have hsub3 : Finset.Icc w2 n ⊆ Finset.range (n + 1) := by
          intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
        rw [← Finset.sum_subset hsub3]
        · refine Finset.sum_congr rfl fun w3 hw3 => ?_
          simp only [Finset.mem_Icc] at hw3
          simp [hw2.1, hw3.1]
        · intro w3 hw3 hnot
          simp only [Finset.mem_range] at hw3
          simp only [Finset.mem_Icc] at hnot
          have : ¬(w2 ≤ w3) := by omega
          simp [this]
      · intro w2 hw2 hnot
        simp only [Finset.mem_range] at hw2
        simp only [Finset.mem_Icc] at hnot
        have hlt : ¬(w1 ≤ w2) := by omega
        refine Finset.sum_eq_zero fun w3 _ => by simp [hlt]
    exact hT3_eq
  -- Step 4: Every canonical orbit term is 0 except (0, 0, 0, 0), which is strictly negative!
  have hsum_neg :
      ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.Icc w1 n,
      ∑ w3 ∈ Finset.Icc w2 n, ∑ e ∈ Finset.range (n + 1),
        (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e =
      (orbitCoeffSNat cert 0 0 0 0).toReal * 1 := by
    have hzero_other : ∀ w1 ∈ Finset.range (n + 1), ∀ w2 ∈ Finset.Icc w1 n,
        ∀ w3 ∈ Finset.Icc w2 n, ∀ e ∈ Finset.range (n + 1),
        ¬(w1 = 0 ∧ w2 = 0 ∧ w3 = 0 ∧ e = 0) →
        (orbitCoeffSNat cert w1 w2 w3 e).toReal * matWeight4 K P w1 w2 w3 e = 0 := by
      intro w1 hw1 w2 hw2 w3 hw3 e he hne
      by_cases hval : isValidTuple n w1 w2 w3 e = false
      · rw [matWeight4_invalid_zero hcode hval, mul_zero]
      · have hvalT : isValidTuple n w1 w2 w3 e = true := by
          cases hv : isValidTuple n w1 w2 w3 e
          · exact absurd hv hval
          · rfl
        by_cases hp : cert.isPure = true ∧ isPureForbidden d w1 w2 w3 = true
        · have hpf := decide_eq_true_eq.mp hp.2
          rw [matWeight4_pure_zero (hpure hp.1) hpf, mul_zero]
        · have hw1le : w1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw1)
          have hw2c := Finset.mem_Icc.mp hw2
          have hw3c := Finset.mem_Icc.mp hw3
          have he_le_w1 : e ≤ w1 := by
            unfold isValidTuple at hvalT
            rw [decide_eq_true_eq] at hvalT
            exact hvalT.2.2.2.1
          have hchk := horbits w1 hw1le
          unfold checkOrbitsForW1 at hchk
          simp only [List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hchk
          have h1 := hchk (w2 - w1) (by omega)
          have hw2eq : w1 + (w2 - w1) = w2 := by omega
          rw [hw2eq] at h1
          have h2 := h1 (w3 - w2) (by omega)
          have hw3eq : w2 + (w3 - w2) = w3 := by omega
          rw [hw3eq] at h2
          have h3 := h2 e (by omega)
          have hvalTc : isValidTuple cert.n w1 w2 w3 e = true := hvalT
          have hnot_inv : (!isValidTuple cert.n w1 w2 w3 e) = false := by rw [hvalTc]; rfl
          have hnot_pure : (cert.isPure && isPureForbidden cert.d w1 w2 w3) = false := by
            cases hcp : cert.isPure
            · rfl
            · cases hpf : isPureForbidden cert.d w1 w2 w3
              · rfl
              · exact absurd ⟨hcp, hpf⟩ hp
          have hnot_zero : (Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq w3 0 && Nat.beq e 0) = false := by
            cases h' : (Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq w3 0 && Nat.beq e 0)
            · rfl
            · simp [Bool.and_eq_true, Nat.beq_eq] at h'
              exact absurd ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩ hne
          simp only [hnot_inv, hnot_pure, hnot_zero, Bool.false_eq_true, ↓reduceIte] at h3
          rw [SNat.isZero_sound _ h3, zero_mul]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · rw [matWeight4_zero_zero_zero hcode]
          · intro e he he0
            exact hzero_other 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
              0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩)
              0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) e he (by tauto)
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
        · intro w3 hw3 hw30
          refine Finset.sum_eq_zero fun e he =>
            hzero_other 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
              0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) w3 hw3 e he (by tauto)
        · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) h0
      · intro w2 hw2 hw20
        refine Finset.sum_eq_zero fun w3 hw3 => Finset.sum_eq_zero fun e he =>
          hzero_other 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)) w2 hw2 w3 hw3 e he (by tauto)
      · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) h0
    · intro w1 hw1 hw10
      refine Finset.sum_eq_zero fun w2 hw2 => Finset.sum_eq_zero fun w3 hw3 =>
        Finset.sum_eq_zero fun e he => hzero_other w1 hw1 w2 hw2 w3 hw3 e he (by tauto)
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  -- Step 5: Extract strict negativity of (0, 0, 0, 0) from horbits 0!
  have hobj_neg : (orbitCoeffSNat cert 0 0 0 0).toReal < 0 := by
    have hchk := horbits 0 (Nat.zero_le n)
    unfold checkOrbitsForW1 at hchk
    simp only [List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hchk
    have h0 := hchk 0 (by omega) 0 (by omega) 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hval0 : isValidTuple cert.n 0 0 0 0 = true := by unfold isValidTuple; simp
    have hpf0 : isPureForbidden cert.d 0 0 0 = false := by unfold isPureForbidden; simp
    have hnot_pure : (cert.isPure && isPureForbidden cert.d 0 0 0) = false := by simp [hpf0]
    have hnot_inv : (!isValidTuple cert.n 0 0 0 0) = false := by simp [hval0]
    have hz0 : (Nat.beq 0 0 && Nat.beq 0 0 && Nat.beq 0 0 && Nat.beq 0 0) = true := by decide
    simp only [hnot_inv, hnot_pure, hz0, Bool.false_eq_true, ↓reduceIte] at h0
    exact SNat.isNeg_sound _ h0
  rw [hexp_tuple, hgroup, hsum_neg, mul_one] at hL_nonneg
  linarith

end QECC
