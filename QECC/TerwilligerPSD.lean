/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import QECC.MacWilliams
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Representation-Theory Elementary Proof of Terwilliger-Block PSD Constraints

Proves directly from `Gamma_psd` (with zero representation theory, zero Wedderburn–Artin,
and zero $\sqrt{3}$ field extensions) that for every $n$-qubit quantum code $\Pi$ and every
block index $(a, k)$ with $0 \le a \le k$ and $2k - a \le n$, the purely integer-weighted
Terwilliger block matrix
$$E^{(a,k)}_{u, v}(\Pi) = \sum_{w_3, e} \mathrm{terwCoeffInt}(n, a, k, k+u, k+v, w_3, e)\,
  \mathrm{matWeight4}(K, \Pi, k+u, k+v, w_3, e)$$
is positive semidefinite.

The proof peels off $a$ zero-row-sum single-qubit Schur factors $P_2^{\mathrm{int}} = 3 u_2 u_2^\top + u_3 u_3^\top$
and $k - a$ antisymmetric pair Schur factors $(u_0 \otimes u_1 - u_1 \otimes u_0)^{\otimes 2}$,
preserving PSD at every step and evaluating exactly to the closed-form $O(n)$ integer sums
`evalAInt` and `evalPInt`.
-/

@[expose] public section

namespace QECC

open scoped BigOperators Matrix

/-- Descending factorial $m^{\underline{r}} = m (m-1) \cdots (m-r+1)$. -/
def descFac : Nat → Nat → Nat
  | _, 0 => 1
  | m, r + 1 => m * descFac (m - 1) r

lemma descFac_zero_left (r : Nat) (hr : 0 < r) : descFac 0 r = 0 := by
  cases r with
  | zero => omega
  | succ r' => simp [descFac]

lemma descFac_succ_right (m r : Nat) : descFac m (r + 1) = m * descFac (m - 1) r := rfl

/-- Closed-form $O(a)$ integer evaluation of the zero-row-sum $P_2^{\mathrm{int}}$ peeled sum. -/
def evalAInt (p d a : Nat) : ℤ :=
  ∑ g ∈ Finset.range (a + 1),
    ((-2 : ℤ) ^ (a - g)) * ((4 : ℤ) ^ g) * (Nat.choose a g : ℤ) *
    (descFac p g : ℤ) * (descFac d (a - g) : ℤ)

/-- Closed-form $O(kp)$ integer evaluation of the antisymmetric-pair peeled sum. -/
def evalPInt (T Z X Y kp : Nat) : ℤ :=
  ∑ c ∈ Finset.range (kp + 1),
    ((-2 : ℤ) ^ (kp - c)) * ((2 : ℤ) ^ c) * (Nat.choose kp c : ℤ) *
    (descFac T c : ℤ) * (descFac Z c : ℤ) *
    (descFac X (kp - c) : ℤ) * (descFac Y (kp - c) : ℤ)

lemma evalAInt_zero (p d : Nat) : evalAInt p d 0 = 1 := by
  simp [evalAInt, descFac]

lemma evalAInt_succ (p d a : Nat) :
    evalAInt p d (a + 1) =
      4 * (p : ℤ) * evalAInt (p - 1) d a - 2 * (d : ℤ) * evalAInt p (d - 1) a := by
  unfold evalAInt
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  -- Split choose (a+1) g using Pascal's identity for 1 <= g <= a
  have hmid : ∀ g ∈ Finset.range a,
      ((-2 : ℤ) ^ (a + 1 - (g + 1))) * ((4 : ℤ) ^ (g + 1)) * (Nat.choose (a + 1) (g + 1) : ℤ) *
        (descFac p (g + 1) : ℤ) * (descFac d (a + 1 - (g + 1)) : ℤ) =
      4 * (p : ℤ) * (((-2 : ℤ) ^ (a - g)) * ((4 : ℤ) ^ g) * (Nat.choose a g : ℤ) *
        (descFac (p - 1) g : ℤ) * (descFac d (a - g) : ℤ)) -
      2 * (d : ℤ) * (((-2 : ℤ) ^ (a - (g + 1))) * ((4 : ℤ) ^ (g + 1)) * (Nat.choose a (g + 1) : ℤ) *
        (descFac p (g + 1) : ℤ) * (descFac (d - 1) (a - (g + 1)) : ℤ)) := by
    intro g hg
    simp only [Finset.mem_range] at hg
    have hsub1 : a + 1 - (g + 1) = a - g := by omega
    have hsub2 : a - g = (a - (g + 1)) + 1 := by omega
    rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, descFac_succ_right p g, Nat.cast_mul]
    conv_lhs => rw [hsub2, descFac_succ_right d (a - (g + 1)), Nat.cast_mul, pow_succ]
    conv_rhs => rw [hsub2, descFac_succ_right d (a - (g + 1)), Nat.cast_mul, pow_succ]
    rw [pow_succ (4 : ℤ) g]
    ring
  rw [Finset.sum_congr rfl hmid, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Simplify boundary terms (g = 0 and g = a + 1)
  have hb0 : ((-2 : ℤ) ^ (a + 1 - 0)) * ((4 : ℤ) ^ 0) * (Nat.choose (a + 1) 0 : ℤ) *
      (descFac p 0 : ℤ) * (descFac d (a + 1 - 0) : ℤ) =
      -2 * (d : ℤ) * (((-2 : ℤ) ^ (a - 0)) * ((4 : ℤ) ^ 0) * (Nat.choose a 0 : ℤ) *
        (descFac p 0 : ℤ) * (descFac (d - 1) (a - 0) : ℤ)) := by
    simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, descFac, Nat.cast_one,
      mul_one, pow_succ, descFac_succ_right d a, Nat.cast_mul]
    ring
  have hba : ((-2 : ℤ) ^ (a + 1 - (a + 1))) * ((4 : ℤ) ^ (a + 1)) * (Nat.choose (a + 1) (a + 1) : ℤ) *
      (descFac p (a + 1) : ℤ) * (descFac d (a + 1 - (a + 1)) : ℤ) =
      4 * (p : ℤ) * (((-2 : ℤ) ^ (a - a)) * ((4 : ℤ) ^ a) * (Nat.choose a a : ℤ) *
        (descFac (p - 1) a : ℤ) * (descFac d (a - a) : ℤ)) := by
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, descFac, Nat.cast_one,
      mul_one, one_mul, pow_succ, Nat.cast_mul]
    ring
  rw [hb0, hba]
  have hsum1 : ∑ g ∈ Finset.range (a + 1),
      ((-2 : ℤ) ^ (a - g)) * ((4 : ℤ) ^ g) * (Nat.choose a g : ℤ) *
        (descFac (p - 1) g : ℤ) * (descFac d (a - g) : ℤ) =
      (∑ g ∈ Finset.range a,
        ((-2 : ℤ) ^ (a - g)) * ((4 : ℤ) ^ g) * (Nat.choose a g : ℤ) *
          (descFac (p - 1) g : ℤ) * (descFac d (a - g) : ℤ)) +
      (((-2 : ℤ) ^ (a - a)) * ((4 : ℤ) ^ a) * (Nat.choose a a : ℤ) *
        (descFac (p - 1) a : ℤ) * (descFac d (a - a) : ℤ)) :=
    Finset.sum_range_succ _ a
  have hsum2 : ∑ g ∈ Finset.range (a + 1),
      ((-2 : ℤ) ^ (a - g)) * ((4 : ℤ) ^ g) * (Nat.choose a g : ℤ) *
        (descFac p g : ℤ) * (descFac (d - 1) (a - g) : ℤ) =
      (∑ g ∈ Finset.range a,
        ((-2 : ℤ) ^ (a - (g + 1))) * ((4 : ℤ) ^ (g + 1)) * (Nat.choose a (g + 1) : ℤ) *
          (descFac p (g + 1) : ℤ) * (descFac (d - 1) (a - (g + 1)) : ℤ)) +
      (((-2 : ℤ) ^ (a - 0)) * ((4 : ℤ) ^ 0) * (Nat.choose a 0 : ℤ) *
        (descFac p 0 : ℤ) * (descFac (d - 1) (a - 0) : ℤ)) :=
    Finset.sum_range_succ' _ a
  rw [hsum1, hsum2]
  ring

lemma evalPInt_zero (T Z X Y : Nat) : evalPInt T Z X Y 0 = 1 := by
  simp [evalPInt, descFac]

lemma evalPInt_succ (T Z X Y kp : Nat) :
    evalPInt T Z X Y (kp + 1) =
      2 * (T : ℤ) * (Z : ℤ) * evalPInt (T - 1) (Z - 1) X Y kp -
      2 * (X : ℤ) * (Y : ℤ) * evalPInt T Z (X - 1) (Y - 1) kp := by
  unfold evalPInt
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ c ∈ Finset.range kp,
      ((-2 : ℤ) ^ (kp + 1 - (c + 1))) * ((2 : ℤ) ^ (c + 1)) * (Nat.choose (kp + 1) (c + 1) : ℤ) *
        (descFac T (c + 1) : ℤ) * (descFac Z (c + 1) : ℤ) *
        (descFac X (kp + 1 - (c + 1)) : ℤ) * (descFac Y (kp + 1 - (c + 1)) : ℤ) =
      2 * (T : ℤ) * (Z : ℤ) * (((-2 : ℤ) ^ (kp - c)) * ((2 : ℤ) ^ c) * (Nat.choose kp c : ℤ) *
        (descFac (T - 1) c : ℤ) * (descFac (Z - 1) c : ℤ) *
        (descFac X (kp - c) : ℤ) * (descFac Y (kp - c) : ℤ)) -
      2 * (X : ℤ) * (Y : ℤ) * (((-2 : ℤ) ^ (kp - (c + 1))) * ((2 : ℤ) ^ (c + 1)) * (Nat.choose kp (c + 1) : ℤ) *
        (descFac T (c + 1) : ℤ) * (descFac Z (c + 1) : ℤ) *
        (descFac (X - 1) (kp - (c + 1)) : ℤ) * (descFac (Y - 1) (kp - (c + 1)) : ℤ)) := by
    intro c hc
    simp only [Finset.mem_range] at hc
    have hsub1 : kp + 1 - (c + 1) = kp - c := by omega
    have hsub2 : kp - c = (kp - (c + 1)) + 1 := by omega
    rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, descFac_succ_right T c, descFac_succ_right Z c,
      Nat.cast_mul, Nat.cast_mul]
    conv_lhs =>
      rw [hsub2, descFac_succ_right X (kp - (c + 1)), descFac_succ_right Y (kp - (c + 1)),
          Nat.cast_mul, Nat.cast_mul, pow_succ]
    conv_rhs =>
      rw [hsub2, descFac_succ_right X (kp - (c + 1)), descFac_succ_right Y (kp - (c + 1)),
          Nat.cast_mul, Nat.cast_mul, pow_succ]
    rw [pow_succ (2 : ℤ) c]
    ring
  rw [Finset.sum_congr rfl hmid, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hb0 : ((-2 : ℤ) ^ (kp + 1 - 0)) * ((2 : ℤ) ^ 0) * (Nat.choose (kp + 1) 0 : ℤ) *
      (descFac T 0 : ℤ) * (descFac Z 0 : ℤ) *
      (descFac X (kp + 1 - 0) : ℤ) * (descFac Y (kp + 1 - 0) : ℤ) =
      -2 * (X : ℤ) * (Y : ℤ) * (((-2 : ℤ) ^ (kp - 0)) * ((2 : ℤ) ^ 0) * (Nat.choose kp 0 : ℤ) *
        (descFac T 0 : ℤ) * (descFac Z 0 : ℤ) *
        (descFac (X - 1) (kp - 0) : ℤ) * (descFac (Y - 1) (kp - 0) : ℤ)) := by
    simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, descFac, Nat.cast_one,
      mul_one, pow_succ, descFac_succ_right X kp, descFac_succ_right Y kp, Nat.cast_mul]
    ring
  have hba : ((-2 : ℤ) ^ (kp + 1 - (kp + 1))) * ((2 : ℤ) ^ (kp + 1)) * (Nat.choose (kp + 1) (kp + 1) : ℤ) *
      (descFac T (kp + 1) : ℤ) * (descFac Z (kp + 1) : ℤ) *
      (descFac X (kp + 1 - (kp + 1)) : ℤ) * (descFac Y (kp + 1 - (kp + 1)) : ℤ) =
      2 * (T : ℤ) * (Z : ℤ) * (((-2 : ℤ) ^ (kp - kp)) * ((2 : ℤ) ^ kp) * (Nat.choose kp kp : ℤ) *
        (descFac (T - 1) kp : ℤ) * (descFac (Z - 1) kp : ℤ) *
        (descFac X (kp - kp) : ℤ) * (descFac Y (kp - kp) : ℤ)) := by
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, descFac, Nat.cast_one,
      mul_one, one_mul, pow_succ, Nat.cast_mul]
    ring
  rw [hb0, hba]
  have hsum1 := Finset.sum_range_succ (fun c =>
    ((-2 : ℤ) ^ (kp - c)) * ((2 : ℤ) ^ c) * (Nat.choose kp c : ℤ) *
      (descFac (T - 1) c : ℤ) * (descFac (Z - 1) c : ℤ) *
      (descFac X (kp - c) : ℤ) * (descFac Y (kp - c) : ℤ)) kp
  have hsum2 := Finset.sum_range_succ' (fun c =>
    ((-2 : ℤ) ^ (kp - c)) * ((2 : ℤ) ^ c) * (Nat.choose kp c : ℤ) *
      (descFac T c : ℤ) * (descFac Z c : ℤ) *
      (descFac (X - 1) (kp - c) : ℤ) * (descFac (Y - 1) (kp - c) : ℤ)) kp
  rw [hsum1, hsum2]
  ring

/-! ### Elementary Single-Qubit & Pair Schur Kernels -/

def basisU2 (x : Fin 4) : ℝ :=
  match x.val with
  | 1 => 1
  | 2 => -1
  | _ => 0

def basisU3 (x : Fin 4) : ℝ :=
  match x.val with
  | 1 => 1
  | 2 => 1
  | 3 => -2
  | _ => 0

/-- Pure-integer zero-row-sum single-qubit kernel $P_2^{\mathrm{int}} = 3 u_2 u_2^\top + u_3 u_3^\top$. -/
def p2Int (x y : Fin 4) : ℝ :=
  3 * (basisU2 x * basisU2 y) + (basisU3 x * basisU3 y)

lemma p2Int_cases (x y : Fin 4) :
    p2Int x y = if x ≠ 0 ∧ y ≠ 0 then (if x = y then 4 else -2) else 0 := by
  fin_cases x <;> fin_cases y <;> simp [p2Int, basisU2, basisU3] <;> norm_num

/-- Antisymmetric pair vector $(u_0 \otimes u_1 - u_1 \otimes u_0)(x_1, x_2)$. -/
def pairVec (x1 x2 : Fin 4) : ℝ :=
  (if x1 = 0 ∧ x2 ≠ 0 then 1 else 0) - (if x1 ≠ 0 ∧ x2 = 0 then 1 else 0)

lemma pairVec_mul_cases (x1 x2 y1 y2 : Fin 4) :
    pairVec x1 x2 * pairVec y1 y2 =
      if (x1 = 0 ∧ y1 = 0 ∧ x2 ≠ 0 ∧ y2 ≠ 0) ∨ (x2 = 0 ∧ y2 = 0 ∧ x1 ≠ 0 ∧ y1 ≠ 0) then 1
      else if (x1 = 0 ∧ y1 ≠ 0 ∧ x2 ≠ 0 ∧ y2 = 0) ∨ (x1 ≠ 0 ∧ y1 = 0 ∧ x2 = 0 ∧ y2 ≠ 0) then -1
      else 0 := by
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp [pairVec]

/-- Recursively peeled antisymmetric-pair kernel on coordinate subset `S`. -/
def embSumP {n : Nat} (S : Finset (Fin n)) : Nat → PauliWord n → PauliWord n → ℝ
  | 0, _, _ => 1
  | kp + 1, x, y =>
      ∑ r ∈ S, ∑ s ∈ S.erase r,
        (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y

/-- Recursively peeled zero-row-sum + pair kernel on coordinate subset `S`. -/
def embSumAP {n : Nat} (S : Finset (Fin n)) : Nat → Nat → PauliWord n → PauliWord n → ℝ
  | 0, kp, x, y => embSumP S kp x y
  | a + 1, kp, x, y =>
      ∑ c ∈ S, p2Int (x c) (y c) * embSumAP (S.erase c) a kp x y

/-- Schur product with any rank-1 kernel preserves PSD. -/
lemma psd_schur_rank1 {α : Type*} [Fintype α] {G : α → α → ℝ}
    (hG : ∀ f : α → ℝ, 0 ≤ ∑ x, ∑ y, f x * f y * G x y) (u : α → ℝ) :
    ∀ f : α → ℝ, 0 ≤ ∑ x, ∑ y, f x * f y * ((u x * u y) * G x y) := by
  intro f
  have h := hG (fun x => f x * u x)
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma embSumP_psd {n : Nat} {G : PauliWord n → PauliWord n → ℝ}
    (hG : ∀ f : PauliWord n → ℝ, 0 ≤ ∑ x, ∑ y, f x * f y * G x y) :
    ∀ (kp : Nat) (S : Finset (Fin n)) (f : PauliWord n → ℝ),
      0 ≤ ∑ x, ∑ y, f x * f y * (embSumP S kp x y * G x y)
  | 0, S, f => by simpa [embSumP] using hG f
  | kp + 1, S, f => by
    have hrew : ∑ x : PauliWord n, ∑ y : PauliWord n,
        f x * f y * (embSumP S (kp + 1) x y * G x y) =
        ∑ r ∈ S, ∑ s ∈ S.erase r,
          ∑ x : PauliWord n, ∑ y : PauliWord n,
            f x * f y * ((pairVec (x r) (x s) * pairVec (y r) (y s)) *
              (embSumP ((S.erase r).erase s) kp x y * G x y)) := by
      simp only [embSumP, Finset.sum_mul, Finset.mul_sum]
      trans (∑ x : PauliWord n, ∑ r ∈ S, ∑ y : PauliWord n, ∑ s ∈ S.erase r,
          f x * f y * ((pairVec (x r) (x s) * pairVec (y r) (y s)) *
            embSumP ((S.erase r).erase s) kp x y * G x y))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        trans (∑ x : PauliWord n, ∑ s ∈ S.erase r, ∑ y : PauliWord n,
            f x * f y * ((pairVec (x r) (x s) * pairVec (y r) (y s)) *
              embSumP ((S.erase r).erase s) kp x y * G x y))
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => by ring
    rw [hrew]
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
    exact psd_schur_rank1 (embSumP_psd hG kp ((S.erase r).erase s))
      (fun x => pairVec (x r) (x s)) f

lemma embSumAP_psd {n : Nat} {G : PauliWord n → PauliWord n → ℝ}
    (hG : ∀ f : PauliWord n → ℝ, 0 ≤ ∑ x, ∑ y, f x * f y * G x y) :
    ∀ (a kp : Nat) (S : Finset (Fin n)) (f : PauliWord n → ℝ),
      0 ≤ ∑ x, ∑ y, f x * f y * (embSumAP S a kp x y * G x y)
  | 0, kp, S, f => embSumP_psd hG kp S f
  | a + 1, kp, S, f => by
    have hrew : ∑ x : PauliWord n, ∑ y : PauliWord n,
        f x * f y * (embSumAP S (a + 1) kp x y * G x y) =
        ∑ c ∈ S,
          (3 * (∑ x, ∑ y, f x * f y * ((basisU2 (x c) * basisU2 (y c)) * (embSumAP (S.erase c) a kp x y * G x y))) +
           (∑ x, ∑ y, f x * f y * ((basisU3 (x c) * basisU3 (y c)) * (embSumAP (S.erase c) a kp x y * G x y)))) := by
      simp only [embSumAP, p2Int, Finset.sum_mul, Finset.mul_sum]
      trans (∑ x : PauliWord n, ∑ c ∈ S, ∑ y : PauliWord n,
          f x * f y * ((3 * (basisU2 (x c) * basisU2 (y c)) + basisU3 (x c) * basisU3 (y c)) *
            embSumAP (S.erase c) a kp x y * G x y))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hrew]
    refine Finset.sum_nonneg fun c _ => add_nonneg ?_ ?_
    · exact mul_nonneg (by norm_num) (psd_schur_rank1 (embSumAP_psd hG a kp (S.erase c)) (fun x => basisU2 (x c)) f)
    · exact psd_schur_rank1 (embSumAP_psd hG a kp (S.erase c)) (fun x => basisU3 (x c)) f

/-! ### Exact Closed-Form Evaluation of `embSumP` and `embSumAP` -/

lemma embSumP_eq_evalPInt {n : Nat} (x y : PauliWord n) :
    ∀ (kp : Nat) (S : Finset (Fin n)),
      embSumP S kp x y =
        (evalPInt
          (S.filter fun i => x i ≠ 0 ∧ y i ≠ 0).card
          (S.filter fun i => x i = 0 ∧ y i = 0).card
          (S.filter fun i => x i ≠ 0 ∧ y i = 0).card
          (S.filter fun i => x i = 0 ∧ y i ≠ 0).card
          kp : ℝ)
  | 0, S => by simp [embSumP, evalPInt_zero]
  | kp + 1, S => by
    simp only [embSumP, evalPInt_succ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    set Tset := S.filter fun i => x i ≠ 0 ∧ y i ≠ 0
    set Zset := S.filter fun i => x i = 0 ∧ y i = 0
    set Xset := S.filter fun i => x i ≠ 0 ∧ y i = 0
    set Yset := S.filter fun i => x i = 0 ∧ y i ≠ 0
    -- Helper: cardinalities after erasing r and s from two distinct buckets
    have hcard_TZ : ∀ r ∈ Tset, ∀ s ∈ Zset,
        embSumP ((S.erase r).erase s) kp x y =
        (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
      intro r hr s hs
      rw [embSumP_eq_evalPInt x y kp ((S.erase r).erase s)]
      have hne : r ≠ s := by
        intro heq; subst heq
        simp only [Tset, Zset, Finset.mem_filter] at hr hs
        exact hr.2.1 hs.2.1
      have hrS : r ∈ S := (Finset.mem_filter.mp hr).1
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hT : (((S.erase r).erase s).filter fun i => x i ≠ 0 ∧ y i ≠ 0) = Tset.erase r := by
        ext i; simp only [Tset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hir, hiS⟩, hxy⟩; exact ⟨hir, hiS, hxy⟩
        · rintro ⟨hir, hiS, hxy⟩
          refine ⟨⟨?_, hir, hiS⟩, hxy⟩
          intro his; subst his; exact hxy.1 (Finset.mem_filter.mp hs).2.1
      have hZ : (((S.erase r).erase s).filter fun i => x i = 0 ∧ y i = 0) = Zset.erase s := by
        ext i; simp only [Zset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨his, _, hiS⟩, hxy⟩; exact ⟨his, hiS, hxy⟩
        · rintro ⟨his, hiS, hxy⟩
          refine ⟨⟨his, ?_, hiS⟩, hxy⟩
          intro hir; subst hir; exact (Finset.mem_filter.mp hr).2.1 hxy.1
      have hX : (((S.erase r).erase s).filter fun i => x i ≠ 0 ∧ y i = 0) = Xset := by
        ext i; simp only [Xset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hiS⟩, hxy⟩; exact ⟨hiS, hxy⟩
        · rintro ⟨hiS, hxy⟩
          refine ⟨⟨?_, ?_, hiS⟩, hxy⟩
          · intro his; subst his; exact hxy.1 (Finset.mem_filter.mp hs).2.1
          · intro hir; subst hir; exact (Finset.mem_filter.mp hr).2.2 hxy.2
      have hY : (((S.erase r).erase s).filter fun i => x i = 0 ∧ y i ≠ 0) = Yset := by
        ext i; simp only [Yset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hiS⟩, hxy⟩; exact ⟨hiS, hxy⟩
        · rintro ⟨hiS, hxy⟩
          refine ⟨⟨?_, ?_, hiS⟩, hxy⟩
          · intro his; subst his; exact hxy.2 (Finset.mem_filter.mp hs).2.2
          · intro hir; subst hir; exact (Finset.mem_filter.mp hr).2.1 hxy.1
      rw [hT, hZ, hX, hY, Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hs]
    have hcard_XY : ∀ r ∈ Xset, ∀ s ∈ Yset,
        embSumP ((S.erase r).erase s) kp x y =
        (evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ) := by
      intro r hr s hs
      rw [embSumP_eq_evalPInt x y kp ((S.erase r).erase s)]
      have hT : (((S.erase r).erase s).filter fun i => x i ≠ 0 ∧ y i ≠ 0) = Tset := by
        ext i; simp only [Tset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hiS⟩, hxy⟩; exact ⟨hiS, hxy⟩
        · rintro ⟨hiS, hxy⟩
          refine ⟨⟨?_, ?_, hiS⟩, hxy⟩
          · intro his; subst his; exact hxy.1 (Finset.mem_filter.mp hs).2.1
          · intro hir; subst hir; exact hxy.2 (Finset.mem_filter.mp hr).2.2
      have hZ : (((S.erase r).erase s).filter fun i => x i = 0 ∧ y i = 0) = Zset := by
        ext i; simp only [Zset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hiS⟩, hxy⟩; exact ⟨hiS, hxy⟩
        · rintro ⟨hiS, hxy⟩
          refine ⟨⟨?_, ?_, hiS⟩, hxy⟩
          · intro his; subst his; exact (Finset.mem_filter.mp hs).2.2 hxy.2
          · intro hir; subst hir; exact (Finset.mem_filter.mp hr).2.1 hxy.1
      have hX : (((S.erase r).erase s).filter fun i => x i ≠ 0 ∧ y i = 0) = Xset.erase r := by
        ext i; simp only [Xset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hir, hiS⟩, hxy⟩; exact ⟨hir, hiS, hxy⟩
        · rintro ⟨hir, hiS, hxy⟩
          refine ⟨⟨?_, hir, hiS⟩, hxy⟩
          intro his; subst his; exact hxy.1 (Finset.mem_filter.mp hs).2.1
      have hY : (((S.erase r).erase s).filter fun i => x i = 0 ∧ y i ≠ 0) = Yset.erase s := by
        ext i; simp only [Yset, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨his, _, hiS⟩, hxy⟩; exact ⟨his, hiS, hxy⟩
        · rintro ⟨his, hiS, hxy⟩
          refine ⟨⟨his, ?_, hiS⟩, hxy⟩
          intro hir; subst hir; exact hxy.2 (Finset.mem_filter.mp hr).2.2
      rw [hT, hZ, hX, hY, Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hs]
    -- Partition r ∈ S into Tset ∪ Zset ∪ Xset ∪ Yset
    have hS_part : ∀ (f : Fin n → ℝ),
        ∑ r ∈ S, f r = (∑ r ∈ Tset, f r) + (∑ r ∈ Zset, f r) + (∑ r ∈ Xset, f r) + (∑ r ∈ Yset, f r) := by
      intro f
      have h1 : S = (S.filter fun i => x i ≠ 0) ∪ (S.filter fun i => ¬(x i ≠ 0)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]; by_cases hx : x i = 0 <;> tauto
      have hd1 : Disjoint (S.filter fun i => x i ≠ 0) (S.filter fun i => ¬(x i ≠ 0)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h2 : (S.filter fun i => x i ≠ 0) = Tset ∪ Xset := by
        ext i; simp only [Tset, Xset, Finset.mem_union, Finset.mem_filter]; by_cases hy : y i = 0 <;> tauto
      have hd2 : Disjoint Tset Xset := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have h3 : (S.filter fun i => ¬(x i ≠ 0)) = Zset ∪ Yset := by
        ext i; simp only [Zset, Yset, Finset.mem_union, Finset.mem_filter, not_not]; by_cases hy : y i = 0 <;> tauto
      have hd3 : Disjoint Zset Yset := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      conv_lhs => rw [h1, Finset.sum_union hd1, h2, h3, Finset.sum_union hd2, Finset.sum_union hd3]
      ring
    rw [hS_part]
    -- Evaluate each of the 4 buckets for r!
    have h_T : ∑ r ∈ Tset, ∑ s ∈ S.erase r,
        (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
        (Tset.card : ℝ) * (Zset.card : ℝ) *
          (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
      have hrow : ∀ r ∈ Tset,
          ∑ s ∈ S.erase r, (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
          (Zset.card : ℝ) * (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
        intro r hr
        have hrx := (Finset.mem_filter.mp hr).2.1
        have hry := (Finset.mem_filter.mp hr).2.2
        have hsub : Zset ⊆ S.erase r := by
          intro s hs; rw [Finset.mem_erase]
          refine ⟨?_, (Finset.mem_filter.mp hs).1⟩
          intro heq; subst heq; exact hrx (Finset.mem_filter.mp hs).2.1
        rw [← Finset.sum_subset hsub]
        · have hconst : ∀ s ∈ Zset,
              (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
              (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
            intro s hs
            have hsx := (Finset.mem_filter.mp hs).2.1
            have hsy := (Finset.mem_filter.mp hs).2.2
            rw [pairVec_mul_cases, hcard_TZ r hr s hs]
            simp [hrx, hry, hsx, hsy]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        · intro s hs hsZ
          rw [pairVec_mul_cases]
          have hnot : ¬(x s = 0 ∧ y s = 0) := by
            intro h0; exact hsZ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs, h0⟩)
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨h1a, _, _, _⟩ | ⟨h1a, h1b, _, _⟩
            · exact hrx h1a
            · exact hnot ⟨h1a, h1b⟩
          · exfalso; rcases h2 with ⟨h2a, _, _, _⟩ | ⟨_, h2b, _, _⟩
            · exact hrx h2a
            · exact hry h2b
          · simp
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring
    have h_Z : ∑ r ∈ Zset, ∑ s ∈ S.erase r,
        (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
        (Tset.card : ℝ) * (Zset.card : ℝ) *
          (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
      have hrow : ∀ r ∈ Zset,
          ∑ s ∈ S.erase r, (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
          (Tset.card : ℝ) * (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
        intro r hr
        have hrx := (Finset.mem_filter.mp hr).2.1
        have hry := (Finset.mem_filter.mp hr).2.2
        have hsub : Tset ⊆ S.erase r := by
          intro s hs; rw [Finset.mem_erase]
          refine ⟨?_, (Finset.mem_filter.mp hs).1⟩
          intro heq; subst heq; exact (Finset.mem_filter.mp hs).2.1 hrx
        rw [← Finset.sum_subset hsub]
        · have hconst : ∀ s ∈ Tset,
              (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
              (evalPInt (Tset.card - 1) (Zset.card - 1) Xset.card Yset.card kp : ℝ) := by
            intro s hs
            have hsx := (Finset.mem_filter.mp hs).2.1
            have hsy := (Finset.mem_filter.mp hs).2.2
            rw [pairVec_mul_cases, Finset.erase_right_comm, hcard_TZ s hs r hr]
            simp [hrx, hry, hsx, hsy]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        · intro s hs hsT
          rw [pairVec_mul_cases]
          have hnot : ¬(x s ≠ 0 ∧ y s ≠ 0) := by
            intro h0; exact hsT (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs, h0⟩)
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨_, _, h1c, h1d⟩ | ⟨_, _, h1c, _⟩
            · exact hnot ⟨h1c, h1d⟩
            · exact h1c hrx
          · exfalso; rcases h2 with ⟨_, h2b, _, _⟩ | ⟨h2a, _, _, _⟩
            · exact h2b hry
            · exact h2a hrx
          · simp
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring
    have h_X : ∑ r ∈ Xset, ∑ s ∈ S.erase r,
        (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
        -(Xset.card : ℝ) * (Yset.card : ℝ) *
          (evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ) := by
      have hrow : ∀ r ∈ Xset,
          ∑ s ∈ S.erase r, (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
          -((Yset.card : ℝ) * (evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ)) := by
        intro r hr
        have hrx := (Finset.mem_filter.mp hr).2.1
        have hry := (Finset.mem_filter.mp hr).2.2
        have hsub : Yset ⊆ S.erase r := by
          intro s hs; rw [Finset.mem_erase]
          refine ⟨?_, (Finset.mem_filter.mp hs).1⟩
          intro heq; subst heq; exact hrx (Finset.mem_filter.mp hs).2.1
        rw [← Finset.sum_subset hsub]
        · have hconst : ∀ s ∈ Yset,
              (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
              -(evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ) := by
            intro s hs
            have hsx := (Finset.mem_filter.mp hs).2.1
            have hsy := (Finset.mem_filter.mp hs).2.2
            rw [pairVec_mul_cases, hcard_XY r hr s hs]
            simp [hrx, hry, hsx, hsy]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
        · intro s hs hsY
          rw [pairVec_mul_cases]
          have hnot : ¬(x s = 0 ∧ y s ≠ 0) := by
            intro h0; exact hsY (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs, h0⟩)
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨h1a, _, _, _⟩ | ⟨_, _, _, h1d⟩
            · exact hrx h1a
            · exact h1d hry
          · exfalso; rcases h2 with ⟨h2a, _, _, _⟩ | ⟨_, _, h2c, h2d⟩
            · exact hrx h2a
            · exact hnot ⟨h2c, h2d⟩
          · simp
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring
    have h_Y : ∑ r ∈ Yset, ∑ s ∈ S.erase r,
        (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
        -(Xset.card : ℝ) * (Yset.card : ℝ) *
          (evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ) := by
      have hrow : ∀ r ∈ Yset,
          ∑ s ∈ S.erase r, (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
          -((Xset.card : ℝ) * (evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ)) := by
        intro r hr
        have hrx := (Finset.mem_filter.mp hr).2.1
        have hry := (Finset.mem_filter.mp hr).2.2
        have hsub : Xset ⊆ S.erase r := by
          intro s hs; rw [Finset.mem_erase]
          refine ⟨?_, (Finset.mem_filter.mp hs).1⟩
          intro heq; subst heq; exact (Finset.mem_filter.mp hs).2.1 hrx
        rw [← Finset.sum_subset hsub]
        · have hconst : ∀ s ∈ Xset,
              (pairVec (x r) (x s) * pairVec (y r) (y s)) * embSumP ((S.erase r).erase s) kp x y =
              -(evalPInt Tset.card Zset.card (Xset.card - 1) (Yset.card - 1) kp : ℝ) := by
            intro s hs
            have hsx := (Finset.mem_filter.mp hs).2.1
            have hsy := (Finset.mem_filter.mp hs).2.2
            rw [pairVec_mul_cases, Finset.erase_right_comm, hcard_XY s hs r hr]
            simp [hrx, hry, hsx, hsy]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
        · intro s hs hsX
          rw [pairVec_mul_cases]
          have hnot : ¬(x s ≠ 0 ∧ y s = 0) := by
            intro h0; exact hsX (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs, h0⟩)
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨_, h1b, _, _⟩ | ⟨_, _, h1c, _⟩
            · exact hry h1b
            · exact h1c hrx
          · exfalso; rcases h2 with ⟨_, _, h2c, h2d⟩ | ⟨h2a, _, _, _⟩
            · exact hnot ⟨h2c, h2d⟩
            · exact h2a hrx
          · simp
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h_T, h_Z, h_X, h_Y]
    ring

lemma embSumAP_eq_evalA_evalP {n : Nat} (x y : PauliWord n) :
    ∀ (a kp : Nat) (S : Finset (Fin n)),
      embSumAP S a kp x y =
        (evalAInt
          (S.filter fun i => x i ≠ 0 ∧ x i = y i).card
          (S.filter fun i => x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i).card
          a : ℝ) *
        (evalPInt
          ((S.filter fun i => x i ≠ 0 ∧ y i ≠ 0).card - a)
          (S.filter fun i => x i = 0 ∧ y i = 0).card
          (S.filter fun i => x i ≠ 0 ∧ y i = 0).card
          (S.filter fun i => x i = 0 ∧ y i ≠ 0).card
          kp : ℝ)
  | 0, kp, S => by
    simp only [embSumAP, evalAInt_zero, Int.cast_one, one_mul, Nat.sub_zero]
    exact embSumP_eq_evalPInt x y kp S
  | a + 1, kp, S => by
    simp only [embSumAP, evalAInt_succ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    set Pset := S.filter fun i => x i ≠ 0 ∧ x i = y i
    set Dset := S.filter fun i => x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i
    set Tset := S.filter fun i => x i ≠ 0 ∧ y i ≠ 0
    set Zset := S.filter fun i => x i = 0 ∧ y i = 0
    set Xset := S.filter fun i => x i ≠ 0 ∧ y i = 0
    set Yset := S.filter fun i => x i = 0 ∧ y i ≠ 0
    have hTsub : Tset ⊆ S := Finset.filter_subset _ S
    have hTpart : Tset = Pset ∪ Dset := by
      ext i; simp only [Tset, Pset, Dset, Finset.mem_union, Finset.mem_filter]
      by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> by_cases hxy : x i = y i <;> simp_all
    have hPDdisj : Disjoint Pset Dset := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    -- Sum over S reduces to Pset ∪ Dset since p2Int = 0 outside Tset
    rw [← Finset.sum_subset hTsub]
    · rw [hTpart, Finset.sum_union hPDdisj]
      -- Bucket 1: c ∈ Pset (p2Int = 4)
      have hP : ∑ c ∈ Pset, p2Int (x c) (y c) * embSumAP (S.erase c) a kp x y =
          4 * (Pset.card : ℝ) * (evalAInt (Pset.card - 1) Dset.card a : ℝ) *
            (evalPInt (Tset.card - (a + 1)) Zset.card Xset.card Yset.card kp : ℝ) := by
        have hterm : ∀ c ∈ Pset,
            p2Int (x c) (y c) * embSumAP (S.erase c) a kp x y =
            4 * (evalAInt (Pset.card - 1) Dset.card a : ℝ) *
              (evalPInt (Tset.card - (a + 1)) Zset.card Xset.card Yset.card kp : ℝ) := by
          intro c hc
          have hcx := (Finset.mem_filter.mp hc).2.1
          have hce := (Finset.mem_filter.mp hc).2.2
          have hcy : y c ≠ 0 := hce ▸ hcx
          have hcT : c ∈ Tset := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hcx, hcy⟩
          rw [p2Int_cases, embSumAP_eq_evalA_evalP x y a kp (S.erase c)]
          have hp2 : (if x c ≠ 0 ∧ y c ≠ 0 then if x c = y c then (4 : ℝ) else -2 else 0) = 4 := by
            simp [hcy, hce]
          rw [hp2]
          have hP' : ((S.erase c).filter fun i => x i ≠ 0 ∧ x i = y i) = Pset.erase c := by
            ext i; simp only [Pset, Finset.mem_filter, Finset.mem_erase]; tauto
          have hD' : ((S.erase c).filter fun i => x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i) = Dset := by
            ext i; simp only [Dset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact h.2.2 hce
          have hT' : ((S.erase c).filter fun i => x i ≠ 0 ∧ y i ≠ 0) = Tset.erase c := by
            ext i; simp only [Tset, Finset.mem_filter, Finset.mem_erase]; tauto
          have hZ' : ((S.erase c).filter fun i => x i = 0 ∧ y i = 0) = Zset := by
            ext i; simp only [Zset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hcx h.1
          have hX' : ((S.erase c).filter fun i => x i ≠ 0 ∧ y i = 0) = Xset := by
            ext i; simp only [Xset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hcy h.2
          have hY' : ((S.erase c).filter fun i => x i = 0 ∧ y i ≠ 0) = Yset := by
            ext i; simp only [Yset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hcx h.1
          rw [hP', hD', hT', hZ', hX', hY', Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hcT]
          have hsub : Tset.card - 1 - a = Tset.card - (a + 1) := by omega
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      -- Bucket 2: c ∈ Dset (p2Int = -2)
      have hD : ∑ c ∈ Dset, p2Int (x c) (y c) * embSumAP (S.erase c) a kp x y =
          -2 * (Dset.card : ℝ) * (evalAInt Pset.card (Dset.card - 1) a : ℝ) *
            (evalPInt (Tset.card - (a + 1)) Zset.card Xset.card Yset.card kp : ℝ) := by
        have hterm : ∀ c ∈ Dset,
            p2Int (x c) (y c) * embSumAP (S.erase c) a kp x y =
            -2 * (evalAInt Pset.card (Dset.card - 1) a : ℝ) *
              (evalPInt (Tset.card - (a + 1)) Zset.card Xset.card Yset.card kp : ℝ) := by
          intro c hc
          have hcx := (Finset.mem_filter.mp hc).2.1
          have hcy := (Finset.mem_filter.mp hc).2.2.1
          have hne := (Finset.mem_filter.mp hc).2.2.2
          have hcT : c ∈ Tset := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hcx, hcy⟩
          rw [p2Int_cases, embSumAP_eq_evalA_evalP x y a kp (S.erase c)]
          have hp2 : (if x c ≠ 0 ∧ y c ≠ 0 then if x c = y c then (4 : ℝ) else -2 else 0) = -2 := by
            simp [hcx, hcy, hne]
          rw [hp2]
          have hP' : ((S.erase c).filter fun i => x i ≠ 0 ∧ x i = y i) = Pset := by
            ext i; simp only [Pset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hne h.2
          have hD' : ((S.erase c).filter fun i => x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i) = Dset.erase c := by
            ext i; simp only [Dset, Finset.mem_filter, Finset.mem_erase]; tauto
          have hT' : ((S.erase c).filter fun i => x i ≠ 0 ∧ y i ≠ 0) = Tset.erase c := by
            ext i; simp only [Tset, Finset.mem_filter, Finset.mem_erase]; tauto
          have hZ' : ((S.erase c).filter fun i => x i = 0 ∧ y i = 0) = Zset := by
            ext i; simp only [Zset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hcx h.1
          have hX' : ((S.erase c).filter fun i => x i ≠ 0 ∧ y i = 0) = Xset := by
            ext i; simp only [Xset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hcy h.2
          have hY' : ((S.erase c).filter fun i => x i = 0 ∧ y i ≠ 0) = Yset := by
            ext i; simp only [Yset, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiS⟩, h⟩; exact ⟨hiS, h⟩
            · rintro ⟨hiS, h⟩; refine ⟨⟨?_, hiS⟩, h⟩; intro he; subst he; exact hcx h.1
          rw [hP', hD', hT', hZ', hX', hY', Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hcT]
          have hsub : Tset.card - 1 - a = Tset.card - (a + 1) := by omega
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hP, hD, ← hTpart]; ring
    · intro c hc hcT
      rw [p2Int_cases]
      have hnot : ¬(x c ≠ 0 ∧ y c ≠ 0) := by
        intro h0; exact hcT (Finset.mem_filter.mpr ⟨hc, h0⟩)
      simp [hnot]

/-! ### Orbit-Coordinate Evaluation and Main Block PSD Theorem -/

/-- Pure integer Terwilliger kernel coefficient in `(w1, w2, w3, e)` orbit coordinates.
Matches the peeled-kernel fiber coefficient on every realizable Pauli fiber (when `t < a`,
`evalAInt p e a = 0` so the product vanishes identically). -/
def terwCoeffInt (n a k w1 w2 w3 e : Nat) : ℤ :=
  let t := (w1 + w2 + e - w3) / 2
  let p := (w1 + w2 - w3 - e) / 2
  evalAInt p e a * evalPInt (t - a) (n + t - w1 - w2) (w1 - t) (w2 - t) (k - a)

lemma pauliXor1_ne_zero_iff (a b : Fin 4) :
    pauliXor1 a b ≠ 0 ↔ (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∨ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by
  fin_cases a <;> fin_cases b <;> decide

lemma pauli_bucket_cards {n : Nat} (x y : PauliWord n) :
    let w1 := pauliWeight x
    let w2 := pauliWeight y
    let w3 := pauliWeight (pauliXor x y)
    let e := sympInner x y
    let t := overlapCount x y
    let p := matchCount x y
    t = p + e ∧
    w3 + t + p = w1 + w2 ∧
    (Finset.univ.filter fun i : Fin n => x i ≠ 0 ∧ y i = 0).card = w1 - t ∧
    (Finset.univ.filter fun i : Fin n => x i = 0 ∧ y i ≠ 0).card = w2 - t ∧
    (Finset.univ.filter fun i : Fin n => x i = 0 ∧ y i = 0).card = n + t - w1 - w2 := by
  -- Partition Fin n into 5 disjoint buckets: P, D, X, Y, Z
  set P := Finset.univ.filter fun i : Fin n => x i ≠ 0 ∧ x i = y i
  set D := Finset.univ.filter fun i : Fin n => x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i
  set X := Finset.univ.filter fun i : Fin n => x i ≠ 0 ∧ y i = 0
  set Y := Finset.univ.filter fun i : Fin n => x i = 0 ∧ y i ≠ 0
  set Z := Finset.univ.filter fun i : Fin n => x i = 0 ∧ y i = 0
  have hT_eq : (Finset.univ.filter fun i : Fin n => x i ≠ 0 ∧ y i ≠ 0) = P ∪ D := by
    ext i; simp only [P, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> by_cases hxy : x i = y i <;> simp_all
  have hPD : Disjoint P D := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hTcard : overlapCount x y = matchCount x y + sympInner x y := by
    unfold overlapCount matchCount sympInner
    rw [hT_eq, Finset.card_union_of_disjoint hPD]
  have hW1_eq : (Finset.univ.filter fun i : Fin n => x i ≠ 0) = (P ∪ D) ∪ X := by
    ext i; simp only [P, D, X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hy : y i = 0 <;> by_cases hxy : x i = y i <;> tauto
  have hTX : Disjoint (P ∪ D) X := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, D, X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨h1a, h1b⟩ | ⟨_, h1b, _⟩
    · exact h1a (h1b.trans h2.2)
    · exact h1b h2.2
  have hW1card : pauliWeight x = overlapCount x y + X.card := by
    unfold pauliWeight overlapCount
    rw [hW1_eq, Finset.card_union_of_disjoint hTX, hT_eq]
  have hW2_eq : (Finset.univ.filter fun i : Fin n => y i ≠ 0) = (P ∪ D) ∪ Y := by
    ext i; simp only [P, D, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> by_cases hxy : x i = y i <;> simp_all
  have hTY : Disjoint (P ∪ D) Y := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, D, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨h1a, _⟩ | ⟨h1a, _, _⟩
    · exact h1a h2.1
    · exact h1a h2.1
  have hW2card : pauliWeight y = overlapCount x y + Y.card := by
    unfold pauliWeight overlapCount
    rw [hW2_eq, Finset.card_union_of_disjoint hTY, hT_eq]
  have hW3_eq : (Finset.univ.filter fun i : Fin n => pauliXor x y i ≠ 0) = D ∪ X ∪ Y := by
    ext i; simp only [D, X, Y, pauliXor, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      pauliXor1_ne_zero_iff]
    tauto
  have hDX : Disjoint D X := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2
  have hDXY : Disjoint (D ∪ X) Y := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [D, X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨h1a, _, _⟩ | ⟨h1a, _⟩ <;> exact h1a h2.1
  have hW3card : pauliWeight (pauliXor x y) = sympInner x y + X.card + Y.card := by
    unfold pauliWeight sympInner
    rw [hW3_eq, Finset.card_union_of_disjoint hDXY, Finset.card_union_of_disjoint hDX]
  have hAll_eq : (Finset.univ : Finset (Fin n)) = ((P ∪ D) ∪ X ∪ Y) ∪ Z := by
    ext i; simp only [P, D, X, Y, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> by_cases hxy : x i = y i <;> tauto
  have hAllZ : Disjoint ((P ∪ D) ∪ X ∪ Y) Z := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, D, X, Y, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ((⟨h1a, _⟩ | ⟨h1a, _, _⟩) | ⟨h1a, _⟩) | ⟨_, h1b⟩
    · exact h1a h2.1
    · exact h1a h2.1
    · exact h1a h2.1
    · exact h1b h2.2
  have hTXY : Disjoint ((P ∪ D) ∪ X) Y := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, D, X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (⟨h1a, _⟩ | ⟨h1a, _, _⟩) | ⟨h1a, _⟩ <;> exact h1a h2.1
  have hNcard : n = overlapCount x y + X.card + Y.card + Z.card := by
    have h1 : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hPDcard : (P ∪ D).card = overlapCount x y := by rw [← hT_eq]; rfl
    have h2 : (Finset.univ : Finset (Fin n)).card = (P ∪ D).card + X.card + Y.card + Z.card := by
      rw [hAll_eq, Finset.card_union_of_disjoint hAllZ, Finset.card_union_of_disjoint hTXY,
        Finset.card_union_of_disjoint hTX]
    omega
  refine ⟨hTcard, ?_, ?_, ?_, ?_⟩ <;> omega

lemma embSumAP_eq_terwCoeffInt {n : Nat} (a k : Nat) (x y : PauliWord n) :
    embSumAP Finset.univ a (k - a) x y =
      (terwCoeffInt n a k (pauliWeight x) (pauliWeight y) (pauliWeight (pauliXor x y)) (sympInner x y) : ℝ) := by
  rw [embSumAP_eq_evalA_evalP x y a (k - a) Finset.univ]
  rcases pauli_bucket_cards x y with ⟨htpe, hw3, hX, hY, hZ⟩
  unfold terwCoeffInt
  have ht_eq : (pauliWeight x + pauliWeight y + sympInner x y - pauliWeight (pauliXor x y)) / 2 =
      overlapCount x y := by omega
  have hp_eq : (pauliWeight x + pauliWeight y - pauliWeight (pauliXor x y) - sympInner x y) / 2 =
      matchCount x y := by omega
  rw [ht_eq, hp_eq, hX, hY, hZ]
  push_cast
  rfl

/-- Main Zero-Representation-Theory Terwilliger Block PSD Theorem:
For any $((n, K, d))_2$ quantum code $\Pi$, any block $(a, k)$ with $a \le k$ and $2k - a \le n$,
and any real vector $v$ indexed by block rows $u \in \{0, \dots, n+a-2k\}$,
the quadratic form of the integer-weighted Terwilliger block $E^{(a,k)}(\Pi)$ is nonnegative. -/
theorem terwBlock_psd {n K d a k : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (m : Nat) (rowW : Fin m → Nat) (v : Fin m → ℝ) :
    0 ≤ ∑ u : Fin m, ∑ v' : Fin m, v u * v v' *
      ∑ w3 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
        (terwCoeffInt n a k (rowW u) (rowW v') w3 e : ℝ) *
        matWeight4 K P (rowW u) (rowW v') w3 e := by
  -- Define test function f(x) = ∑_{u : rowW u = wt x} v u
  let f : PauliWord n → ℝ := fun x => ∑ u : Fin m, if pauliWeight x = rowW u then v u else 0
  have hpsd := embSumAP_psd (Gamma_psd hcode) a (k - a) Finset.univ f
  refine le_trans hpsd (le_of_eq ?_)
  -- Expand f x * f y = ∑ u, ∑ v', (if wt x = rowW u then v u else 0) * (if wt y = rowW v' then v v' else 0)
  have hexp : ∑ x : PauliWord n, ∑ y : PauliWord n,
        f x * f y * (embSumAP Finset.univ a (k - a) x y * Gamma K P x y) =
      ∑ u : Fin m, ∑ v' : Fin m, v u * v v' *
        ∑ ab ∈ Finset.univ.filter (fun ab : PauliWord n × PauliWord n =>
            pauliWeight ab.1 = rowW u ∧ pauliWeight ab.2 = rowW v'),
          (terwCoeffInt n a k (rowW u) (rowW v') (pauliWeight (pauliXor ab.1 ab.2)) (sympInner ab.1 ab.2) : ℝ) *
          Gamma K P ab.1 ab.2 := by
    have h1 : ∀ x y : PauliWord n,
        f x * f y * (embSumAP Finset.univ a (k - a) x y * Gamma K P x y) =
        ∑ u : Fin m, ∑ v' : Fin m,
          if pauliWeight x = rowW u ∧ pauliWeight y = rowW v' then
            v u * v v' * ((terwCoeffInt n a k (rowW u) (rowW v')
              (pauliWeight (pauliXor x y)) (sympInner x y) : ℝ) * Gamma K P x y)
          else 0 := by
      intro x y
      simp only [f, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v' _ => ?_
      by_cases hxu : pauliWeight x = rowW u <;> by_cases hyv : pauliWeight y = rowW v'
      · simp only [hxu, hyv, and_self, ↓reduceIte]
        rw [embSumAP_eq_terwCoeffInt a k x y, hxu, hyv]
      · simp [hxu, hyv]
      · simp [hxu, hyv]
      · simp [hxu, hyv]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hexp]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v' _ => ?_
  congr 1
  -- Fiberwise partition by (w3 = wt (a ⊕ b), e = sympInner a b)
  rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun ab : PauliWord n × PauliWord n => pauliWeight (pauliXor ab.1 ab.2))
        (t := Finset.range (n + 1))
        (fun ab _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (pauliWeight_le _)))]
  refine Finset.sum_congr rfl fun w3 _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun ab : PauliWord n × PauliWord n => sympInner ab.1 ab.2)
        (t := Finset.range (n + 1))
        (fun ab _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          unfold sympInner; exact (Finset.card_filter_le _ _).trans (by simp))))]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold matWeight4
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ ?_
  · ext ab; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rw [hab.2.2.1, hab.2.2.2]

end QECC
