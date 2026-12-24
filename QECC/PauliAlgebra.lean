/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import QECC.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# n-Qubit Pauli Algebra, Commutation Parity, and Completeness

Proves the fundamental algebraic identities for $n$-qubit Pauli matrices $E_e$:
- Hermiticity ($E_e^H = E_e$), involution ($E_e^2 = I$), and trace ($\operatorname{tr}(E_e) = 2^n \delta_{e,0}$);
- Product law $E_a E_b = \omega(a, b) E_{a \oplus b}$ and commutation sign $(-1)^{\mathrm{sympInner}(a,b)}$;
- Completeness identity $\sum_e \operatorname{tr}(E_e M) E_e = 2^n M$.
-/

@[expose] public section

namespace QECC

open scoped BigOperators Matrix

/-- Single-qubit Pauli product label (Klein four-group XOR on `Fin 4`). -/
def pauliXor1 (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- Single-qubit Pauli product phase $\omega_1(a, b) \in \{1, i, -i\}$ with $\sigma_a \sigma_b = \omega_1(a,b) \sigma_{a \oplus b}$. -/
def pauliPhase1 (a b : Fin 4) : ℂ :=
  match a.val, b.val with
  | 1, 2 => Complex.I
  | 2, 3 => Complex.I
  | 3, 1 => Complex.I
  | 2, 1 => -Complex.I
  | 3, 2 => -Complex.I
  | 1, 3 => -Complex.I
  | _, _ => 1

/-- Coordinatewise Pauli XOR on $n$ qubits. -/
def pauliXor {n : Nat} (a b : PauliWord n) : PauliWord n :=
  fun i => pauliXor1 (a i) (b i)

/-- $n$-qubit Pauli product phase $\omega(a, b) = \prod_i \omega_1(a_i, b_i)$. -/
def pauliPhase {n : Nat} (a b : PauliWord n) : ℂ :=
  ∏ i : Fin n, pauliPhase1 (a i) (b i)

/-- Number of anticommuting coordinates between two $n$-qubit Pauli strings. -/
def sympInner {n : Nat} (a b : PauliWord n) : Nat :=
  (Finset.univ.filter fun i : Fin n => a i ≠ 0 ∧ b i ≠ 0 ∧ a i ≠ b i).card

/-- Number of shared non-identity support coordinates (`t = |supp(a) ∩ supp(b)|`). -/
def overlapCount {n : Nat} (a b : PauliWord n) : Nat :=
  (Finset.univ.filter fun i : Fin n => a i ≠ 0 ∧ b i ≠ 0).card

/-- Number of matching non-identity coordinates (`p = |{i : a_i = b_i ≠ 0}|`). -/
def matchCount {n : Nat} (a b : PauliWord n) : Nat :=
  (Finset.univ.filter fun i : Fin n => a i ≠ 0 ∧ a i = b i).card

lemma pauliXor1_comm (a b : Fin 4) : pauliXor1 a b = pauliXor1 b a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma pauliXor1_self (a : Fin 4) : pauliXor1 a a = 0 := by
  fin_cases a <;> rfl

lemma pauliXor1_zero_left (a : Fin 4) : pauliXor1 0 a = a := by
  fin_cases a <;> rfl

lemma pauliXor1_zero_right (a : Fin 4) : pauliXor1 a 0 = a := by
  fin_cases a <;> rfl

lemma pauliXor1_assoc (a b c : Fin 4) :
    pauliXor1 (pauliXor1 a b) c = pauliXor1 a (pauliXor1 b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma pauli1_isHermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli1, Matrix.conjTranspose_apply]

lemma pauli1_mul (a b : Fin 4) :
    pauli1 a * pauli1 b = pauliPhase1 a b • pauli1 (pauliXor1 a b) := by
  fin_cases a <;> fin_cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli1, pauliPhase1, pauliXor1, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli1_trace (a : Fin 4) :
    (pauli1 a).trace = if a = 0 then (2 : ℂ) else 0 := by
  fin_cases a <;> simp [pauli1, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

lemma pauli1_completeness_entry (u v r c : Fin 2) :
    ∑ p : Fin 4, pauli1 p u v * pauli1 p r c =
      if u = c ∧ v = r then (2 : ℂ) else 0 := by
  fin_cases u <;> fin_cases v <;> fin_cases r <;> fin_cases c <;>
    simp [pauli1, Fin.sum_univ_four] <;> ring

lemma pauliPhase1_comm (a b : Fin 4) :
    pauliPhase1 a b =
      (if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then (-1 : ℂ) else 1) * pauliPhase1 b a := by
  fin_cases a <;> fin_cases b <;> simp [pauliPhase1]

lemma pauliPhase1_conj (a b : Fin 4) :
    starRingEnd ℂ (pauliPhase1 a b) = pauliPhase1 b a := by
  fin_cases a <;> fin_cases b <;> simp [pauliPhase1]

lemma pauliPhase1_mul_self (a b : Fin 4) :
    pauliPhase1 a b * pauliPhase1 b a = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliPhase1]

lemma pauliMatrix_isHermitian {n : Nat} (e : PauliWord n) : (pauliMatrix e).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, pauliMatrix, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congr_fun (congr_fun (pauli1_isHermitian (e i)).eq (r i)) (c i)
  simpa [Matrix.conjTranspose_apply] using h

lemma pauliMatrix_mul {n : Nat} (a b : PauliWord n) :
    pauliMatrix a * pauliMatrix b = pauliPhase a b • pauliMatrix (pauliXor a b) := by
  ext r c
  simp only [Matrix.mul_apply, pauliMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    pauliPhase, pauliXor]
  have h1 : ∀ k : QubitIdx n,
      (∏ i : Fin n, pauli1 (a i) (r i) (k i)) * (∏ i : Fin n, pauli1 (b i) (k i) (c i)) =
      ∏ i : Fin n, (pauli1 (a i) (r i) (k i) * pauli1 (b i) (k i) (c i)) :=
    fun k => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i k => pauli1 (a i) (r i) k * pauli1 (b i) k (c i))]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := congr_fun (congr_fun (pauli1_mul (a i) (b i)) (r i)) (c i)
  simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hm

lemma pauliMatrix_zero {n : Nat} : pauliMatrix (fun _ : Fin n => (0 : Fin 4)) = 1 := by
  ext r c
  simp only [pauliMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = c
  · subst h
    simp [pauli1]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, r i ≠ c i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i0, hi0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    simp [pauli1, hi0]

lemma pauliMatrix_sq {n : Nat} (e : PauliWord n) : pauliMatrix e * pauliMatrix e = 1 := by
  rw [pauliMatrix_mul]
  have hp : pauliPhase e e = 1 := by
    unfold pauliPhase
    refine Finset.prod_eq_one fun i _ => ?_
    generalize e i = x
    fin_cases x <;> rfl
  have hx : pauliXor e e = (fun _ : Fin n => (0 : Fin 4)) :=
    funext fun i => pauliXor1_self (e i)
  rw [hp, hx, one_smul, pauliMatrix_zero]

lemma pauliMatrix_trace {n : Nat} (e : PauliWord n) :
    (pauliMatrix e).trace = if e = (fun _ : Fin n => (0 : Fin 4)) then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliMatrix, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i r => pauli1 (e i) r r)]
  have htr : ∀ i : Fin n, (∑ r : Fin 2, pauli1 (e i) r r) = if e i = 0 then (2 : ℂ) else 0 := by
    intro i
    simpa [Matrix.trace, Matrix.diag] using pauli1_trace (e i)
  simp_rw [htr]
  by_cases h : e = (fun _ : Fin n => (0 : Fin 4))
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, e i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i0, hi0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    simp [hi0]

lemma pauliPhase_comm {n : Nat} (a b : PauliWord n) :
    pauliPhase a b = ((-1 : ℂ) ^ sympInner a b) * pauliPhase b a := by
  unfold pauliPhase sympInner
  have h1 : ∀ i : Fin n, pauliPhase1 (a i) (b i) =
      (if a i ≠ 0 ∧ b i ≠ 0 ∧ a i ≠ b i then (-1 : ℂ) else 1) * pauliPhase1 (b i) (a i) :=
    fun i => pauliPhase1_comm (a i) (b i)
  simp_rw [h1, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma pauliPhase_conj {n : Nat} (a b : PauliWord n) :
    starRingEnd ℂ (pauliPhase a b) = pauliPhase b a := by
  unfold pauliPhase
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => pauliPhase1_conj (a i) (b i)

lemma pauliMatrix_comm {n : Nat} (a b : PauliWord n) :
    pauliMatrix a * pauliMatrix b =
      ((-1 : ℂ) ^ sympInner a b) • (pauliMatrix b * pauliMatrix a) := by
  rw [pauliMatrix_mul a b, pauliMatrix_mul b a, smul_smul, pauliPhase_comm a b]
  have hx : pauliXor a b = pauliXor b a := funext fun i => pauliXor1_comm (a i) (b i)
  rw [hx]

/-- $n$-qubit Pauli completeness: $\sum_{e \in \mathcal{E}_n} \operatorname{tr}(E_e M) E_e = 2^n M$. -/
theorem pauli_completeness {n : Nat} (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    ∑ e : PauliWord n, (pauliMatrix e * M).trace • pauliMatrix e = ((2 : ℂ) ^ n) • M := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, pauliMatrix, Matrix.of_apply]
  have hswap :
      ∑ e : PauliWord n, (∑ u : QubitIdx n, ∑ v : QubitIdx n,
          (∏ i : Fin n, pauli1 (e i) (u i) (v i)) * M v u) *
        (∏ i : Fin n, pauli1 (e i) (r i) (c i)) =
      ∑ u : QubitIdx n, ∑ v : QubitIdx n, M v u *
        ∑ e : PauliWord n, ∏ i : Fin n, (pauli1 (e i) (u i) (v i) * pauli1 (e i) (r i) (c i)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hswap]
  have hprod : ∀ u v : QubitIdx n,
      (∑ e : PauliWord n, ∏ i : Fin n, (pauli1 (e i) (u i) (v i) * pauli1 (e i) (r i) (c i))) =
      if u = c ∧ v = r then (2 : ℂ) ^ n else 0 := by
    intro u v
    rw [← Fintype.prod_sum (fun i p => pauli1 p (u i) (v i) * pauli1 p (r i) (c i))]
    simp_rw [pauli1_completeness_entry]
    by_cases h : u = c ∧ v = r
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin n, ¬(u i = c i ∧ v i = r i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      rcases hex with ⟨i0, hi0⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [hi0]
  simp_rw [hprod]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro v _ hvr
      simp [hvr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro u _ huc
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [huc]
  · intro hc; exact absurd (Finset.mem_univ c) hc

end QECC
