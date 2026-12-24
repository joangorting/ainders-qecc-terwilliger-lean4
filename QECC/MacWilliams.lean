/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import QECC.QuantumMoment
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum MacWilliams Identity, Krawtchouk Character Sum, and S₃-Symmetric Orbit Enumerators

Proves:
1. `krawtchouk_character_sum`: $\sum_{\mathrm{wt}(b)=j} (-1)^{\mathrm{sympInner}(a,b)} = K_j(\mathrm{wt}(a); n)$
   via univariate generating polynomials over `ℝ`;
2. `quantum_macwilliams_kl`: for any `IsQuantumCode n K d Π` and $j < d$,
   $\frac{K}{2^n} \sum_{i=0}^n K_j(i; n) A_i(\varrho) = A_j(\varrho)$;
3. `matWeight4`: $S_3$-symmetric orbit weight enumerator indexed by
   $(w_1, w_2, w_3, e) = (\mathrm{wt}(a), \mathrm{wt}(b), \mathrm{wt}(a \oplus b), \mathrm{sympInner}(a,b))$,
   together with its exact symmetry, projector sum, identity value, and pure-code vanishing lemmas.
-/

@[expose] public section

namespace QECC

open scoped BigOperators Matrix
open Polynomial

/-- Orbit matrix weight enumerator indexed by `(w1, w2, w3, e) = (wt a, wt b, wt (a ⊕ b), sympInner a b)`. -/
noncomputable def matWeight4 {n : Nat} (K : Nat)
    (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (w1 w2 w3 e : Nat) : ℝ :=
  ∑ ab ∈ Finset.univ.filter (fun ab : PauliWord n × PauliWord n =>
      pauliWeight ab.1 = w1 ∧ pauliWeight ab.2 = w2 ∧
      pauliWeight (pauliXor ab.1 ab.2) = w3 ∧ sympInner ab.1 ab.2 = e),
    Gamma K P ab.1 ab.2

lemma pauliWeight_le {n : Nat} (e : PauliWord n) : pauliWeight e ≤ n := by
  unfold pauliWeight
  calc (Finset.univ.filter fun i : Fin n => e i ≠ 0).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma pauliWeight_eq_zero_iff {n : Nat} (e : PauliWord n) :
    pauliWeight e = 0 ↔ e = (fun _ => 0) := by
  unfold pauliWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; exact funext fun i => by by_contra hne; exact h (Finset.mem_univ i) hne
  · intro h i _; subst h; simp

lemma pauliXor_comm {n : Nat} (a b : PauliWord n) : pauliXor a b = pauliXor b a :=
  funext fun i => pauliXor1_comm (a i) (b i)

lemma pauliXor_self {n : Nat} (a : PauliWord n) : pauliXor a a = (fun _ => 0) :=
  funext fun i => pauliXor1_self (a i)

lemma pauliXor_zero_left {n : Nat} (a : PauliWord n) : pauliXor (fun _ => 0) a = a :=
  funext fun i => pauliXor1_zero_left (a i)

lemma pauliXor_zero_right {n : Nat} (a : PauliWord n) : pauliXor a (fun _ => 0) = a :=
  funext fun i => pauliXor1_zero_right (a i)

lemma pauliXor_invol_right {n : Nat} (a b : PauliWord n) :
    pauliXor a (pauliXor a b) = b := by
  ext i; simp only [pauliXor, ← pauliXor1_assoc, pauliXor1_self, pauliXor1_zero_left]

lemma sympInner_comm {n : Nat} (a b : PauliWord n) : sympInner a b = sympInner b a := by
  unfold sympInner; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩⟩

lemma sympInner_self {n : Nat} (a : PauliWord n) : sympInner a a = 0 := by
  unfold sympInner; simp

lemma sympInner_zero_right {n : Nat} (a : PauliWord n) : sympInner a (fun _ => 0) = 0 := by
  unfold sympInner; simp

/-- Swap symmetry: `matWeight4 w1 w2 w3 e = matWeight4 w2 w1 w3 e`. -/
lemma matWeight4_swap12 {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (w1 w2 w3 e : Nat) :
    matWeight4 K P w1 w2 w3 e = matWeight4 K P w2 w1 w3 e := by
  unfold matWeight4
  refine Finset.sum_nbij (fun ab => (ab.2, ab.1)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact ⟨hab.2.1, hab.1, by rw [pauliXor_comm]; exact hab.2.2.1, by rw [sympInner_comm]; exact hab.2.2.2⟩
  · intro a1 _ a2 _ h
    dsimp only at h
    exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
  · intro ab hab
    refine ⟨(ab.2, ab.1), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact ⟨hab.2.1, hab.1, by rw [pauliXor_comm]; exact hab.2.2.1, by rw [sympInner_comm]; exact hab.2.2.2⟩
  · intro ab _
    exact Gamma_symm hcode ab.1 ab.2

/-- XOR symmetry: `matWeight4 w1 w2 w3 e = matWeight4 w1 w3 w2 e`. -/
lemma matWeight4_swap23 {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (w1 w2 w3 e : Nat) :
    matWeight4 K P w1 w2 w3 e = matWeight4 K P w1 w3 w2 e := by
  unfold matWeight4
  refine Finset.sum_nbij (fun ab => (ab.1, pauliXor ab.1 ab.2)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact ⟨hab.1, hab.2.2.1, by rw [pauliXor_invol_right]; exact hab.2.1,
           by rw [pauliXor_sympInner_right]; exact hab.2.2.2⟩
  · intro a1 _ a2 _ h
    dsimp only at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rw [h1] at h2
    have h3 := congr_arg (pauliXor a2.1) h2
    rw [pauliXor_invol_right, pauliXor_invol_right] at h3
    exact Prod.ext h1 h3
  · intro ab hab
    refine ⟨(ab.1, pauliXor ab.1 ab.2), ?_, by simp [pauliXor_invol_right]⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact ⟨hab.1, hab.2.2.1, by rw [pauliXor_invol_right]; exact hab.2.1,
           by rw [pauliXor_sympInner_right]; exact hab.2.2.2⟩
  · intro ab _
    exact (Gamma_xor_right hcode ab.1 ab.2).symm

lemma matWeight4_odd_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) {w1 w2 w3 e : Nat} (hodd : Odd e) :
    matWeight4 K P w1 w2 w3 e = 0 := by
  unfold matWeight4
  refine Finset.sum_eq_zero fun ab hab => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
  exact Gamma_odd_symp_zero hcode (hab.2.2.2 ▸ hodd)

lemma matWeight4_pure_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hpure : IsPureQuantumCode n K d P) {w1 w2 w3 e : Nat}
    (h : (0 < w1 ∧ w1 < d) ∨ (0 < w2 ∧ w2 < d) ∨ (0 < w3 ∧ w3 < d)) :
    matWeight4 K P w1 w2 w3 e = 0 := by
  unfold matWeight4
  refine Finset.sum_eq_zero fun ab hab => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
  rcases hab with ⟨h1, h2, h3, _⟩
  exact Gamma_pure_zero hpure (by rwa [h1, h2, h3])

lemma matWeight4_zero_zero_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) :
    matWeight4 K P 0 0 0 0 = 1 := by
  unfold matWeight4
  have hsing : (Finset.univ.filter (fun ab : PauliWord n × PauliWord n =>
      pauliWeight ab.1 = 0 ∧ pauliWeight ab.2 = 0 ∧
      pauliWeight (pauliXor ab.1 ab.2) = 0 ∧ sympInner ab.1 ab.2 = 0)) =
      {((fun _ => 0), (fun _ => 0))} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      pauliWeight_eq_zero_iff]
    constructor
    · intro h; exact ⟨h.1, h.2.1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, pauliXor_self _, sympInner_self _⟩
  rw [hsing, Finset.sum_singleton]
  exact Gamma_zero_zero hcode

lemma matWeight4_diag_eq_weightEnumA {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (_hcode : IsQuantumCode n K d P) (k : Nat) :
    matWeight4 K P k k 0 0 = weightEnumA K P k := by
  unfold matWeight4 weightEnumA
  refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact hab.1
  · intro a1 ha1 a2 ha2 hfst
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pauliWeight_eq_zero_iff] at ha1 ha2
    have heq1 : a1.2 = a1.1 := by
      have := congr_arg (pauliXor a1.1) ha1.2.2.1
      rwa [pauliXor_invol_right, pauliXor_zero_right] at this
    have heq2 : a2.2 = a2.1 := by
      have := congr_arg (pauliXor a2.1) ha2.2.2.1
      rwa [pauliXor_invol_right, pauliXor_zero_right] at this
    exact Prod.ext hfst (heq1.trans (hfst.trans heq2.symm))
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨(a, a), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pauliWeight_eq_zero_iff]
    exact ⟨ha, ha, pauliXor_self a, sympInner_self a⟩
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliWeight_eq_zero_iff] at hab
    have heq : ab.2 = ab.1 := by
      have := congr_arg (pauliXor ab.1) hab.2.2.1
      rwa [pauliXor_invol_right, pauliXor_zero_right] at this
    rw [heq]

lemma matWeight4_k0k0_eq_weightEnumA {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (k : Nat) :
    matWeight4 K P k 0 k 0 = weightEnumA K P k := by
  rw [matWeight4_swap23 hcode k 0 k 0, matWeight4_diag_eq_weightEnumA hcode k]

/-- Projector constraint summed over all pairs with `wt(a ⊕ b) = k`:
`∑_{w1, w2, e} matWeight4 K Π w1 w2 k e = (2^n / K) * weightEnumA K Π k`. -/
theorem projector_sum_matWeight4 {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (k : Nat) :
    ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
      matWeight4 K P w1 w2 k e = ((2 : ℝ) ^ n / (K : ℝ)) * weightEnumA K P k := by
  -- First show LHS = ∑_{(a,b) : wt(a ⊕ b) = k} Gamma K P a b
  have hlhs : ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.range (n + 1),
      ∑ e ∈ Finset.range (n + 1), matWeight4 K P w1 w2 k e =
      ∑ ab ∈ Finset.univ.filter (fun ab : PauliWord n × PauliWord n =>
        pauliWeight (pauliXor ab.1 ab.2) = k), Gamma K P ab.1 ab.2 := by
    have hstep : ∀ (S : Finset (PauliWord n × PauliWord n)),
        ∑ w1 ∈ Finset.range (n + 1), ∑ w2 ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (n + 1),
          ∑ ab ∈ S.filter (fun ab => pauliWeight ab.1 = w1 ∧ pauliWeight ab.2 = w2 ∧ sympInner ab.1 ab.2 = e),
            Gamma K P ab.1 ab.2 =
        ∑ ab ∈ S, Gamma K P ab.1 ab.2 := by
      intro S
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : PauliWord n × PauliWord n => pauliWeight ab.1)
            (t := Finset.range (n + 1))
            (fun ab _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (pauliWeight_le ab.1)))]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : PauliWord n × PauliWord n => pauliWeight ab.2)
            (t := Finset.range (n + 1))
            (fun ab _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (pauliWeight_le ab.2)))]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : PauliWord n × PauliWord n => sympInner ab.1 ab.2)
            (t := Finset.range (n + 1))
            (fun ab _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
              unfold sympInner
              exact (Finset.card_filter_le _ _).trans (by simp))))]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ab; simp only [Finset.mem_filter]; tauto
    have h := hstep (Finset.univ.filter fun ab : PauliWord n × PauliWord n =>
      pauliWeight (pauliXor ab.1 ab.2) = k)
    rw [← h]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ =>
      Finset.sum_congr rfl fun e _ => ?_
    unfold matWeight4
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ab; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hlhs]
  -- Biject {(a,b) : wt(a ⊕ b) = k} with {(c, a) : wt c = k} via (a, b) ↦ (a ⊕ b, a)
  have hbij : ∑ ab ∈ Finset.univ.filter (fun ab : PauliWord n × PauliWord n =>
        pauliWeight (pauliXor ab.1 ab.2) = k), Gamma K P ab.1 ab.2 =
      ∑ c ∈ Finset.univ.filter (fun c : PauliWord n => pauliWeight c = k),
        ∑ a : PauliWord n, Gamma K P c a := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun ab => (pauliXor ab.1 ab.2, ab.1)) ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hab ⊢
      exact ⟨hab, trivial⟩
    · intro x1 _ x2 _ h
      dsimp only at h
      have h1 : x1.1 = x2.1 := congr_arg Prod.snd h
      have h2 : pauliXor x1.1 x1.2 = pauliXor x2.1 x2.2 := congr_arg Prod.fst h
      rw [h1] at h2
      have h3 := congr_arg (pauliXor x2.1) h2
      rw [pauliXor_invol_right, pauliXor_invol_right] at h3
      exact Prod.ext h1 h3
    · intro ca hca
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hca
      refine ⟨(ca.2, pauliXor ca.2 ca.1), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pauliXor_invol_right]
        exact hca.1
      · simp [pauliXor_invol_right]
    · intro ab _
      rw [Gamma_symm hcode (pauliXor ab.1 ab.2) ab.1, Gamma_xor_right hcode ab.1 ab.2]
  rw [hbij]
  simp_rw [Gamma_row_sum hcode]
  rw [← Finset.mul_sum]
  rfl

/-- Single-qubit generating polynomial factor for Krawtchouk character sum. -/
lemma pauli1_krawtchouk_gen (a : Fin 4) :
    ∑ p : Fin 4,
      (if a ≠ 0 ∧ p ≠ 0 ∧ a ≠ p then (-1 : ℝ[X]) else 1) *
      (if p ≠ 0 then (X : ℝ[X]) else 1) =
    if a ≠ 0 then (1 - X : ℝ[X]) else (1 + 3 * X : ℝ[X]) := by
  fin_cases a <;> simp [Fin.sum_univ_four] <;> ring

lemma coeff_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ[X]) (k : Nat) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

/-- Quaternary Krawtchouk character sum identity:
$\sum_{\mathrm{wt}(b)=j} (-1)^{\mathrm{sympInner}(a, b)} = K_j(\mathrm{wt}(a); n)$. -/
theorem krawtchouk_character_sum {n : Nat} (a : PauliWord n) (j : Nat) :
    ∑ b ∈ Finset.univ.filter (fun b : PauliWord n => pauliWeight b = j),
      ((-1 : ℝ) ^ sympInner a b) = krawtchoukR n j (pauliWeight a) := by
  -- Prove polynomial identity: ∑_b (-1)^{sympInner a b} X^{wt b} = (1 - X)^{wt a} (1 + 3 X)^{n - wt a}
  have hpoly : ∑ b : PauliWord n,
      (Polynomial.C ((-1 : ℝ) ^ sympInner a b)) * (X : ℝ[X]) ^ (pauliWeight b) =
      (1 - X : ℝ[X]) ^ (pauliWeight a) * (1 + 3 * X : ℝ[X]) ^ (n - pauliWeight a) := by
    have hterm : ∀ b : PauliWord n,
        Polynomial.C ((-1 : ℝ) ^ sympInner a b) * (X : ℝ[X]) ^ (pauliWeight b) =
        ∏ i : Fin n, ((if a i ≠ 0 ∧ b i ≠ 0 ∧ a i ≠ b i then (-1 : ℝ[X]) else 1) *
                      (if b i ≠ 0 then (X : ℝ[X]) else 1)) := by
      intro b
      rw [Finset.prod_mul_distrib]
      congr 1
      · unfold sympInner
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        simp [map_pow]
      · unfold pauliWeight
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i p =>
      (if a i ≠ 0 ∧ p ≠ 0 ∧ a i ≠ p then (-1 : ℝ[X]) else 1) *
      (if p ≠ 0 then (X : ℝ[X]) else 1))]
    simp_rw [pauli1_krawtchouk_gen]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 1
    have hcomp : (Finset.univ.filter fun i : Fin n => ¬(a i ≠ 0)).card = n - pauliWeight a := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => a i ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      unfold pauliWeight
      omega
    rw [hcomp]
  -- Extract j-th coefficient from both sides!
  have hcoeff := congr_arg (fun P : ℝ[X] => P.coeff j) hpoly
  -- LHS coeff j
  have hlhs : (∑ b : PauliWord n,
      (Polynomial.C ((-1 : ℝ) ^ sympInner a b)) * (X : ℝ[X]) ^ (pauliWeight b)).coeff j =
      ∑ b ∈ Finset.univ.filter (fun b : PauliWord n => pauliWeight b = j),
        ((-1 : ℝ) ^ sympInner a b) := by
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b; simp [eq_comm]
  -- RHS coeff j
  have hrhs : ((1 - X : ℝ[X]) ^ (pauliWeight a) * (1 + 3 * X : ℝ[X]) ^ (n - pauliWeight a)).coeff j =
      krawtchoukR n j (pauliWeight a) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => ((1 - X : ℝ[X]) ^ pauliWeight a).coeff u *
                  ((1 + 3 * X : ℝ[X]) ^ (n - pauliWeight a)).coeff v)]
    unfold krawtchoukR
    refine Finset.sum_congr rfl fun u _ => ?_
    have hc1 : ((1 - X : ℝ[X]) ^ pauliWeight a).coeff u =
        ((-1 : ℝ) ^ u) * (Nat.choose (pauliWeight a) u : ℝ) := by
      have h1 : (1 - X : ℝ[X]) = (-X) + 1 := by ring
      rw [h1, add_pow, coeff_finset_sum]
      have hsimp : ∀ m : Nat,
          ((-X : ℝ[X]) ^ m * (1 : ℝ[X]) ^ (pauliWeight a - m) *
            (Nat.choose (pauliWeight a) m : ℝ[X])).coeff u =
          if m = u then ((-1 : ℝ) ^ u) * (Nat.choose (pauliWeight a) u : ℝ) else 0 := by
        intro m
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
        have hrew : ((-1 : ℝ[X]) ^ m * (X : ℝ[X]) ^ m * (Nat.choose (pauliWeight a) m : ℝ[X])) =
            Polynomial.C (((-1 : ℝ) ^ m) * (Nat.choose (pauliWeight a) m : ℝ)) * (X : ℝ[X]) ^ m := by
          simp [map_mul, map_pow]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m = u
        · subst hm; simp
        · simp [Ne.symm hm, hm]
      simp_rw [hsimp]
      by_cases hu : u ≤ pauliWeight a
      · rw [Finset.sum_ite_eq']
        simp [Finset.mem_range, Nat.lt_succ_of_le hu]
      · rw [Finset.sum_eq_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · intro m hm; simp only [Finset.mem_range] at hm
          have : m ≠ u := by omega
          simp [this]
    have hc2 : ((1 + 3 * X : ℝ[X]) ^ (n - pauliWeight a)).coeff (j - u) =
        ((3 : ℝ) ^ (j - u)) * (Nat.choose (n - pauliWeight a) (j - u) : ℝ) := by
      have h1 : (1 + 3 * X : ℝ[X]) = (3 * X) + 1 := by ring
      rw [h1, add_pow, coeff_finset_sum]
      have hsimp : ∀ m : Nat,
          ((3 * X : ℝ[X]) ^ m * (1 : ℝ[X]) ^ (n - pauliWeight a - m) *
            (Nat.choose (n - pauliWeight a) m : ℝ[X])).coeff (j - u) =
          if m = j - u then ((3 : ℝ) ^ (j - u)) * (Nat.choose (n - pauliWeight a) (j - u) : ℝ) else 0 := by
        intro m
        rw [one_pow, mul_one, mul_pow]
        have hrew : ((3 : ℝ[X]) ^ m * (X : ℝ[X]) ^ m * (Nat.choose (n - pauliWeight a) m : ℝ[X])) =
            Polynomial.C (((3 : ℝ) ^ m) * (Nat.choose (n - pauliWeight a) m : ℝ)) * (X : ℝ[X]) ^ m := by
          simp [map_mul, map_pow, map_ofNat]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m = j - u
        · subst hm; simp
        · simp [Ne.symm hm, hm]
      simp_rw [hsimp]
      by_cases hju : j - u ≤ n - pauliWeight a
      · rw [Finset.sum_ite_eq']
        simp [Finset.mem_range, Nat.lt_succ_of_le hju]
      · rw [Finset.sum_eq_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · intro m hm; simp only [Finset.mem_range] at hm
          have : m ≠ j - u := by omega
          simp [this]
    rw [hc1, hc2]; ring
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Quantum MacWilliams + Knill–Laflamme identity:
for any $((n, K, d))_2$ quantum code and any $j < d$,
$\frac{K}{2^n} \sum_{i=0}^n K_j(i; n) A_i(\varrho) = A_j(\varrho)$. -/
theorem quantum_macwilliams_kl {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) {j : Nat} (hj : j < d) :
    ((K : ℝ) / (2 : ℝ) ^ n) *
      ∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i =
    weightEnumA K P j := by
  rcases hcode with ⟨hK, hHerm, hProj, hTr, hKL⟩
  have hK0C : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK0R : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2nC : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  -- Step 1: For every b with wt(b) = j (< d), tr(E_b ρ E_b ρ) = K^{-1} Γ_{b,b}(ρ)
  have hB_kl : ∀ b : PauliWord n, pauliWeight b = j →
      ((pauliMatrix b * codeState K P * pauliMatrix b * codeState K P).trace).re =
      (K : ℝ)⁻¹ * Gamma K P b b := by
    intro b hb
    rcases hKL b (hb.symm ▸ hj) with ⟨c, hc⟩
    -- Determine c = tr(E_b ρ) by taking trace of P E_b P = c • P
    have hc_val : c = (pauliMatrix b * codeState K P).trace := by
      have htr_c := congr_arg Matrix.trace hc
      rw [Matrix.trace_smul, smul_eq_mul, hTr] at htr_c
      have hcyc : (P * pauliMatrix b * P).trace = (pauliMatrix b * P).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm P (pauliMatrix b * P),
            Matrix.mul_assoc, hProj]
      rw [hcyc] at htr_c
      unfold codeState
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      apply mul_right_cancel₀ hK0C
      calc c * (K : ℂ) = (pauliMatrix b * P).trace := htr_c.symm
        _ = (K : ℂ)⁻¹ * (pauliMatrix b * P).trace * (K : ℂ) := by
            field_simp [hK0C]
    have htr_B : (pauliMatrix b * codeState K P * pauliMatrix b * codeState K P).trace =
        (K : ℂ)⁻¹ * ((pauliMatrix b * codeState K P).trace * (pauliMatrix b * codeState K P).trace) := by
      have h1 : pauliMatrix b * codeState K P * pauliMatrix b * codeState K P =
          ((K : ℂ)⁻¹ * (K : ℂ)⁻¹) • (pauliMatrix b * (P * pauliMatrix b * P)) := by
        unfold codeState
        simp [Matrix.mul_assoc, smul_smul]
      rw [h1, hc, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have h2 : (pauliMatrix b * P).trace = (K : ℂ) * (pauliMatrix b * codeState K P).trace := by
        unfold codeState
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        field_simp [hK0C]
      rw [h2, hc_val]
      field_simp [hK0C]
    have htr1 : (pauliMatrix b * pauliMatrix b * codeState K P).trace = 1 := by
      rw [pauliMatrix_sq, one_mul]
      unfold codeState
      rw [Matrix.trace_smul, smul_eq_mul, hTr, inv_mul_cancel₀ hK0C]
    unfold Gamma
    rw [htr_B, htr1, mul_one]
    have hcast : ((((K : ℝ)⁻¹ : ℝ) : ℂ)) = (K : ℂ)⁻¹ := by push_cast; rfl
    rw [← hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Step 2: For EVERY b, tr(E_b ρ E_b ρ) = 2^{-n} ∑_a (-1)^{sympInner a b} Γ_{a,a}(ρ)
  have hB_mw : ∀ b : PauliWord n,
      ((pauliMatrix b * codeState K P * pauliMatrix b * codeState K P).trace).re =
      ((2 : ℝ) ^ n)⁻¹ * ∑ a : PauliWord n, ((-1 : ℝ) ^ sympInner a b) * Gamma K P a a := by
    intro b
    have hcomp := pauli_completeness (codeState K P)
    have hconj : ((2 : ℂ) ^ n) • (pauliMatrix b * codeState K P * pauliMatrix b) =
        ∑ a : PauliWord n,
          ((pauliMatrix a * codeState K P).trace * ((-1 : ℂ) ^ sympInner a b)) • pauliMatrix a := by
      calc ((2 : ℂ) ^ n) • (pauliMatrix b * codeState K P * pauliMatrix b)
          = pauliMatrix b * (((2 : ℂ) ^ n) • codeState K P) * pauliMatrix b := by
              simp
        _ = pauliMatrix b * (∑ a : PauliWord n, (pauliMatrix a * codeState K P).trace • pauliMatrix a) *
              pauliMatrix b := by rw [← hcomp]
        _ = ∑ a : PauliWord n, (pauliMatrix a * codeState K P).trace •
              (pauliMatrix b * pauliMatrix a * pauliMatrix b) := by
              simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ a : PauliWord n,
              ((pauliMatrix a * codeState K P).trace * ((-1 : ℂ) ^ sympInner a b)) • pauliMatrix a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [pauliMatrix_comm b a, sympInner_comm b a, Matrix.smul_mul, Matrix.mul_assoc,
                  pauliMatrix_sq, Matrix.mul_one, smul_smul]
    have htrC : ((2 : ℂ) ^ n) * (pauliMatrix b * codeState K P * pauliMatrix b * codeState K P).trace =
        ∑ a : PauliWord n,
          ((-1 : ℂ) ^ sympInner a b) *
          ((pauliMatrix a * codeState K P).trace * (pauliMatrix a * codeState K P).trace) := by
      calc ((2 : ℂ) ^ n) * (pauliMatrix b * codeState K P * pauliMatrix b * codeState K P).trace
          = ((((2 : ℂ) ^ n) • (pauliMatrix b * codeState K P * pauliMatrix b)) * codeState K P).trace := by
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = ((∑ a : PauliWord n,
              ((pauliMatrix a * codeState K P).trace * ((-1 : ℂ) ^ sympInner a b)) • pauliMatrix a) *
              codeState K P).trace := by rw [hconj]
        _ = ∑ a : PauliWord n,
              ((-1 : ℂ) ^ sympInner a b) *
              ((pauliMatrix a * codeState K P).trace * (pauliMatrix a * codeState K P).trace) := by
              simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
    have hre := congr_arg Complex.re htrC
    have h2cast : (((2 : ℝ) ^ n : ℝ) : ℂ) = (2 : ℂ) ^ n := by push_cast; rfl
    rw [← h2cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_sum] at hre
    have hrhs_eq : ∑ a : PauliWord n,
        (((-1 : ℂ) ^ sympInner a b) *
          ((pauliMatrix a * codeState K P).trace * (pauliMatrix a * codeState K P).trace)).re =
        ∑ a : PauliWord n, ((-1 : ℝ) ^ sympInner a b) * Gamma K P a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsc : (((-1 : ℝ) ^ sympInner a b : ℝ) : ℂ) = (-1 : ℂ) ^ sympInner a b := by push_cast; rfl
      rw [← hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have htr1 : (pauliMatrix a * pauliMatrix a * codeState K P).trace = 1 := by
        rw [pauliMatrix_sq, one_mul]
        unfold codeState
        rw [Matrix.trace_smul, smul_eq_mul, hTr, inv_mul_cancel₀ hK0C]
      unfold Gamma
      rw [htr1, mul_one]
    rw [hrhs_eq] at hre
    have h2nR : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    apply mul_left_cancel₀ h2nR
    calc ((2 : ℝ) ^ n) * ((pauliMatrix b * codeState K P * pauliMatrix b * codeState K P).trace).re
        = ∑ a : PauliWord n, ((-1 : ℝ) ^ sympInner a b) * Gamma K P a a := hre
      _ = ((2 : ℝ) ^ n) * (((2 : ℝ) ^ n)⁻¹ * ∑ a : PauliWord n, ((-1 : ℝ) ^ sympInner a b) * Gamma K P a a) := by
          field_simp [h2nR]
  -- Step 3: Sum over all b with wt(b) = j and apply krawtchouk_character_sum!
  have hsum_eq : (K : ℝ)⁻¹ * weightEnumA K P j =
      ((2 : ℝ) ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i := by
    unfold weightEnumA
    rw [Finset.mul_sum]
    have h1 : ∑ b ∈ Finset.univ.filter (fun b : PauliWord n => pauliWeight b = j),
          (K : ℝ)⁻¹ * Gamma K P b b =
        ∑ b ∈ Finset.univ.filter (fun b : PauliWord n => pauliWeight b = j),
          ((2 : ℝ) ^ n)⁻¹ * ∑ a : PauliWord n, ((-1 : ℝ) ^ sympInner a b) * Gamma K P a a := by
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [← hB_kl b hb, hB_mw b]
    rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have h2 : ∑ a : PauliWord n, ∑ b ∈ Finset.univ.filter (fun b : PauliWord n => pauliWeight b = j),
          ((-1 : ℝ) ^ sympInner a b) * Gamma K P a a =
        ∑ a : PauliWord n, krawtchoukR n j (pauliWeight a) * Gamma K P a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, krawtchouk_character_sum a j]
    rw [h2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PauliWord n => pauliWeight a)
          (t := Finset.range (n + 1))
          (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (pauliWeight_le a)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha]
  have h2nR : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  calc ((K : ℝ) / (2 : ℝ) ^ n) *
        ∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i
      = (K : ℝ) * (((2 : ℝ) ^ n)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), krawtchoukR n j i * weightEnumA K P i) := by ring
    _ = (K : ℝ) * ((K : ℝ)⁻¹ * weightEnumA K P j) := by rw [← hsum_eq]
    _ = weightEnumA K P j := by field_simp [hK0R]

end QECC
