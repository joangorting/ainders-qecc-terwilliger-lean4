/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import QECC.PauliAlgebra
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quantum Code Moment Matrix, Orbit Symmetries, Projector Constraint, and Pure Vanishing

Given any quantum code projector $P$ satisfying `IsQuantumCode n K d P` with normalized state
$\varrho = K^{-1} P$, defines the real Pauli moment matrix
$$\Gamma_{a,b}(\varrho) = \operatorname{Re}\bigl(\operatorname{tr}(E_a \varrho)\operatorname{tr}(E_b \varrho)\operatorname{tr}(E_a E_b \varrho)\bigr)$$
and proves from first principles:
1. `Gamma_psd`: $\Gamma(\varrho) \succeq 0$ via $\frac{1}{K}\sum_{r,c} |(P M_f)_{r,c}|^2 \ge 0$;
2. `Gamma_zero_zero`: $\Gamma_{0,0}(\varrho) = 1$;
3. `Gamma_odd_symp_zero`: $\Gamma_{a,b}(\varrho) = 0$ whenever $\mathrm{sympInner}(a,b)$ is odd;
4. `Gamma_symm` and `Gamma_xor_right`: full $S_3$ orbit symmetry on commuting triples $(a, b, a \oplus b)$;
5. `Gamma_row_sum`: projector identity $\sum_b \Gamma_{a,b}(\varrho) = (2^n / K) \Gamma_{a,a}(\varrho)$;
6. `Gamma_pure_zero`: vanishing of $\Gamma_{a,b}(\varrho)$ when $0 < \mathrm{wt} < d$ for pure codes.
-/

@[expose] public section

namespace QECC

open scoped BigOperators Matrix

/-- Normalized code state $\varrho = K^{-1} P$. -/
noncomputable def codeState {n : Nat} (K : Nat)
    (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  ((K : ℂ)⁻¹) • P

/-- Real Pauli expectation $\operatorname{Re}(\operatorname{tr}(E_e \varrho))$. -/
noncomputable def pauliExp {n : Nat} (K : Nat)
    (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (e : PauliWord n) : ℝ :=
  ((pauliMatrix e * codeState K P).trace).re

/-- Real Pauli moment matrix $\Gamma_{a,b}(\varrho)$. -/
noncomputable def Gamma {n : Nat} (K : Nat)
    (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (a b : PauliWord n) : ℝ :=
  ((pauliMatrix a * codeState K P).trace *
   (pauliMatrix b * codeState K P).trace *
   (pauliMatrix a * pauliMatrix b * codeState K P).trace).re

/-- Quaternary Krawtchouk polynomial $K_j(i; n)$ over `ℝ`. -/
def krawtchoukR (n j i : Nat) : ℝ :=
  ∑ a ∈ Finset.range (j + 1),
    ((-1 : ℝ) ^ a) * ((3 : ℝ) ^ (j - a)) * ((Nat.choose i a : ℝ) * (Nat.choose (n - i) (j - a) : ℝ))

/-- Quantum weight enumerator $A_i(\varrho) = \sum_{\mathrm{wt}(e)=i} \Gamma_{e,e}(\varrho)$. -/
noncomputable def weightEnumA {n : Nat} (K : Nat)
    (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) (i : Nat) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : PauliWord n => pauliWeight e = i), Gamma K P e e

lemma re_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum Complex.reAddGroupHom f s

lemma trace_conjTranspose {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    (Mᴴ).trace = starRingEnd ℂ (M.trace) := by
  simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, map_sum]

lemma hermitian_mul_trace_im_zero {α : Type*} [Fintype α] {A B : Matrix α α ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace).im = 0 := by
  have h1 : starRingEnd ℂ ((A * B).trace) = (A * B).trace := by
    rw [← trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have h2 := congr_arg Complex.im h1
  simp only [Complex.conj_im] at h2
  linarith

lemma codeState_isHermitian {n K : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : P.IsHermitian) : (codeState K P).IsHermitian := by
  unfold codeState
  ext r c
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, map_inv₀, map_natCast]
  congr 1
  have h := congr_fun (congr_fun hP.eq r) c
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using h

lemma pauliExp_cast {n K : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hP : P.IsHermitian) (e : PauliWord n) :
    ((pauliExp K P e : ℝ) : ℂ) = (pauliMatrix e * codeState K P).trace := by
  unfold pauliExp
  apply Complex.ext
  · simp
  · simp [hermitian_mul_trace_im_zero (pauliMatrix_isHermitian e) (codeState_isHermitian hP)]

/-- Positive semidefiniteness of $\Gamma(\varrho)$ proved directly via sum of squared moduli. -/
theorem Gamma_psd {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (f : PauliWord n → ℝ) :
    0 ≤ ∑ a : PauliWord n, ∑ b : PauliWord n, f a * f b * Gamma K P a b := by
  rcases hcode with ⟨hK, hHerm, hProj, _, _⟩
  let M : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
    ∑ a : PauliWord n, ((f a * pauliExp K P a : ℝ) : ℂ) • pauliMatrix a
  have hMHerm : M.IsHermitian := by
    ext r c
    simp only [M, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have h := congr_fun (congr_fun (pauliMatrix_isHermitian a).eq r) c
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  have hS_nonneg : 0 ≤ (K : ℝ)⁻¹ * ∑ r : QubitIdx n, ∑ c : QubitIdx n, Complex.normSq ((P * M) r c) := by
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _
  have hS_eq : (((K : ℝ)⁻¹ * ∑ r : QubitIdx n, ∑ c : QubitIdx n, Complex.normSq ((P * M) r c) : ℝ) : ℂ) =
      (M * M * codeState K P).trace := by
    have hnorm : ((∑ r : QubitIdx n, ∑ c : QubitIdx n, Complex.normSq ((P * M) r c) : ℝ) : ℂ) =
        ((P * M)ᴴ * (P * M)).trace := by
      have hsum_cast : ∀ (g : QubitIdx n → ℝ), ((∑ x : QubitIdx n, g x : ℝ) : ℂ) = ∑ x : QubitIdx n, (g x : ℂ) :=
        fun g => map_sum Complex.ofRealHom g Finset.univ
      rw [hsum_cast]
      simp_rw [hsum_cast]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
      change ((Complex.normSq ((P * M) r c) : ℝ) : ℂ) = star ((P * M) r c) * ((P * M) r c)
      generalize (P * M) r c = z
      apply Complex.ext <;> simp [Complex.normSq_apply, Complex.star_def]; ring
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hnorm]
    rw [Matrix.conjTranspose_mul, hHerm.eq, hMHerm.eq]
    have hassoc : M * P * (P * M) = M * (P * P) * M := by simp [Matrix.mul_assoc]
    rw [hassoc, hProj, Matrix.trace_mul_comm (M * P) M]
    unfold codeState
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hexpand : (M * M * codeState K P).trace =
      ∑ a : PauliWord n, ∑ b : PauliWord n,
        ((f a * f b : ℝ) : ℂ) *
        ((pauliMatrix a * codeState K P).trace *
         (pauliMatrix b * codeState K P).trace *
         (pauliMatrix a * pauliMatrix b * codeState K P).trace) := by
    simp only [M, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← pauliExp_cast hHerm a, ← pauliExp_cast hHerm b]
    push_cast
    ring
  have hre := congr_arg Complex.re (hS_eq.trans hexpand)
  rw [Complex.ofReal_re, re_sum] at hre
  have hfin : (K : ℝ)⁻¹ * ∑ r : QubitIdx n, ∑ c : QubitIdx n, Complex.normSq ((P * M) r c) =
      ∑ a : PauliWord n, ∑ b : PauliWord n, f a * f b * Gamma K P a b := by
    rw [hre]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Gamma, Complex.mul_re]
  linarith

lemma Gamma_zero_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) :
    Gamma K P (fun _ => 0) (fun _ => 0) = 1 := by
  rcases hcode with ⟨hK, _, _, hTr, _⟩
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr0 : (codeState K P).trace = 1 := by
    unfold codeState
    rw [Matrix.trace_smul, smul_eq_mul, hTr, inv_mul_cancel₀ hK0]
  unfold Gamma
  simp [pauliMatrix_zero, htr0]

lemma Gamma_odd_symp_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) {a b : PauliWord n} (hodd : Odd (sympInner a b)) :
    Gamma K P a b = 0 := by
  rcases hcode with ⟨_, hHerm, _, _, _⟩
  have hskew : (pauliMatrix a * pauliMatrix b)ᴴ = -(pauliMatrix a * pauliMatrix b) := by
    rw [Matrix.conjTranspose_mul, (pauliMatrix_isHermitian a).eq, (pauliMatrix_isHermitian b).eq]
    have hc := pauliMatrix_comm b a
    have hsymp : sympInner b a = sympInner a b := by
      unfold sympInner
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩⟩
    rw [hsymp, hodd.neg_one_pow, neg_smul, one_smul] at hc
    exact hc
  have htr_re : ((pauliMatrix a * pauliMatrix b * codeState K P).trace).re = 0 := by
    have h1 : starRingEnd ℂ ((pauliMatrix a * pauliMatrix b * codeState K P).trace) =
        -((pauliMatrix a * pauliMatrix b * codeState K P).trace) := by
      rw [← trace_conjTranspose, Matrix.conjTranspose_mul, (codeState_isHermitian hHerm).eq,
        hskew, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
    have h2 := congr_arg Complex.re h1
    simp only [Complex.conj_re, Complex.neg_re] at h2
    linarith
  unfold Gamma
  rw [← pauliExp_cast hHerm a, ← pauliExp_cast hHerm b]
  simp [Complex.mul_re, htr_re]

lemma Gamma_even_formula {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) {a b : PauliWord n} (heven : Even (sympInner a b)) :
    Gamma K P a b = pauliExp K P a * pauliExp K P b * (pauliPhase a b).re * pauliExp K P (pauliXor a b) := by
  rcases hcode with ⟨_, hHerm, _, _, _⟩
  have hph_real : ((pauliPhase a b).re : ℂ) = pauliPhase a b := by
    have h1 : starRingEnd ℂ (pauliPhase a b) = pauliPhase a b := by
      rw [pauliPhase_conj, pauliPhase_comm a b, heven.neg_one_pow, one_mul]
    apply Complex.ext
    · simp
    · have h2 := congr_arg Complex.im h1
      simp only [Complex.conj_im] at h2
      simp; linarith
  unfold Gamma
  rw [pauliMatrix_mul a b, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [← pauliExp_cast hHerm a, ← pauliExp_cast hHerm b, ← pauliExp_cast hHerm (pauliXor a b)]
  conv_lhs => rw [← hph_real]
  have hcast : (((pauliExp K P a * pauliExp K P b * (pauliPhase a b).re *
      pauliExp K P (pauliXor a b) : ℝ) : ℂ)) =
      (pauliExp K P a : ℂ) * (pauliExp K P b : ℂ) *
      (((pauliPhase a b).re : ℂ) * (pauliExp K P (pauliXor a b) : ℂ)) := by
    push_cast; ring
  rw [← hcast, Complex.ofReal_re]

lemma Gamma_symm {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (a b : PauliWord n) :
    Gamma K P a b = Gamma K P b a := by
  have hsymp : sympInner b a = sympInner a b := by
    unfold sympInner; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩⟩
  rcases Nat.even_or_odd (sympInner a b) with hev | hodd
  · rw [Gamma_even_formula hcode hev, Gamma_even_formula hcode (hsymp ▸ hev)]
    have hph : pauliPhase a b = pauliPhase b a := by
      rw [pauliPhase_comm a b, hev.neg_one_pow, one_mul]
    have hxor : pauliXor a b = pauliXor b a := funext fun i => pauliXor1_comm (a i) (b i)
    rw [hph, hxor]; ring
  · rw [Gamma_odd_symp_zero hcode hodd, Gamma_odd_symp_zero hcode (hsymp ▸ hodd)]

lemma pauliXor_sympInner_right {n : Nat} (a b : PauliWord n) :
    sympInner a (pauliXor a b) = sympInner a b := by
  unfold sympInner pauliXor
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize a i = x; generalize b i = y
  fin_cases x <;> fin_cases y <;> decide

lemma Gamma_xor_right {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (a b : PauliWord n) :
    Gamma K P a (pauliXor a b) = Gamma K P a b := by
  have hs := pauliXor_sympInner_right a b
  rcases Nat.even_or_odd (sympInner a b) with hev | hodd
  · rw [Gamma_even_formula hcode (hs ▸ hev), Gamma_even_formula hcode hev]
    have hxor2 : pauliXor a (pauliXor a b) = b :=
      funext fun i => by simp only [pauliXor, ← pauliXor1_assoc, pauliXor1_self, pauliXor1_zero_left]
    have hph_sq : pauliPhase a b * pauliPhase a b = 1 := by
      have h1 : pauliPhase a b * pauliPhase b a = 1 := by
        unfold pauliPhase
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => pauliPhase1_mul_self (a i) (b i)
      have h2 : pauliPhase a b = pauliPhase b a := by
        rw [pauliPhase_comm a b, hev.neg_one_pow, one_mul]
      rw [← h2] at h1; exact h1
    have hph_eq : pauliPhase a (pauliXor a b) = pauliPhase a b := by
      have hm1 : pauliMatrix a * (pauliMatrix a * pauliMatrix b) = pauliMatrix b := by
        rw [← Matrix.mul_assoc, pauliMatrix_sq, one_mul]
      rw [pauliMatrix_mul a b, Matrix.mul_smul, pauliMatrix_mul a (pauliXor a b),
        smul_smul, hxor2] at hm1
      have htr := congr_arg (fun M => (M * pauliMatrix b).trace) hm1
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliMatrix_sq] at htr
      have htr1 : (1 : Matrix (QubitIdx n) (QubitIdx n) ℂ).trace = (2 : ℂ) ^ n := by
        have h0 := pauliMatrix_trace (fun _ : Fin n => (0 : Fin 4))
        rw [pauliMatrix_zero] at h0
        simp [h0]
      rw [htr1] at htr
      have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have hprod1 : pauliPhase a b * pauliPhase a (pauliXor a b) = 1 := by
        apply mul_right_cancel₀ h2n
        simpa [one_mul] using htr
      calc pauliPhase a (pauliXor a b)
          = (pauliPhase a b * pauliPhase a b) * pauliPhase a (pauliXor a b) := by rw [hph_sq, one_mul]
        _ = pauliPhase a b * (pauliPhase a b * pauliPhase a (pauliXor a b)) := by ring
        _ = pauliPhase a b := by rw [hprod1, mul_one]
    rw [hxor2, hph_eq]; ring
  · rw [Gamma_odd_symp_zero hcode (hs ▸ hodd), Gamma_odd_symp_zero hcode hodd]

/-- Projector row-sum identity: $\sum_{b} \Gamma_{a,b}(\varrho) = (2^n / K) \Gamma_{a,a}(\varrho)$. -/
theorem Gamma_row_sum {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hcode : IsQuantumCode n K d P) (a : PauliWord n) :
    ∑ b : PauliWord n, Gamma K P a b = ((2 : ℝ) ^ n / (K : ℝ)) * Gamma K P a a := by
  obtain ⟨hK, hHerm, hProj, hTr, _⟩ := hcode
  have hrho_sq : codeState K P * codeState K P = ((K : ℂ)⁻¹) • codeState K P := by
    unfold codeState
    rw [Matrix.smul_mul, Matrix.mul_smul, hProj, smul_smul]
  have hcomp : ∑ b : PauliWord n, (pauliMatrix b * codeState K P).trace • pauliMatrix b =
      ((2 : ℂ) ^ n) • codeState K P := pauli_completeness (codeState K P)
  have hsumC : ∑ b : PauliWord n,
      (pauliMatrix a * codeState K P).trace * (pauliMatrix b * codeState K P).trace *
      (pauliMatrix a * pauliMatrix b * codeState K P).trace =
      (((2 : ℂ) ^ n) * ((K : ℂ)⁻¹)) *
      ((pauliMatrix a * codeState K P).trace * (pauliMatrix a * codeState K P).trace *
       (pauliMatrix a * pauliMatrix a * codeState K P).trace) := by
    have htr1 : (pauliMatrix a * pauliMatrix a * codeState K P).trace = 1 := by
      rw [pauliMatrix_sq, one_mul]
      have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold codeState
      rw [Matrix.trace_smul, smul_eq_mul, hTr, inv_mul_cancel₀ hK0]
    rw [htr1, mul_one]
    have hstep : ∑ b : PauliWord n,
        (pauliMatrix b * codeState K P).trace * (pauliMatrix a * pauliMatrix b * codeState K P).trace =
        (pauliMatrix a * (∑ b : PauliWord n, (pauliMatrix b * codeState K P).trace • pauliMatrix b) *
          codeState K P).trace := by
      simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    calc ∑ b : PauliWord n,
          (pauliMatrix a * codeState K P).trace * (pauliMatrix b * codeState K P).trace *
          (pauliMatrix a * pauliMatrix b * codeState K P).trace
        = (pauliMatrix a * codeState K P).trace * ∑ b : PauliWord n,
            (pauliMatrix b * codeState K P).trace * (pauliMatrix a * pauliMatrix b * codeState K P).trace := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = (pauliMatrix a * codeState K P).trace *
            (pauliMatrix a * (((2 : ℂ) ^ n) • codeState K P) * codeState K P).trace := by
            rw [hstep, hcomp]
      _ = (pauliMatrix a * codeState K P).trace *
            (((2 : ℂ) ^ n) * ((K : ℂ)⁻¹) * (pauliMatrix a * codeState K P).trace) := by
            congr 1
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hrho_sq,
              Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
            ring
      _ = (((2 : ℂ) ^ n) * ((K : ℂ)⁻¹)) *
            ((pauliMatrix a * codeState K P).trace * (pauliMatrix a * codeState K P).trace) := by ring
  have hre := congr_arg Complex.re hsumC
  rw [re_sum] at hre
  have hc_real : ((((2 : ℝ) ^ n / (K : ℝ) : ℝ) : ℂ)) = ((2 : ℂ) ^ n) * ((K : ℂ)⁻¹) := by
    push_cast; ring
  rw [← hc_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  simpa [Gamma] using hre

/-- Pure-code vanishing: if `0 < wt(e) < d`, then `pauliExp K P e = 0`. -/
lemma pauliExp_pure_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hpure : IsPureQuantumCode n K d P) {e : PauliWord n}
    (hpos : 0 < pauliWeight e) (hlt : pauliWeight e < d) :
    pauliExp K P e = 0 := by
  rcases hpure with ⟨⟨_, _, hProj, _, _⟩, hzero⟩
  unfold pauliExp codeState
  have h1 : (pauliMatrix e * P).trace = (P * pauliMatrix e * P).trace := by
    calc (pauliMatrix e * P).trace
        = (pauliMatrix e * (P * P)).trace := by rw [hProj]
      _ = ((pauliMatrix e * P) * P).trace := by rw [Matrix.mul_assoc]
      _ = (P * (pauliMatrix e * P)).trace := Matrix.trace_mul_comm _ _
      _ = (P * pauliMatrix e * P).trace := by rw [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h1, hzero e hpos hlt,
    Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- Pure-code vanishing on $\Gamma_{a,b}(\varrho)$ whenever any of `a`, `b`, or `a ⊕ b` has weight in `1..d-1`. -/
lemma Gamma_pure_zero {n K d : Nat} {P : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hpure : IsPureQuantumCode n K d P) {a b : PauliWord n}
    (h : (0 < pauliWeight a ∧ pauliWeight a < d) ∨
         (0 < pauliWeight b ∧ pauliWeight b < d) ∨
         (0 < pauliWeight (pauliXor a b) ∧ pauliWeight (pauliXor a b) < d)) :
    Gamma K P a b = 0 := by
  rcases Nat.even_or_odd (sympInner a b) with hev | hodd
  · rw [Gamma_even_formula hpure.1 hev]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pauliExp_pure_zero hpure h1 h2]; ring
    · rw [pauliExp_pure_zero hpure h1 h2]; ring
    · rw [pauliExp_pure_zero hpure h1 h2]; ring
  · exact Gamma_odd_symp_zero hpure.1 hodd

end QECC
