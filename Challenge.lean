/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Challenge: First-Principles Binary Quantum Error-Correcting Code Bounds ($n = 20\text{–}25$)

Self-contained problem specification importing only Mathlib (`v4.36.0`).
Defines $n$-qubit Pauli operators as explicit Kronecker products over $\mathbb{C}$,
the Knill–Laflamme conditions for general $((n, K, \delta))_2$ quantum codes (`IsQuantumCode`)
and pure $((n, K, \delta))_2$ quantum codes (`IsPureQuantumCode`), and states five
non-existence theorems for $n \in \{20, 22, 25\}$ qubits strictly beyond the Rains shadow LP bound.
-/

namespace QECC

open scoped BigOperators Matrix

/-- An $n$-qubit Pauli string indexed by `Fin n → Fin 4` (`0=I, 1=X, 2=Y, 3=Z`). -/
abbrev PauliWord (n : Nat) := Fin n → Fin 4

/-- Computational basis index for $n$ qubits (`Fin n → Fin 2`). -/
abbrev QubitIdx (n : Nat) := Fin n → Fin 2

/-- Single-qubit Pauli matrices `I, X, Y, Z` over `ℂ`. -/
def pauli1 (p : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match p.val with
  | 0 => Matrix.of fun r c => if r = c then 1 else 0
  | 1 => Matrix.of fun r c => if r ≠ c then 1 else 0
  | 2 => Matrix.of fun r c =>
      if r = 0 ∧ c = 1 then -Complex.I else if r = 1 ∧ c = 0 then Complex.I else 0
  | _ => Matrix.of fun r c =>
      if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then -1 else 0

/-- $n$-qubit Pauli tensor-product matrix $E_e = \bigotimes_{i=0}^{n-1} \sigma_{e(i)}$. -/
def pauliMatrix {n : Nat} (e : PauliWord n) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  Matrix.of fun r c => ∏ i : Fin n, pauli1 (e i) (r i) (c i)

/-- Pauli weight: number of qubits on which $E_e$ acts nontrivially. -/
def pauliWeight {n : Nat} (e : PauliWord n) : Nat :=
  (Finset.univ.filter fun i : Fin n => e i ≠ 0).card

/-- A general binary quantum error-correcting code $((n, K, \delta))_2$:
a rank-$K$ orthogonal projector $P$ on $(\mathbb{C}^2)^{\otimes n}$ satisfying the
Knill–Laflamme error-correction conditions for all Pauli strings of weight $< \delta$. -/
def IsQuantumCode (n K d : Nat) (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) : Prop :=
  1 ≤ K ∧
  P.IsHermitian ∧
  P * P = P ∧
  P.trace = (K : ℂ) ∧
  ∀ e : PauliWord n, pauliWeight e < d → ∃ c : ℂ, P * pauliMatrix e * P = c • P

/-- A pure binary quantum error-correcting code $((n, K, \delta))_2$:
a quantum code satisfying $P E_e P = 0$ for all non-identity Pauli strings of
weight $0 < \operatorname{wt}(e) < \delta$. When $K = 1$, this is equivalently a
$(\delta - 1)$-uniform $n$-qubit pure quantum state (self-dual $((n, 1, \delta))_2$ code). -/
def IsPureQuantumCode (n K d : Nat) (P : Matrix (QubitIdx n) (QubitIdx n) ℂ) : Prop :=
  IsQuantumCode n K d P ∧
  ∀ e : PauliWord n, 0 < pauliWeight e → pauliWeight e < d → P * pauliMatrix e * P = 0

/-- No pure 25-qubit distance-10 quantum code $((25, 1, 10))_2$ (equivalently, no 9-uniform
25-qubit pure quantum state) exists. -/
theorem no_pure_qecc_25_1_10 (P : Matrix (QubitIdx 25) (QubitIdx 25) ℂ)
    (hp : IsPureQuantumCode 25 1 10 P) : False := by sorry

/-- No general (additive or non-additive) $((20, 11, 7))_2$ binary quantum code exists
(certifying $K_{\max}(20, 7) \le 10$ against the Rains shadow LP bound $11$). -/
theorem no_qecc_20_11_7 (P : Matrix (QubitIdx 20) (QubitIdx 20) ℂ)
    (hc : IsQuantumCode 20 11 7 P) : False := by sorry

/-- No general (additive or non-additive) $((20, 3658, 4))_2$ binary quantum code exists
(certifying $K_{\max}(20, 4) \le 3657$ against the Rains shadow LP bound $4025$). -/
theorem no_qecc_20_3658_4 (P : Matrix (QubitIdx 20) (QubitIdx 20) ℂ)
    (hc : IsQuantumCode 20 3658 4 P) : False := by sorry

/-- No general (additive or non-additive) $((22, 1500, 5))_2$ binary quantum code exists
(certifying $K_{\max}(22, 5) \le 1499$ against the Rains shadow LP bound $1710$). -/
theorem no_qecc_22_1500_5 (P : Matrix (QubitIdx 22) (QubitIdx 22) ℂ)
    (hc : IsQuantumCode 22 1500 5 P) : False := by sorry

/-- No general (additive or non-additive) $((22, 54000, 3))_2$ binary quantum code exists
(certifying $K_{\max}(22, 3) \le 53999$ against the Rains shadow LP bound $56433$). -/
theorem no_qecc_22_54000_3 (P : Matrix (QubitIdx 22) (QubitIdx 22) ℂ)
    (hc : IsQuantumCode 22 54000 3 P) : False := by sorry

end QECC
