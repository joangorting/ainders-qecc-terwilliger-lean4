/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin

/-!
# First-Principles Definitions of Binary Quantum Error-Correcting Codes

Defines $n$-qubit Pauli matrices $E_e \in \mathbb{C}^{2^n \times 2^n}$ indexed by
$e : \mathrm{Fin}\, n \to \mathrm{Fin}\, 4$ ($0 \mapsto I$, $1 \mapsto X$, $2 \mapsto Y$,
$3 \mapsto Z$) as explicit Kronecker products, together with the Knill–Laflamme
characterization of general $((n, K, \delta))_2$ quantum error-correcting codes
(`IsQuantumCode`) and pure $((n, K, \delta))_2$ quantum codes (`IsPureQuantumCode`).
-/

@[expose] public section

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

end QECC
