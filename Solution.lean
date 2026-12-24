/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import QECC.Defs
import QECC.Certs.Pure25_1_10
import QECC.Certs.Gen20_11_7
import QECC.Certs.Gen20_3658_4
import QECC.Certs.Gen22_1500_5
import QECC.Certs.Gen22_54000_3

/-!
# Solution: Pure Lean `v4.36.0` Machine-Checked Terwilliger-SDP Bounds for $n = 20\text{–}25$ Qubits

Exposes the exact `Challenge.lean` definitions (via `QECC.Defs`) and proves all five
$n \in \{20, 22, 25\}$ quantum error-correcting code non-existence theorems from
first-principles Knill–Laflamme projectors using purely rational ($\mathbb{Q}$, $\sqrt{3}$-free)
Terwilliger-algebra dual certificates and pure-`Nat` `CholeskyNat` PSD verification:
- `QECC.no_pure_qecc_25_1_10`
- `QECC.no_qecc_20_11_7`
- `QECC.no_qecc_20_3658_4`
- `QECC.no_qecc_22_1500_5`
- `QECC.no_qecc_22_54000_3`

Complete kernel-checked proofs with zero unfinished placeholders, zero custom postulates,
zero native evaluation bypass, zero floating-point trust, and standard foundations only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

namespace QECC

theorem no_pure_qecc_25_1_10 (P : Matrix (QubitIdx 25) (QubitIdx 25) ℂ)
    (hp : IsPureQuantumCode 25 1 10 P) : False :=
  Certs.Pure25_1_10.no_pure_qecc_25_1_10 P hp

theorem no_qecc_20_11_7 (P : Matrix (QubitIdx 20) (QubitIdx 20) ℂ)
    (hc : IsQuantumCode 20 11 7 P) : False :=
  Certs.Gen20_11_7.no_qecc_20_11_7 P hc

theorem no_qecc_20_3658_4 (P : Matrix (QubitIdx 20) (QubitIdx 20) ℂ)
    (hc : IsQuantumCode 20 3658 4 P) : False :=
  Certs.Gen20_3658_4.no_qecc_20_3658_4 P hc

theorem no_qecc_22_1500_5 (P : Matrix (QubitIdx 22) (QubitIdx 22) ℂ)
    (hc : IsQuantumCode 22 1500 5 P) : False :=
  Certs.Gen22_1500_5.no_qecc_22_1500_5 P hc

theorem no_qecc_22_54000_3 (P : Matrix (QubitIdx 22) (QubitIdx 22) ℂ)
    (hc : IsQuantumCode 22 54000 3 P) : False :=
  Certs.Gen22_54000_3.no_qecc_22_54000_3 P hc

end QECC
