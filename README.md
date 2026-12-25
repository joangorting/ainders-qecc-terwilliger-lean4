# Purely Rational Terwilliger-SDP Upper Bounds for 20–25 Qubit Quantum Error-Correcting Codes Verified in Lean 4

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark (`ORCID: 0009-0001-5943-3957`)  
**License:** MIT (`LICENSE`, `CITATION.cff`)  
**Toolchain:** Lean `v4.36.0` / Mathlib `v4.36.0`

## Summary of Formally Verified Results

This repository provides a self-contained Pure Lean 4 (`v4.36.0`) formalization of the general-$n$ quaternary Terwilliger-algebra semidefinite programming (SDP) relaxation for binary quantum error-correcting codes—built unconditionally for arbitrary $n \in \mathbb{N}$ directly from the first-principles Knill–Laflamme projector equations on $(\mathbb{C}^2)^{\otimes n}$—together with five newly certified projector non-existence theorems at $n \in \{20, 22, 25\}$ qubits and distances $\delta \in \{3, 4, 5, 7, 10\}$ extending exact Terwilliger-SDP certificates for $\delta \ge 3$ past $n = 19$. (Related 2026 work by C. Xiang formalized a Lean 4 three-copy SDP bound for the 7-qubit distance-2 code $((7, 26, 2))_2$, `10.5281/zenodo.25004277`—introducing the quantum $3^{-i/2}$ diagonal congruence and a conditional block-PSD lemma discharged for $n \in \{6, 7\}$—and gave analytic / Python-verified three-copy SDP bounds for odd-length distance-2 codes, `10.5281/zenodo.25102013`; K. Hashimoto, `10.5281/zenodo.24912735`, applies an analogous positive diagonal congruence to classical binary codes $A(n, d)$, pairing Lean-certified classical benchmark bounds with a standalone Python-verified quadruple-distance SDP certificate. See `docs/prior_art_gate0.md` for a curated prior-art summary.)

| Lean Theorem (`Solution.lean`) | Scope (Formally Proved Projector Statement) | Mathematical Corollary | Rains Shadow LP Baseline (External Comparison) | Blocks / Orbits |
| :--- | :--- | :---: | :---: | :---: |
| `QECC.no_pure_qecc_25_1_10` | No pure $((25, 1, 10))_2$ projector | No 9-uniform 25-qubit pure state | Shadow LP feasible (exact $\mathbb{Q}$ witness; shortened pure $((24,2,9))_2$ also LP-feasible) | 182 / 1,497 |
| `QECC.no_qecc_20_11_7` | No general $((20, 11, 7))_2$ projector | $K_{\max}(20, 7) \le 10$ | $K_{\mathrm{LP}}(20, 7) = 11$ | 121 / 1,232 |
| `QECC.no_qecc_20_3658_4` | No general $((20, 3658, 4))_2$ projector | $K_{\max}(20, 4) \le 3657$ | $K_{\mathrm{LP}}(20, 4) = 4025$ ($-368$, $-9.14\%$) | 121 / 1,232 |
| `QECC.no_qecc_22_1500_5` | No general $((22, 1500, 5))_2$ projector | $K_{\max}(22, 5) \le 1499$ | $K_{\mathrm{LP}}(22, 5) = 1710$ ($-211$, $-12.34\%$) | 144 / 1,690 |
| `QECC.no_qecc_22_54000_3` | No general $((22, 54000, 3))_2$ projector | $K_{\max}(22, 3) \le 53999$ | $K_{\mathrm{LP}}(22, 3) = 56433$ ($-2434$, $-4.31\%$) | 144 / 1,690 |

### Scope Boundary (Formal vs. External Benchmarks)

- **Machine-checked in Lean 4.36.0 (`Solution.lean`):** The five exported theorems in `Challenge.lean` / `Solution.lean` unconditionally refute the existence of any Hermitian rank-$K$ orthogonal projector $P \in \mathbb{C}^{2^n \times 2^n}$ satisfying `IsQuantumCode n K d P` (and additionally `P * pauliMatrix e * P = 0` for $0 < \operatorname{wt}(e) < d$ in `IsPureQuantumCode 25 1 10 P`). Subprojector monotonicity ($K_{\max}(n, d) \le K - 1$) and the equivalence of pure $((25, 1, 10))_2$ projectors with $9$-uniform $25$-qubit pure states are immediate mathematical corollaries outside the five exported Lean statements. No external solver, floating-point computation, `native_decide`, or non-standard axiom is trusted.
- **External literature, offline algebra, & numerical observations (outside Lean):** Offline certificate-extraction identities (the diagonal $\sqrt{3}$-elimination congruence, block scaling identity, and closed-form orthogonal Terwilliger inverse) lie outside the Lean trusted base: Lean soundness does not depend on them because `mult` enters Lean purely as a nonnegative integer weight. Exact rational feasible witnesses for the Rains shadow LP relaxation (`data/lp_shadow_witnesses.json`, including the shortened pure $((24, 2, 9))_2$ witness disproving LP infeasibility in F. Huber's 2017 dissertation §5.11.4), exact rational Farkas dual infeasibility certificates at $K_{\mathrm{LP}} + 1$ (`data/lp_shadow_farkas_infeas.json`, proving exact optimality of $K_{\mathrm{LP}} \in \{11, 4025, 1710, 56433\}$ via downward monotonicity), all 712/712 distinct admissible `(a, k)` block metadata checks (`mult` / `DEN = 1`), and scaling/orthogonality/closed-form-$D$/smoothness identities are checked by `scripts/check_offline_metadata.py`. The offline 106-bit numerical SDP solver (`sdp_dd`), its benchmark checks, and its numerical feasibility probes at $K = 10$ for $(20, \cdot, 7)$ and $K = 3657$ for $(20, \cdot, 4)$ are unbundled synthesis observations outside this archive and not trusted by Lean. Literature context (`codetables.de`, Anglès Munné & Huber `arXiv:2603.19901`, Anglès Munné–Nemec–Huber `10.1109/TIT.2026.3764684` / `arXiv:2408.10323`, Xiang `10.5281/zenodo.25004277` and `10.5281/zenodo.25102013`, Hashimoto `10.5281/zenodo.24912735`, Huber 2017 dissertation §5.11.4, Rains 1999, Huber–Gühne–Siewert 2017) is external to Lean's trusted proof kernel.

## Architecture

1. **`QECC/Defs.lean` (`Challenge.lean`):** Explicit Kronecker-product $n$-qubit Pauli matrices $E_e \in \mathbb{C}^{2^n \times 2^n}$, Pauli weight, `IsQuantumCode`, and `IsPureQuantumCode`.
2. **`QECC/PauliAlgebra.lean`:** Hermiticity, involution, trace orthogonality, product phase, commutation parity, and Pauli completeness over $\mathbb{C}^{2^n \times 2^n}$.
3. **`QECC/QuantumMoment.lean`:** First-principles PSD proof for the $4^n \times 4^n$ triple-product Pauli moment matrix $\Gamma_{a,b}(\varrho) = \operatorname{Re}\bigl(\operatorname{Tr}(E_a \varrho)\operatorname{Tr}(E_b \varrho)\operatorname{Tr}(E_a E_b \varrho)\bigr)$ with $\varrho = K^{-1} P$, via $M_f = \sum_a f(a) \operatorname{Tr}(E_a \varrho)\, E_a$ and $\frac{1}{K}\sum_{r,c}|(P M_f)_{r,c}|^2 \ge 0$, together with $S_3$-invariance, symplectic-parity vanishing, projector row-sum identity, and pure-code vanishing.
4. **`QECC/MacWilliams.lean`:** Generating-function proof of the quaternary Krawtchouk character sum and the Quantum MacWilliams / Knill–Laflamme identity, plus the $S_3$-symmetric 4-index enumerator `matWeight4`.
5. **`QECC/TerwilligerPSD.lean`:** Elementary, general-$n$, representation-theory-free proof of positive semidefiniteness of all Terwilliger blocks $E^{(a,k)}$ via peeled Schur-product integer kernels (`p2Int` zero-row-sum kernel and antisymmetric pairs, $\pm 1$ per ordered pair) evaluating to `evalAInt * evalPInt`.
6. **`QECC/CholeskyNat.lean`:** Pure-`Nat` signed-integer (`SNat`) Cholesky–Gershgorin diagonal-dominance PSD verifier (`S2 * W - DEN * R R^T` diagonally dominant with signed inequality $E_{ii} \ge \sum_{j \ne i} |E_{ij}|$, and `DEN = 1` across all 712 blocks).
7. **`QECC/DualEngine.lean` & `QECC/FastVerify.lean`:** Complete weak-duality engine (`dual_cert_refutes` and pair-grouped pure-`Nat` acceleration `dual_cert_refutes_fast`).
8. **`QECC/Certs/{Pure25_1_10,Gen20_11_7,Gen20_3658_4,Gen22_1500_5,Gen22_54000_3}`:** Sharded purely rational ($\mathbb{Q}$, $\sqrt{3}$-free) dual certificates checked entirely by kernel reduction (`decide`, zero `native_decide`).

## Independent Verification

### Prerequisites

- **Standalone offline metadata check (`scripts/check_offline_metadata.py`):** Python $\ge 3.9$ (standard library only, zero third-party packages).
- **Full multi-kernel verification (`scripts/verify_all_gates.sh`):**
  - The `leanprover/lean4:v4.36.0` toolchain distribution bundling `lean`, `lake`, `leanchecker`, `leanexport`, `nanoda_bin`, and `con-ron` (override `LEAN_TOOLCHAIN_DIR` if installed outside `~/.elan`).
  - Python $\ge 3.9$, plus either `uv` (which provisions `pyyaml` and `jsonschema` automatically) or a Python environment with `pyyaml` and `jsonschema` installed for Gate-0 schema validation of `formalization.yaml`.
  - macOS (`/usr/bin/time -l`) or Linux (`/usr/bin/time -v`).

### Running Verification

The script `scripts/verify_all_gates.sh` executes one preliminary Gate 0 followed by six verification gates (Gates 1–6, with Gate 6A and Gate 6B) across three distinct Lean 4 kernel implementations (official Lean 4 kernel via `lake --wfail build` and `leanchecker --fresh`, `nanoda_bin` on `solution.ndjson`, and `con-ron --verified` on `solution.ndjson`), plus local unsandboxed `lake comparator --inadvisably-no-sandbox` statement-equivalence matching of isolated `Challenge.lean` against `Solution.lean`.

On a fresh copy without `.lake/`, fetch the pinned dependencies from `lake-manifest.json` and prebuilt Mathlib `.olean` cache first with `lake exe cache get` (also invoked automatically by `scripts/verify_all_gates.sh` when `.lake/packages` is absent; the recorded verification pass ran with pre-fetched `.lake/packages`). Note that `comparator.json` ships `"enable_nanoda": true` for standard Linux `bwrap` execution (not exercised on macOS); on macOS, `scripts/verify_all_gates.sh` invokes `nanoda_bin` directly on `solution.ndjson` in Gate 5 and passes `external_kernels: {}` to unsandboxed `lake comparator --inadvisably-no-sandbox` in Gate 6B to avoid re-running `nanoda_bin` redundantly.

```bash
lake exe cache get
./scripts/verify_all_gates.sh --force ../verify_local
```

Offline supporting metadata (all 12 exact rational Rains shadow LP feasibility witnesses including shortened pure $((24, 2, 9))_2$, all 4 exact rational Farkas dual infeasibility certificates at $K_{\mathrm{LP}} + 1$, 712/712 distinct admissible certificate block checks, and scaling/orthogonality/closed-form-$D$/smoothness identities) can also be verified independently with zero third-party packages:

```bash
python3 ./scripts/check_offline_metadata.py
```

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
