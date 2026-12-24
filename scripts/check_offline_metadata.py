#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""
Independent zero-dependency exact-rational (Fraction) check of offline
supporting metadata outside the Lean 4 proof kernel (requires Python >= 3.9):
  1. All 12 Rains shadow LP feasibility witnesses in data/lp_shadow_witnesses.json
     (including the shortened pure ((24, 2, 9))_2 witness disproving LP infeasibility)
     and all 4 exact rational Farkas dual infeasibility certificates at K_LP + 1
     in data/lp_shadow_farkas_infeas.json (which together with downward
     monotonicity of Rains shadow LP feasibility in K prove exact optimality of K_LP).
  2. All 712 certificate blocks across the 5 Lean certificates in QECC/Certs/:
     verifies complete distinct admissible (a, k) coverage, mult == 2^(2n-a-k)(n+a-2k)!,
     and DEN == 1.
  3. Exact block-scaling identity (exhaustive for i <= j at n in {6, 8}, plus sampled
     weight pairs at n = 20 and n = 25), exact Terwilliger-basis orthogonality
     with respect to diag(gamma) and closed-form norm D_{i,j,a,k} (exhaustive at
     n in {6, 8} and sampled at n = 20, 25), and prime-factor smoothness
     (largest prime factor <= n) of lcm(num(D_{i,j,a,k})) for n in {20, 22, 25}.
"""

from fractions import Fraction
import json
import math
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def comb(n: int, k: int) -> int:
    if n < 0 or k < 0 or k > n:
        return 0
    return math.comb(n, k)


def krawtchouk(j: int, i: int, n: int) -> int:
    s = 0
    for a in range(min(i, j) + 1):
        c = comb(i, a) * comb(n - i, j - a) * (3 ** (j - a))
        s += -c if (a & 1) else c
    return s


def falling(x: int, r: int) -> int:
    if r == 0:
        return 1
    if x < r:
        return 0
    out = 1
    for m in range(r):
        out *= x - m
    return out


def eval_A_int(p: int, e: int, a: int) -> int:
    s = 0
    for g in range(a + 1):
        s += ((-2) ** (a - g)) * (4 ** g) * comb(a, g) * falling(p, g) * falling(e, a - g)
    return s


def eval_P_int(T: int, Z: int, X: int, Y: int, kp: int) -> int:
    s = 0
    for c in range(kp + 1):
        s += (
            ((-2) ** (kp - c))
            * (2 ** c)
            * comb(kp, c)
            * falling(T, c)
            * falling(Z, c)
            * falling(X, kp - c)
            * falling(Y, kp - c)
        )
    return s


def terw_coeff_int(n: int, a: int, k: int, i: int, j: int, t: int, p: int) -> int:
    e = t - p
    return eval_A_int(p, e, a) * eval_P_int(t - a, n + t - i - j, i - t, j - t, k - a)


def block_mult(n: int, a: int, k: int) -> int:
    return (1 << (2 * n - a - k)) * math.factorial(n + a - 2 * k)


def beta_val(i: int, j: int, k: int, m: int, t: int) -> int:
    s = 0
    for u in range(max(t, k), min(m - k, i, j) + 1):
        c = comb(u, t) * comb(m - 2 * k, u - k) * comb(m - k - u, i - u) * comb(m - k - u, j - u)
        if c:
            s += -c if ((t - u) & 1) else c
    return s


def gamma_val(i: int, j: int, t: int, p: int, n: int) -> int:
    c1, c2, c3, c4, c5 = p, t - p, i - t, j - t, n - i - j + t
    if min(c1, c2, c3, c4, c5) < 0:
        return 0
    mult = math.factorial(n) // (
        math.factorial(c1) * math.factorial(c2) * math.factorial(c3) * math.factorial(c4) * math.factorial(c5)
    )
    return (3 ** (i + j - t)) * (2 ** (t - p)) * mult


def alpha_tilde_frac(i: int, j: int, t: int, p: int, a: int, k: int, n: int) -> Fraction:
    b = beta_val(i - a, j - a, k - a, n - a, t - a)
    if b == 0:
        return Fraction(0)
    s = 0
    for g in range(max(0, p - (t - a)), min(p, a) + 1):
        c = comb(a, g) * comb(t - a, p - g)
        if c:
            term = c * (2 ** (t - a - p + g))
            s += -term if ((a - g) & 1) else term
    if s == 0:
        return Fraction(0)
    return Fraction(b * s, 3 ** t)


def closed_form_D(n: int, i: int, j: int, a: int, k: int) -> Fraction:
    num = comb(n + a - 2 * k, i - k) * comb(n + a - 2 * k, j - k)
    den = (3 ** (i + j)) * comb(n, a) * (2 ** a) * (comb(n - a, k - a) - comb(n - a, k - a - 1))
    require(den > 0, f"Nonpositive closed-form denominator at {(n, i, j, a, k)}")
    return Fraction(num, den)


def check_lp_witnesses() -> None:
    data = json.loads((ROOT / "data" / "lp_shadow_witnesses.json").read_text())
    expected_keys = {
        "7_1_4_sd",
        "13_1_6_sd",
        "19_1_8_sd",
        "25_1_10_sd",
        "24_2_9_pure",
        "20_11_7_gen",
        "20_4025_4_gen",
        "20_3658_4_gen",
        "22_1710_5_gen",
        "22_1500_5_gen",
        "22_56433_3_gen",
        "22_54000_3_gen",
    }
    require(isinstance(data, dict) and set(data.keys()) == expected_keys, f"Unexpected LP witness keys: {set(data.keys())}")
    for key, vals in sorted(data.items()):
        n_s, K_s, d_s, kind = key.split("_")
        n, K, delta = int(n_s), int(K_s), int(d_s)
        selfdual = (kind == "sd")
        pure = (kind in {"sd", "pure"})
        A = [Fraction(x) for x in vals]
        require(len(A) == n + 1, f"Length mismatch in {key}")
        require(A[0] == 1, f"A[0] != 1 in {key}")
        require(all(x >= 0 for x in A), f"Negative A in {key}")
        require(sum(A) == Fraction(1 << n, K), f"Sum A mismatch in {key}")
        B = [Fraction(K, 1 << n) * sum(krawtchouk(j, i, n) * A[i] for i in range(n + 1)) for j in range(n + 1)]
        S = [Fraction(1, 1 << n) * sum(((-1) ** i) * krawtchouk(j, i, n) * A[i] for i in range(n + 1)) for j in range(n + 1)]
        require(all(x >= 0 for x in S), f"Negative shadow S in {key}")
        for j in range(delta):
            require(B[j] == A[j], f"KL equality B[{j}] != A[{j}] in {key}")
        for j in range(delta, n + 1):
            require(B[j] >= A[j], f"Rains inequality B[{j}] < A[{j}] in {key}")
        if pure:
            for j in range(1, delta):
                require(A[j] == 0, f"Pure vanishing A[{j}] != 0 in {key}")
        if selfdual:
            for j in range(n + 1):
                require(B[j] == A[j], f"Self-dual B[{j}] != A[{j}] in {key}")
    # Enforce exact shortening provenance linking 24_2_9_pure to 25_1_10_sd and min shadow = 311/345600
    A25 = [Fraction(x) for x in data["25_1_10_sd"]]
    A24 = [Fraction(x) for x in data["24_2_9_pure"]]
    for i in range(25):
        require(A24[i] == Fraction(25 - i, 25) * A25[i], f"Shortening mismatch at i={i}")
    S24 = [Fraction(1, 1 << 24) * sum(((-1) ** i) * krawtchouk(j, i, 24) * A24[i] for i in range(25)) for j in range(25)]
    require(min(S24) == Fraction(311, 345600), f"Unexpected min shadow for 24_2_9_pure: {min(S24)}")
    print(f"LP_SHADOW_WITNESSES: PASS ({len(data)}/12 exact Fraction witnesses verified, including shortened pure (24,2,9) with min(S)=311/345600)")


def check_lp_farkas_infeas() -> None:
    data = json.loads((ROOT / "data" / "lp_shadow_farkas_infeas.json").read_text())
    expected_keys = {
        "20_12_7_gen_infeas",
        "20_4026_4_gen_infeas",
        "22_1711_5_gen_infeas",
        "22_56434_3_gen_infeas",
    }
    require(isinstance(data, dict) and set(data.keys()) == expected_keys, f"Unexpected Farkas keys: {set(data.keys())}")
    for key, cert in sorted(data.items()):
        n_s, K_s, d_s, _kind, _tag = key.split("_")
        for fld in ("n", "K", "delta"):
            require(type(cert[fld]) is int, f"Non-integer {fld} in {key}: {cert[fld]!r}")
        n, K, delta = cert["n"], cert["K"], cert["delta"]
        require((n, K, delta) == (int(n_s), int(K_s), int(d_s)), f"Key/payload mismatch in {key}")
        u_eq = [Fraction(x) for x in cert["u_eq"]]
        v_ineq = [Fraction(x) for x in cert["v_ineq"]]
        w_shadow = [Fraction(x) for x in cert["w_shadow"]]
        require(len(u_eq) == delta, f"u_eq length mismatch in {key}")
        require(len(v_ineq) == n + 1 - delta, f"v_ineq length mismatch in {key}")
        require(len(w_shadow) == n + 1, f"w_shadow length mismatch in {key}")
        require(all(x >= 0 for x in v_ineq), f"Negative v_ineq in {key}")
        require(all(x >= 0 for x in w_shadow), f"Negative w_shadow in {key}")
        two_n = 1 << n
        c = []
        for i in range(n + 1):
            val = Fraction(0)
            for j in range(delta):
                val += u_eq[j] * (K * krawtchouk(j, i, n) - (two_n if i == j else 0))
            for j in range(delta, n + 1):
                val += v_ineq[j - delta] * (K * krawtchouk(j, i, n) - (two_n if i == j else 0))
            for j in range(n + 1):
                val += w_shadow[j] * (((-1) ** i) * krawtchouk(j, i, n))
            c.append(val)
        require(c[0] < 0, f"Farkas c[0] >= 0 in {key}: {c[0]}")
        require(all(ci <= 0 for ci in c[1:]), f"Farkas c[i] > 0 in {key}")
    print(f"LP_SHADOW_FARKAS_INFEAS: PASS ({len(data)}/4 exact Fraction dual infeasibility certificates at K_LP + 1)")


def check_cert_blocks() -> None:
    cases = [
        ("Pure25_1_10", 25, 182),
        ("Gen20_11_7", 20, 121),
        ("Gen20_3658_4", 20, 121),
        ("Gen22_1500_5", 22, 144),
        ("Gen22_54000_3", 22, 144),
    ]
    total_blocks = 0
    pat = re.compile(
        r"a\s*:=\s*(\d+)\s+k\s*:=\s*(\d+)\s+rowW\s*:=\s*\[[^\]]*\]\s+mult\s*:=\s*(\d+)\s+S2\s*:=\s*(\d+)\s+DEN\s*:=\s*(\d+)",
        re.S,
    )
    for name, n, exp_blocks in cases:
        blk_dir = ROOT / "QECC" / "Certs" / name
        expected_ak = {(a, k) for a in range(n + 1) for k in range(a, (n + a) // 2 + 1)}
        require(len(expected_ak) == exp_blocks, f"Expected admissible count mismatch for {name}")
        seen_ak = set()
        count = 0
        for f in sorted(blk_dir.glob("Blocks*.lean")):
            for m in pat.finditer(f.read_text()):
                a, k, mult, _s2, den = map(int, m.groups())
                require((a, k) not in seen_ak, f"Duplicate block {(a, k)} in {name}")
                seen_ak.add((a, k))
                require(mult == block_mult(n, a, k), f"mult mismatch in {f}: ({a},{k})")
                require(den == 1, f"DEN != 1 in {f}: {den}")
                count += 1
        require(count == exp_blocks and seen_ak == expected_ak, f"Incomplete (a,k) coverage in {name}: {count}/{exp_blocks}")
        total_blocks += count
    require(total_blocks == 712, f"Expected 712 total blocks, got {total_blocks}")
    print(f"CERT_BLOCK_METADATA: PASS ({total_blocks}/712 distinct admissible blocks: mult == 2^(2n-a-k)(n+a-2k)!, DEN == 1)")


def largest_prime_factor(x: int) -> int:
    lp = 1
    d = 2
    while d * d <= x:
        while x % d == 0:
            lp = d
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        lp = x
    return lp


def check_pair_scaling_and_orthogonality(n: int, pairs: list[tuple[int, int]]) -> tuple[int, int]:
    scale_n = (4 ** n) * math.factorial(n)
    scaling_checked = 0
    ortho_checked = 0
    for i, j in pairs:
        blocks = [
            (a, k)
            for a in range(min(i, j) + 1)
            for k in range(a, min(i, j, (n + a) // 2, n + a - max(i, j)) + 1)
        ]
        tps = [
            (t, p)
            for t in range(max(0, i + j - n), min(i, j) + 1)
            for p in range(t + 1)
        ]
        gammas = {(t, p): gamma_val(i, j, t, p, n) for (t, p) in tps}
        alphas = {}
        for a, k in blocks:
            bm = block_mult(n, a, k)
            for t, p in tps:
                at = alpha_tilde_frac(i, j, t, p, a, k, n)
                alphas[(a, k, t, p)] = at
                lhs = Fraction(bm * terw_coeff_int(n, a, k, i, j, t, p), 1)
                rhs = Fraction(scale_n * (3 ** (i + j)), 1) * at / gammas[(t, p)]
                require(lhs == rhs, f"Scaling mismatch at n={n},{(a,k,i,j,t,p)}")
                scaling_checked += 1
        for idx1, (a1, k1) in enumerate(blocks):
            for idx2 in range(idx1, len(blocks)):
                a2, k2 = blocks[idx2]
                ip = sum(
                    alphas[(a1, k1, t, p)] * alphas[(a2, k2, t, p)] / gammas[(t, p)]
                    for (t, p) in tps
                )
                if idx1 == idx2:
                    require(ip == closed_form_D(n, i, j, a1, k1), f"Closed-form D mismatch at n={n},{(i,j,a1,k1)}")
                else:
                    require(ip == 0, f"Non-orthogonal blocks at n={n},{(i,j,a1,k1,a2,k2)}: {ip}")
                ortho_checked += 1
    return scaling_checked, ortho_checked


def check_scaling_orthogonality_and_smoothness() -> None:
    for n in (6, 8):
        pairs = [(i, j) for i in range(n + 1) for j in range(i, n + 1)]
        sc, oc = check_pair_scaling_and_orthogonality(n, pairs)
        print(f"SCALING_AND_ORTHO_EXHAUSTIVE_N{n}: PASS ({sc} scaling tuples, {oc} block inner products + closed-form D, i <= j)")

    for n, pairs in (
        (20, [(4, 7), (10, 10), (7, 13)]),
        (25, [(10, 10), (12, 13), (10, 15)]),
    ):
        sc, oc = check_pair_scaling_and_orthogonality(n, pairs)
        print(f"SCALING_AND_ORTHO_SAMPLED_N{n}: PASS ({sc} scaling tuples, {oc} block inner products + closed-form D)")

    for n in (20, 22, 25):
        lcm_num = 1
        for i in range(n + 1):
            for j in range(i, n + 1):
                for a in range(min(i, j) + 1):
                    for k in range(a, min(i, j, (n + a) // 2, n + a - max(i, j)) + 1):
                        D = closed_form_D(n, i, j, a, k)
                        require(D > 0, f"Nonpositive D at {(n, i, j, a, k)}")
                        lcm_num = math.lcm(lcm_num, D.numerator)
        lp = largest_prime_factor(lcm_num)
        ndigits = len(str(lcm_num))
        require(lp <= n, f"Non-smooth prime {lp} > {n}")
        print(f"SMOOTH_D_N{n}: PASS (lcm_num={lcm_num}, digits={ndigits}, max_prime={lp} <= {n})")


if __name__ == "__main__":
    check_lp_witnesses()
    check_lp_farkas_infeas()
    check_cert_blocks()
    check_scaling_orthogonality_and_smoothness()
    print("OFFLINE_METADATA_ALL_CHECKS: PASS")
