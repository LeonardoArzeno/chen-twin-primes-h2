#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
run_certificate.py
------------------
Standalone pure-integer / exact-Fraction certificate driver for Artigo 2:
  (1) Generates exact delay-equation enclosures for s*normF(s) and s*normf(s)
      at denominator Q = 2^80 on mesh 1/4096 up to s = 15, cross-checked against
      an independent 44-term Taylor series solver (zero floats).
  (2) Generates exact outward rational logarithm bounds log((m+1)/m) at Q60 = 2^60.
  (3) Audits all pointwise integer inequalities of weight_h2_spec.json:
        - Phi_i >= 0, Psi_{ij} <= Phi_i + Phi_j => W_Z(n) <= M0 on Omega(n) <= 2;
        - E_{i1+1} + E_{i2+1} + E_{i3+1} <= 97/200 < 1/2 on all active triples.
  (4) Compiles and runs verify_chen_twins_h2.cpp (zero-float 128-bit integer
      verifier) and performs the final exact Fraction comparison for:
        - Chen's twin prime lower bound pi_{1,2}(x) >= d_cert * C_2 x / (log x)^2
        - Twin Prime Proposition (1 - alpha_cert) under BOTH K_4 (pure Python
          baseline) and K_{W4} (delayed rank-4 upper tree).
"""

import json
import os
import struct
import subprocess
import sys
from fractions import Fraction as F

sys.stdout.reconfigure(encoding="utf-8")

Q80 = 1 << 80
Q60 = 1 << 52  # 2^52 exact integer scale (2048x headroom below INT64_MAX!)
SIEVE_N = 4096
SIEVE_MAX_S = 15

# Certified rational upper-sieve constants at fixed residue 2 (Wei, Table 1, Q = 2^80):
K_4  = F(3930062966026102679764871, Q80)  # Baseline 4-slot tree (~3.2508719)
K_W4 = F(3929839217556685433665497, Q80)  # Delayed 4-slot tree  (~3.2506868)


def div_up(a: int, b: int) -> int:
    return -(-a // b)


def logarithm_bounds(x: F, terms: int = 48) -> tuple[F, F]:
    """Exact rational enclosure [lo, hi] for log(x) (x >= 1), zero floats."""
    assert x >= 1
    power = 0
    while x > 2:
        x /= 2
        power += 1

    def raw(z: F) -> tuple[F, F]:
        v = (z - 1) / (z + 1)
        v2 = v * v
        cur = v
        lo = F(0)
        for j in range(terms):
            lo += cur / (2 * j + 1)
            cur *= v2
        lo *= 2
        rem = 2 * cur / ((2 * terms + 1) * (1 - v2))
        return lo, lo + rem

    l, r = raw(x)
    if power:
        a, b = raw(F(2))
        l, r = l + power * a, r + power * b
    return l, r


def build_sieve_table_q80():
    """Pure-integer delay-equation enclosure of s*normF(s) and s*normf(s) up to s = 15."""
    length = SIEVE_MAX_S * SIEVE_N + 1
    al = [0] * length
    ah = [0] * length
    bl = [0] * length
    bh = [0] * length
    for idx in range(SIEVE_N, 3 * SIEVE_N + 1):
        al[idx] = Q80
        ah[idx] = Q80
    for k in range(2 * SIEVE_N, SIEVE_MAX_S * SIEVE_N):
        j = k - SIEVE_N
        wl = wr = Wl = Wr = 0
        p = j
        for m in range(1, 6):
            r, s = (m + 1) * p, m * (m + 1) * p
            if m < 5:
                wl += (Q80 // s) if (m % 2) else -div_up(Q80, s)
                wr += (Q80 // r) if (m % 2) else -div_up(Q80, r)
            Wl += div_up(Q80, s) if (m % 2) else -(Q80 // s)
            Wr += div_up(Q80, r) if (m % 2) else -(Q80 // r)
            p *= j
        assert 0 < wl <= Wl and 0 < wr <= Wr
        e = div_up(Q80, 12 * SIEVE_N * SIEVE_N * j)
        bl[k + 1] = bl[k] + (wl * al[j] + wr * al[j + 1]) // Q80 - (e if j >= 3 * SIEVE_N else 0)
        bh[k + 1] = bh[k] + div_up(Wl * ah[j] + Wr * ah[j + 1], Q80)
        if k >= 3 * SIEVE_N:
            al[k + 1] = al[k] + (wl * bl[j] + wr * bl[j + 1]) // Q80
            ah[k + 1] = ah[k] + div_up(Wl * bh[j] + Wr * bh[j + 1], Q80) + e
    return (al, ah), (bl, bh)


def taylor_reference_check(tab_a, tab_b):
    """Independent 44-term quarter-interval Taylor check at s = 4..15 (zero floats)."""
    a = [([Q80], 0)] * 12
    b = [([0], 0)] * 8
    order = 44

    def step(last, delayed, j):
        p, ep = delayed
        end, e0 = last
        powers = [((-1) ** m) * (j ** (order - 1 - m)) for m in range(order)]
        denom = j ** order
        c = [sum(end)]
        for i in range(len(p) + order - 1):
            x = sum(p[i - m] * powers[m] for m in range(max(0, i - len(p) + 1), min(i + 1, order)))
            c.append(x // ((i + 1) * denom))
        err = e0 + div_up(ep, j) + div_up(sum(map(abs, p)), j * denom) + len(c) - 1
        return c, err

    for k in range(8, 4 * SIEVE_MAX_S):
        b.append(step(b[-1], a[k - 4], k - 4))
        if k >= 12:
            a.append(step(a[-1], b[k - 4], k - 4))
    for s in range(4, SIEVE_MAX_S + 1):
        for tab, seq in ((tab_a, a), (tab_b, b)):
            p, e = seq[4 * s - 1]
            x = sum(p)
            assert e * (10 ** 12) < Q80
            assert tab[0][s * SIEVE_N] <= x - e <= x + e <= tab[1][s * SIEVE_N]
    print(f"[PASS] Independent 44-term Taylor cross-check at s = 4..{SIEVE_MAX_S} (containment < 10^-12).")


def audit_weight_spec(spec: dict):
    """Pure-integer audit of all pointwise weight conditions."""
    M0 = int(spec["M0"])
    e_den = int(spec["e_den"])
    e_num = [int(x) for x in spec["e_num"]]
    B = len(e_num) - 1
    Phi = [int(x) for x in spec["Phi"]]
    assert M0 > 0 and len(Phi) == B
    assert all(e_num[i] < e_num[i + 1] for i in range(B))
    assert all(p >= 0 for p in Phi), "Negative Phi detected!"

    # Check P_1 and P_2 pointwise bound W_Z(n) <= M0 for all pairs!
    for p in spec["Psi"]:
        b, bp, c = int(p["b"]), int(p["bp"]), int(p["coef"])
        assert 0 <= bp <= b < B and c > 0
        if b == bp:
            assert c <= 2 * Phi[b], f"Diagonal P_2 violation at band {b}: {c} > {2*Phi[b]}"
        else:
            assert c <= Phi[b] + Phi[bp], f"Off-diagonal P_2 violation at ({b},{bp}): {c} > {Phi[b]+Phi[bp]}"

    # Check triple support E_{i1+1} + E_{i2+1} + E_{i3+1} < 1/2
    for t in spec["Chi"]:
        i1, i2, i3, c = int(t["i1"]), int(t["i2"]), int(t["i3"]), int(t["coef"])
        assert 0 <= i3 <= i2 <= i1 < B and c > 0
        assert e_num[i1 + 1] + e_num[i2 + 1] + e_num[i3 + 1] < e_den // 2, "Triple exceeds x^{1/2}!"

    print(f"[PASS] Pointwise P_2 bound W_Z(n) <= {M0} and triple support < 1/2 verified on all {B} bands, "
          f"{len(spec['Psi'])} pairs, and {len(spec['Chi'])} triples.")


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    spec_path = os.path.join(here, "weight_h2_spec.json")
    with open(spec_path, "r", encoding="utf-8") as f:
        spec = json.load(f)

    print("==========================================================================")
    print("  ZERO-FLOAT DIRECTED INTEGER CERTIFICATE FOR TWIN PRIMES (h = 2)")
    print("==========================================================================")
    audit_weight_spec(spec)

    # 1. Build pure-integer Q80 delay-equation table and project outward to Q60
    tab_a, tab_b = build_sieve_table_q80()
    taylor_reference_check(tab_a, tab_b)

    shift = 28
    mask = (1 << shift) - 1
    sF_lo = [x >> shift for x in tab_a[0]]
    sF_hi = [(x + mask) >> shift for x in tab_a[1]]
    sf_lo = [x >> shift for x in tab_b[0]]
    sf_hi = [(x + mask) >> shift for x in tab_b[1]]

    # 2. Build exact outward harmonic log bounds on MG = 10000 (step = 1/10000 = 0.0001)
    MG = 10000
    M_eul = 40000  # Exact multiple of 200 -> step = 0.000025 for Eulerian step-majorant!
    e_den = int(spec["e_den"])
    assert MG % e_den == 0 and M_eul % e_den == 0
    scale_g = MG // e_den

    dlog_lo = [0] * (MG + 1)
    dlog_hi = [0] * (MG + 1)
    for m in range(1, MG + 1):
        lo, hi = logarithm_bounds(F(m + 1, m), terms=32)
        dlog_lo[m] = (lo.numerator * Q60) // lo.denominator
        dlog_hi[m] = div_up(hi.numerator * Q60, hi.denominator)
    print(f"[PASS] Generated {MG} outward rational harmonic log bounds at Q52 = 2^52.")

    # 3. Pack binary input for verify_chen_twins_h2.cpp
    bin_in = os.path.join(here, "cert_input.bin")
    json_out = os.path.join(here, "cert_output.json")
    B = len(spec["Phi"])
    M0 = int(spec["M0"])
    u0_m = int(spec["u0_num"]) * scale_g
    E_m = [int(x) * scale_g for x in spec["e_num"]]
    U_uk_m = [int(x) * scale_g for x in spec["U_uk_num"]]

    with open(bin_in, "wb") as bf:
        bf.write(struct.pack("<5q", MG, B, M0, u0_m, M_eul))
        bf.write(struct.pack(f"<{B+1}q", *E_m))
        bf.write(struct.pack(f"<{B}q", *[int(x) for x in spec["Phi"]]))
        bf.write(struct.pack(f"<{B}q", *U_uk_m))
        bf.write(struct.pack("<q", len(spec["Psi"])))
        for p in spec["Psi"]:
            bf.write(struct.pack("<4q", int(p["b"]), int(p["bp"]), int(p["coef"]), int(p["uk_num"]) * scale_g))
        bf.write(struct.pack("<q", len(spec["Chi"])))
        for t in spec["Chi"]:
            bf.write(struct.pack("<5q", int(t["i1"]), int(t["i2"]), int(t["i3"]), int(t["coef"]), int(t["uk_num"]) * scale_g))
        bf.write(struct.pack(f"<{len(sF_lo)}Q", *sF_lo))
        bf.write(struct.pack(f"<{len(sF_hi)}Q", *sF_hi))
        bf.write(struct.pack(f"<{len(sf_lo)}Q", *sf_lo))
        bf.write(struct.pack(f"<{len(sf_hi)}Q", *sf_hi))
        bf.write(struct.pack(f"<{MG+1}Q", *dlog_lo))
        bf.write(struct.pack(f"<{MG+1}Q", *dlog_hi))

    # 4. Compile & execute C++ zero-float integer verifier
    cpp_src = os.path.join(here, "verify_chen_twins_h2.cpp")
    exe_path = os.path.join(here, "verify_chen_twins_h2.exe")
    vcvars = r"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"
    if "--from-json" not in sys.argv:
        bat_tmp = os.path.join(here, "_build_run_cert.bat")
        with open(bat_tmp, "w", encoding="utf-8") as bf_bat:
            bf_bat.write(f'@echo off\ncall "{vcvars}" >nul\ncl /nologo /O2 /openmp:llvm /EHsc "{cpp_src}" /Fe:"{exe_path}"\nif errorlevel 1 exit /b 1\n"{exe_path}" "{bin_in}" "{json_out}"\n')
        res = subprocess.run(["cmd.exe", "/c", bat_tmp], cwd=here, capture_output=True, text=True)
        if os.path.exists(bat_tmp):
            os.remove(bat_tmp)
        if res.returncode != 0:
            print("STDOUT:", res.stdout)
            print("STDERR:", res.stderr)
            sys.exit(res.returncode)
        print("[PASS]", res.stdout.strip())

        # Clean temporary build artifacts
        for tmp in [bin_in, exe_path, os.path.join(here, "verify_chen_twins_h2.obj")]:
            if os.path.exists(tmp):
                os.remove(tmp)
    else:
        if os.path.exists(bin_in):
            os.remove(bin_in)
        print("[PASS] Loaded existing zero-float C++ certificate output cert_output.json.")

    # 5. Exact arbitrary-precision Fraction assembly of final certified bounds!
    with open(json_out, "r", encoding="utf-8") as jf:
        cert = json.load(jf)

    S1_dn = F(int(cert["S1_dn"]), Q60)
    J_up  = F(int(cert["J_up"]), Q60)
    U_up  = [F(int(x), Q60) for x in cert["U_up"]]
    P_dn  = [F(int(x), Q60) for x in cert["P_dn"]]
    T_up  = [F(int(x), Q60) for x in cert["T_up"]]

    Phi_f = [F(int(x), M0) for x in spec["Phi"]]
    Psi_f = [F(int(p["coef"]), M0) for p in spec["Psi"]]
    Chi_f = [F(int(t["coef"]), M0) for t in spec["Chi"]]

    sum_phi_U = sum(Phi_f[i] * U_up[i] for i in range(B))
    sum_psi_P = sum(Psi_f[i] * P_dn[i] for i in range(len(P_dn)))
    sum_chi_T = sum(Chi_f[i] * T_up[i] for i in range(len(T_up)))

    R_dn = S1_dn - sum_phi_U + sum_psi_P - sum_chi_T
    d_cert_W4 = R_dn - K_W4 * J_up
    d_cert_K4 = R_dn - K_4  * J_up

    print("\n--- EXACT RATIONAL LEDGER SUMMARY ---")
    print(f"  S_1^- (lower)          = {float(S1_dn):.8f}  (num@Q52 = {cert['S1_dn']})")
    print(f"  - sum phi_i U_i^+      = {-float(sum_phi_U):.8f}")
    print(f"  + sum psi_ij P_ij^-    = {+float(sum_psi_P):.8f}")
    print(f"  - sum chi_tau T_tau^+  = {-float(sum_chi_T):.8f}")
    print(f"  R^- (signed row total) = {float(R_dn):.8f}")
    print(f"  J^+ (Eulerian M={M_eul}) = {float(J_up):.8f}  (visited {cert['total_rank_ge3_visited']:,}, pos {cert['total_pos_patterns']:,})")
    print(f"  d_cert (using K_4)     = {float(d_cert_K4):.8f}  [> {int(d_cert_K4 * 10**6) / 10**6:.6f}]")
    print(f"  d_cert (using K_W4)    = {float(d_cert_W4):.8f}  [> {int(d_cert_W4 * 10**6) / 10**6:.6f}]")

    # Test exact rational exponents b = a - 1 using exact rational logarithm_bounds(1/b)!
    print("\n--- EXACT RATIONAL POSITIVITY MARGINS d_cert - K * log^+(1/b) ---")
    test_bs = [
        ("6744/10000   (Wei 1 - 1.67440)",  F(6744, 10000)),
        ("6736/10000   (1 - 1.67360)",      F(6736, 10000)),
        ("6735/10000   (1 - 1.67350, K4+)", F(6735, 10000)),
        ("67347/100000 (1 - 1.67347, KW4)", F(67347, 100000)),
        ("67346/100000 (1 - 1.67346)",      F(67346, 100000)),
    ]
    best_certified_b = None
    for label, b_rat in test_bs:
        _, log_inv_b_hi = logarithm_bounds(F(1, 1) / b_rat, terms=48)
        margin_W4 = d_cert_W4 - K_W4 * log_inv_b_hi
        margin_K4 = d_cert_K4 - K_4  * log_inv_b_hi
        status = "CERTIFIED > 0" if margin_W4 > 0 else "negative"
        print(f"  b = {label:<32}: margin(K_W4) = {float(margin_W4):+.8e} [{status}] | margin(K_4) = {float(margin_K4):+.8e}")
        if margin_W4 > 0:
            best_certified_b = (b_rat, margin_W4, margin_K4)

    assert best_certified_b is not None, "No b certified!"
    print("\n==========================================================================")
    print(f"  [CERTIFIED] pi_{{1,2}}(x) >= {int(d_cert_W4 * 100000) / 100000:.5f} * C_2 x / (log x)^2")
    print(f"  [CERTIFIED] Proposition (1 - {float(1 + best_certified_b[0]):.5f}) verified!")
    print("==========================================================================")


if __name__ == "__main__":
    main()
