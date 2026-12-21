#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
optimize_weight_h2.py
---------------------
Solves the exact linear program for the 16-band integer sieve weight W_Z(n)
centered around the fixed-residue h = 2 level kink t = 1/4, and exports the
exact rational/integer specification to weight_h2_spec.json for independent
zero-float verification by verify_chen_twins_h2.cpp and run_certificate.py.
"""

import json
import math
import os
import sys
import time
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

sys.stdout.reconfigure(encoding="utf-8")

EGAMMA = math.exp(0.5772156649015328606)
K_W4_NUM = 3929839217556685433665497
K_W4_DEN = 1 << 80
K_W4 = K_W4_NUM / K_W4_DEN


def build_sieve_interp(ds=0.0001, smax=16.0):
    grid = np.arange(0.0, smax + ds, ds)
    ap = np.ones_like(grid)
    am = np.zeros_like(grid)
    step1 = int(round(1.0 / ds))
    for k in range(2, int(smax)):
        idx = np.where((grid > k) & (grid <= k + 1 + 1e-12))[0]
        for i in idx:
            sl = grid[i - 1] - 1.0
            sr = grid[i] - 1.0
            am[i] = am[i - 1] + 0.5 * ds * (ap[i - 1 - step1] / sl + ap[i - step1] / sr)
            if k >= 3:
                ap[i] = ap[i - 1] + 0.5 * ds * (am[i - 1 - step1] / sl + am[i - step1] / sr)

    def ff_val(u):
        if u <= 0.0:
            return 1e9
        if u <= 3.0:
            return 2.0 * EGAMMA / u
        if u >= smax:
            return 1.0
        return 2.0 * EGAMMA * float(np.interp(u, grid, ap)) / u

    def fl_val(u):
        if u <= 2.0:
            return 0.0
        if u >= smax:
            return 1.0
        return 2.0 * EGAMMA * float(np.interp(u, grid, am)) / u

    return ff_val, fl_val


def c_cut(x, y):
    return x if x > y else 0.0


def th1(x):
    return min(0.5 * (x + 1.0), max(0.5, 1.0 - 1.5 * x))


def width0(t, u, v):
    return c_cut(min((5.0 - 3.0 * v) / 8.0, 1.0 - 2.0 * u), 0.5 * (1.0 + t))


def pascadi_cap(primes_desc):
    """Exact level exponent from Pascadi (arXiv:2505.00653v2, Theorem 5.4) + BV fallback 1/2."""
    t1 = primes_desc[0]
    if t1 >= 2.0 / 7.0:
        return 0.5
    if len(primes_desc) >= 3 and t1 <= 0.25:
        t2, t3 = primes_desc[1], primes_desc[2]
        v_cap = max(
            th1(t1), th1(t2), th1(t1 + t2), th1(t1 + t2 + t3),
            c_cut(th1(t2 + t3), 2.0 * t1 + t2 + t3),
            c_cut(th1(t1 + t3), t1 + 2.0 * t2 + t3),
            width0(t1, t2, t3), width0(t2, t1, t3),
        )
    else:
        v_cap = th1(t1)
    s = 0.0
    for pm in primes_desc:
        if s + 2.0 * pm >= v_cap:
            return 0.5
        s += pm
    return v_cap


def main():
    t0 = time.time()
    ff_val, fl_val = build_sieve_interp()

    # 16 active bands in [15/200, 57/200) = [0.075, 0.285), all integer multiples of 1/200!
    e_num = [15, 17, 19, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 50, 53, 55, 57]
    e_den = 200
    E = [x / e_den for x in e_num]
    B = len(E) - 1
    a0 = E[0]
    u0 = 9 / 200  # 0.045: (5 - 3*0.045)/(8*0.045) = 13.513888... < 16!

    n24, w24 = leggauss(24); u24 = 0.5 * (n24 + 1.0); w24 = 0.5 * w24
    n10, w10 = leggauss(10); u10 = 0.5 * (n10 + 1.0); w10 = 0.5 * w10
    n6,  w6  = leggauss(6);  u6  = 0.5 * (n6 + 1.0);  w6  = 0.5 * w6
    n4,  w4  = leggauss(4);  u4  = 0.5 * (n4 + 1.0);  w4  = 0.5 * w4

    # Root S1 = S(B, x^{a0}) via 3-step Buchstab from u0 = 9/200 = 0.045
    th_u0 = pascadi_cap([u0, u0, u0])
    term0 = fl_val((th_u0 - 0.0) / u0) / u0  # note at r=0: (5 - 3*u0)/8!
    th_r0 = (5.0 - 3.0 * u0) / 8.0
    term0 = fl_val(th_r0 / u0) / u0
    la, lb = math.log(u0), math.log(a0); span = lb - la
    i1 = i2 = i3 = 0.0
    for a in range(24):
        s1 = span * u24[a]; t1 = math.exp(la + s1); wa = w24[a] * span
        i1 += (1.0 / u0) * ff_val((pascadi_cap([t1, u0, u0]) - t1) / u0) * wa
        for b in range(24):
            s2 = s1 * u24[b]; t2 = math.exp(la + s2); wab = wa * w24[b] * s1
            i2 += (1.0 / u0) * fl_val((pascadi_cap([t1, t2, u0]) - t1 - t2) / u0) * wab
            for c in range(24):
                s3 = s2 * u24[c]; t3 = math.exp(la + s3); wabc = wab * w24[c] * s2
                v3 = pascadi_cap([t1, t2, t3])
                i3 += (ff_val((v3 - t1 - t2 - t3) / t3) / t3) * wabc
    S1 = (term0 - i1 + i2 - i3) / EGAMMA
    print(f"S1(a0={a0}, from u0={u0}) = {S1:.8f} ({time.time()-t0:.1f}s)")

    # Candidate rational sub-cutoffs uk = num / 200 (matching strict Lemma 3.2 cap_rig)
    uk_cands = [(0, a0), (13, 13 / 200), (11, 11 / 200), (9, 9 / 200), (5, 5 / 200)]

    # 1. Single-mark rows U_b: choose ONE fixed rational sub-cutoff uk_num per band b!
    U = np.zeros(B)
    U_uk = []
    for b in range(B):
        la, lb = math.log(E[b]), math.log(E[b + 1]); sp = lb - la
        best_tot = 1e18
        best_num = 15
        for uk_num, uk in uk_cands:
            if uk_num != 0 and E[b + 1] + 2.0 * a0 >= 0.494:
                continue
            acc = 0.0
            valid = True
            for i in range(10):
                t1 = math.exp(la + sp * u10[i])
                if uk_num == 0:
                    v0 = pascadi_cap(sorted([t1, a0, a0], reverse=True))
                    l0 = v0 - t1
                    w0 = a0 if (l0 >= 2.0 * a0) else l0 / 2.0
                    acc += ((ff_val(l0 / w0) / w0) / EGAMMA) * sp * w10[i]
                else:
                    vs = pascadi_cap(sorted([t1, uk, uk], reverse=True))
                    if vs - t1 <= 2.0 * uk:
                        valid = False; break
                    vb = (ff_val((vs - t1) / uk) / uk) / EGAMMA
                    l2a, l2b = math.log(uk), math.log(a0); sp2 = l2b - l2a
                    sub1 = add2 = 0.0
                    for j in range(6):
                        s2 = sp2 * u6[j]; t2 = math.exp(l2a + s2); wj = w6[j] * sp2
                        v12 = pascadi_cap(sorted([t1, t2, uk], reverse=True))
                        if v12 - t1 - t2 > 2.0 * uk:
                            sub1 += ((fl_val((v12 - t1 - t2) / uk) / uk) / EGAMMA) * wj
                        for m in range(6):
                            s3 = s2 * u6[m]; t3 = math.exp(l2a + s3); wjm = wj * w6[m] * s2
                            v123 = pascadi_cap(sorted([t1, t2, t3], reverse=True))
                            l3 = v123 - t1 - t2 - t3
                            w3 = t3 if (l3 >= 2.0 * t3) else l3 / 2.0
                            add2 += ((ff_val(l3 / w3) / w3) / EGAMMA) * wjm
                    acc += (vb - sub1 + add2) * sp * w10[i]
            if valid and acc < best_tot:
                best_tot = acc
                best_num = 15 if uk_num == 0 else uk_num
        U[b] = best_tot
        U_uk.append(best_num)

    # 2. Pair-mark rows P_{b, bp}: choose ONE fixed rational sub-cutoff uk_num per pair (b, bp)!
    P_list = []; P_val = []; P_uk = []
    for b in range(B):
        for bp in range(b + 1):
            if E[b] + 2.0 * E[bp] >= 0.625:
                continue
            l1a, l1b = math.log(E[b]), math.log(E[b + 1]); sp1 = l1b - l1a
            l2a, l2b = math.log(E[bp]), math.log(E[bp + 1]); sp2 = l2b - l2a
            sym2 = 0.5 if b == bp else 1.0
            best_tot = 0.0
            best_num = 15
            for uk_num, uk in uk_cands:
                if uk_num != 0 and E[b + 1] + E[bp + 1] + a0 >= 0.494:
                    continue
                acc = 0.0
                valid = True
                for i1 in range(6):
                    t1 = math.exp(l1a + sp1 * u6[i1]); wi1 = w6[i1] * sp1
                    for i2 in range(6):
                        t2 = math.exp(l2a + sp2 * u6[i2]); wij = sym2 * wi1 * w6[i2] * sp2
                        if uk_num == 0:
                            v0 = pascadi_cap(sorted([t1, t2, a0], reverse=True))
                            val = (fl_val((v0 - t1 - t2) / a0) / a0) / EGAMMA if (v0 - t1 - t2 > 2.0 * a0) else 0.0
                            acc += val * wij
                        else:
                            vs = pascadi_cap(sorted([t1, t2, uk], reverse=True))
                            if vs - t1 - t2 <= 2.0 * uk:
                                valid = False; break
                            vb = (fl_val((vs - t1 - t2) / uk) / uk) / EGAMMA
                            l3a, l3b = math.log(uk), math.log(a0); sp3 = l3b - l3a
                            sub2 = 0.0
                            for m in range(6):
                                s3 = sp3 * u6[m]; t3 = math.exp(l3a + s3); wm = w6[m] * sp3
                                v3 = pascadi_cap(sorted([t1, t2, t3], reverse=True))
                                l3 = v3 - t1 - t2 - t3; w3 = t3 if (l3 >= 2.0 * t3) else l3 / 2.0
                                val3 = (ff_val(l3 / w3) / w3) / EGAMMA
                                v3u = pascadi_cap(sorted([t1, t2, t3, uk], reverse=True))
                                if v3u - t1 - t2 - t3 > 2.0 * uk:
                                    v3b = (ff_val((v3u - t1 - t2 - t3) / uk) / uk) / EGAMMA
                                    gain4 = 0.0
                                    for r in range(4):
                                        t4 = math.exp(l3a + s3 * u4[r]); wr = s3 * w4[r]
                                        v4 = pascadi_cap(sorted([t1, t2, t3, t4], reverse=True))
                                        l4 = v4 - t1 - t2 - t3 - t4
                                        if l4 > 2.0 * t4:
                                            gain4 += ((fl_val(l4 / t4) / t4) / EGAMMA) * wr
                                    if v3b - gain4 < val3:
                                        val3 = v3b - gain4
                                sub2 += val3 * wm
                            acc += max(0.0, vb - sub2) * wij
                    if not valid:
                        break
                if valid and acc > best_tot:
                    best_tot = acc
                    best_num = 15 if uk_num == 0 else uk_num
            if best_tot > 1e-6:
                P_list.append((b, bp)); P_val.append(best_tot); P_uk.append(best_num)

    # 3. Triple-mark rows T_{i1, i2, i3} with E[i1+1] + E[i2+1] + E[i3+1] <= 0.485 (< 97/200)
    T_list = []; T_val = []; T_uk = []
    for i1 in range(B):
        for i2 in range(i1 + 1):
            for i3 in range(i2 + 1):
                if E[i1 + 1] + E[i2 + 1] + E[i3 + 1] > 0.485 + 1e-12:
                    continue
                la1, lb1 = math.log(E[i1]), math.log(E[i1 + 1]); s_1 = lb1 - la1
                la2, lb2 = math.log(E[i2]), math.log(E[i2 + 1]); s_2 = lb2 - la2
                la3, lb3 = math.log(E[i3]), math.log(E[i3 + 1]); s_3 = lb3 - la3
                sym3 = (1.0 / 6.0) if (i1 == i2 == i3) else (0.5 if (i1 == i2 or i2 == i3) else 1.0)
                best_tot = 1e18
                best_num = 15
                for uk_num, uk in [(0, a0), (11, 11 / 200), (9, 9 / 200)]:
                    if uk_num != 0 and E[i1 + 1] + E[i2 + 1] + E[i3 + 1] + a0 >= 0.492:
                        continue
                    tot_t = 0.0
                    valid = True
                    for a in range(4):
                        t1 = math.exp(la1 + s_1 * u4[a])
                        for b in range(4):
                            t2 = math.exp(la2 + s_2 * u4[b])
                            for c in range(4):
                                t3 = math.exp(la3 + s_3 * u4[c])
                                if uk_num == 0:
                                    v0 = pascadi_cap(sorted([t1, t2, t3, a0], reverse=True))
                                    l0 = v0 - t1 - t2 - t3
                                    w0 = a0 if (l0 >= 2.0 * a0) else l0 / 2.0
                                    bt = (ff_val(l0 / w0) / w0) / EGAMMA
                                else:
                                    vu = pascadi_cap(sorted([t1, t2, t3, uk], reverse=True))
                                    lu = vu - t1 - t2 - t3
                                    if lu <= 2.0 * uk:
                                        valid = False; break
                                    vbu = (ff_val(lu / uk) / uk) / EGAMMA
                                    l4a, l4b = math.log(uk), math.log(a0); sp4 = l4b - l4a
                                    sub4 = 0.0
                                    for r in range(4):
                                        t4 = math.exp(l4a + sp4 * u4[r]); wr = sp4 * w4[r]
                                        v4 = pascadi_cap(sorted([t1, t2, t3, t4, uk], reverse=True))
                                        l4 = v4 - t1 - t2 - t3 - t4
                                        if l4 > 2.0 * t4:
                                            sub4 += ((fl_val(l4 / t4) / t4) / EGAMMA) * wr
                                    bt = vbu - sub4
                                tot_t += sym3 * bt * (s_1 * w4[a]) * (s_2 * w4[b]) * (s_3 * w4[c])
                            if not valid: break
                        if not valid: break
                    if valid and tot_t < best_tot:
                        best_tot = tot_t
                        best_num = 15 if uk_num == 0 else uk_num
                T_list.append((i1, i2, i3)); T_val.append(best_tot); T_uk.append(best_num)

    # 4. Precompute D_P(1) on M_lp = 1000 for LP optimization
    E_all = E + [1.0]; M_lp = 1000; dx_lp = 1.0 / M_lp; xs_lp = np.arange(M_lp + 1) * dx_lp
    D_cache = {}
    for i in range(B + 1):
        p = [0] * (B + 1); p[i] = 1; p = tuple(p)
        arr = np.zeros(M_lp + 1)
        lo_m = int(round(E_all[i] * M_lp)); hi_m = int(round(E_all[i + 1] * M_lp))
        for m in range(lo_m, hi_m + 1):
            if m == 0: continue
            arr[m] = (0.5 if (m == lo_m or m == hi_m) else 1.0) / (m * dx_lp)
        D_cache[p] = arr

    cur_level = list(D_cache.keys()); all_rank_ge3 = []
    for rank in range(2, int(1.0 / a0) + 2):
        next_dict = {}
        for p in cur_level:
            min_idx = max(i for i in range(B + 1) if p[i] > 0)
            s_min = sum(p[i] * E_all[i] for i in range(B + 1))
            for j in range(min_idx, B + 1):
                if s_min + E_all[j] >= 1.0 - 1e-12:
                    continue
                q = list(p); q[j] += 1; q = tuple(q)
                if q in next_dict:
                    continue
                rhs = np.zeros(M_lp + 1)
                for i in range(B + 1):
                    if q[i] == 0: continue
                    qm = list(q); qm[i] -= 1; qm = tuple(qm)
                    prev = D_cache[qm]
                    csum = np.zeros(M_lp + 1)
                    csum[1:] = np.cumsum(0.5 * (prev[:-1] + prev[1:]) * dx_lp)
                    lo_m = int(round(E_all[i] * M_lp)); hi_m = int(round(E_all[i + 1] * M_lp))
                    m_idx = np.arange(1, M_lp + 1)
                    rhs[1:] += csum[np.maximum(0, m_idx - lo_m)] - csum[np.maximum(0, m_idx - hi_m)]
                arr = np.zeros(M_lp + 1); arr[1:] = rhs[1:] / xs_lp[1:]
                next_dict[q] = arr
                s_max = sum(q[i] * E_all[i + 1] for i in range(B + 1))
                if rank >= 3 and (arr[M_lp] > 1e-13 or s_max >= 1.0 - 1e-12):
                    all_rank_ge3.append((q, float(arr[M_lp])))
        D_cache.update(next_dict); cur_level = list(next_dict.keys())

    NP = len(P_list); NT = len(T_list); NR = len(all_rank_ge3)
    print(f"LP problem size: {B} U, {NP} P, {NT} T, {NR} rank>=3 patterns ({time.time()-t0:.1f}s)")

    n_vars = B + NP + NT + NR
    c_obj = np.zeros(n_vars)
    c_obj[:B] = U
    c_obj[B:B + NP] = -np.array(P_val)
    c_obj[B + NP:B + NP + NT] = np.array(T_val)
    c_obj[B + NP + NT:] = K_W4 * np.array([max(dp, 1e-11) for _, dp in all_rank_ge3])

    A_ub = lil_matrix((NP + NR, n_vars), dtype=np.float64)
    b_ub = np.zeros(NP + NR, dtype=np.float64)
    for idx_p, (b, bp) in enumerate(P_list):
        A_ub[idx_p, B + idx_p] = 1.0
        if b == bp:
            A_ub[idx_p, b] = -2.0
        else:
            A_ub[idx_p, b] = -1.0; A_ub[idx_p, bp] = -1.0

    def c2(n): return n * (n - 1) // 2
    def c3(n): return n * (n - 1) * (n - 2) // 6

    for idx_r, (q, _) in enumerate(all_rank_ge3):
        row = NP + idx_r
        for b in range(B):
            if q[b]: A_ub[row, b] = -q[b]
        for idx_p, (b, bp) in enumerate(P_list):
            mp = c2(q[b]) if b == bp else q[b] * q[bp]
            if mp: A_ub[row, B + idx_p] = mp
        for idx_t, (i1, i2, i3) in enumerate(T_list):
            mt = c3(q[i1]) if i1 == i2 == i3 else (c2(q[i1]) * q[i3] if i1 == i2 else (q[i1] * c2(q[i2]) if i2 == i3 else q[i1] * q[i2] * q[i3]))
            if mt: A_ub[row, B + NP + idx_t] = -mt
        A_ub[row, B + NP + NT + idx_r] = -1.0
        b_ub[row] = -1.0

    bnds = [(0, 2.0)] * (B + NP + NT) + [(0, None)] * NR
    res = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, bounds=bnds, method="highs")
    d_lp = S1 - res.fun
    print(f"Continuous LP optimum: d = {d_lp:.6f}, alpha* = {1.0 + math.exp(-d_lp/K_W4):.6f} ({time.time()-t0:.1f}s)")

    # Polish integer rounding over M0 = 840:
    # Step A: round Phi_int and Psi_int over M0 = 840
    M0 = 840
    Phi_int = [int(math.floor(x * M0 + 0.5)) for x in res.x[:B]]
    Psi_int = []
    for idx_p, (b, bp) in enumerate(P_list):
        cap = 2 * Phi_int[b] if b == bp else (Phi_int[b] + Phi_int[bp])
        Psi_int.append(min(cap, int(math.floor(res.x[B + idx_p] * M0 + 0.5))))

    # Step B: re-solve LP for Chi with Phi = Phi_int/M0 and Psi = Psi_int/M0 fixed!
    bnds_polish = (
        [(Phi_int[b] / M0, Phi_int[b] / M0) for b in range(B)]
        + [(Psi_int[idx_p] / M0, Psi_int[idx_p] / M0) for idx_p in range(NP)]
        + [(0, 2.0)] * NT
        + [(0, None)] * NR
    )
    res_p = linprog(c_obj, A_ub=A_ub.tocsc(), b_ub=b_ub, bounds=bnds_polish, method="highs")
    Chi_int = [int(math.floor(x * M0 + 0.5)) for x in res_p.x[B + NP:B + NP + NT]]

    # Evaluate integer weight on M_lp = 1000
    pos_cnt = 0
    j_lp = 0.0
    for q, dp in all_rank_ge3:
        w = M0
        for b in range(B): w -= Phi_int[b] * q[b]
        for idx_p, (b, bp) in enumerate(P_list):
            if Psi_int[idx_p]: w += Psi_int[idx_p] * (c2(q[b]) if b == bp else q[b] * q[bp])
        for idx_t, (i1, i2, i3) in enumerate(T_list):
            if Chi_int[idx_t]:
                mt = c3(q[i1]) if i1 == i2 == i3 else (c2(q[i1]) * q[i3] if i1 == i2 else (q[i1] * c2(q[i2]) if i2 == i3 else q[i1] * q[i2] * q[i3]))
                w -= Chi_int[idx_t] * mt
        if w > 0:
            pos_cnt += 1
            j_lp += (w / M0) * dp

    r_int = S1 - np.dot(np.array(Phi_int) / M0, U) + np.dot(np.array(Psi_int) / M0, P_val) - np.dot(np.array(Chi_int) / M0, T_val)
    d_int = r_int - K_W4 * j_lp
    print(f"Polished Integer Weight (M0={M0}): d_est = {d_int:.6f}, alpha*_est = {1.0 + math.exp(-d_int/K_W4):.6f}, pos_patterns = {pos_cnt}/{NR}")
    print("Phi_int =", Phi_int)

    # Export only nonzero Psi and Chi entries!
    spec = {
        "M0": M0,
        "e_den": e_den,
        "e_num": e_num,
        "u0_num": 9,
        "Phi": Phi_int,
        "U_uk_num": U_uk,
        "Psi": [
            {"b": P_list[i][0], "bp": P_list[i][1], "coef": Psi_int[i], "uk_num": P_uk[i]}
            for i in range(NP) if Psi_int[i] > 0
        ],
        "Chi": [
            {"i1": T_list[i][0], "i2": T_list[i][1], "i3": T_list[i][2], "coef": Chi_int[i], "uk_num": T_uk[i]}
            for i in range(NT) if Chi_int[i] > 0
        ],
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "weight_h2_spec.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(spec, f, indent=2)
    print(f"Exported {len(spec['Phi'])} singles, {len(spec['Psi'])} pairs, {len(spec['Chi'])} triples to {out_path}")


if __name__ == "__main__":
    main()
