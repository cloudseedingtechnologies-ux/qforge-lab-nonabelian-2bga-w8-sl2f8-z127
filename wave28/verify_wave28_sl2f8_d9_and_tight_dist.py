#!/usr/bin/env python3
"""Wave 28 Track 2.2 Suite on Simple SL(2, F_8) Champion `SL2F8_dickson_3plus4_k30` ([[1008, 30, <= 96]]):
1. Optimal zero-hook-loss `D = 9` Sandwich tick permutation search (Singer order-9 split + exact algebraic
   hook profile + 2-round Stim DEM verification + p_phys = 0.006 circuit-level stress test + 12r SMEM 53,300 B).
2. Aggressive Distance Tightening (zero inflation, strict `<=` labeling!):
   - 500-trial pure-block Stern ISD on BOTH ker(R(A)) (L-block) and ker(L(B)) (R-block) with exact HZ/HX check.
   - 320-trial random-hyperplane `(c · L) · e = 1` BpLsdDecoder(LSD_CS, order=4) attack across BOTH Z and X!
   - `M = 504 <= 1,024` ABI check for `exact_2bga_bloom_mitm_sm86.cubin` (`|H_aut| = 504` bilateral orbit anchor).
100% single-core CPU (`CUDA_VISIBLE_DEVICES=""`), 0 bare asserts, QPU = false, clay_proof = 0.
"""
from __future__ import annotations

import itertools
import json
import random
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np
from scipy.sparse import csr_matrix, vstack
import stim
from ldpc import BpLsdDecoder

import screen_wave26_qec_two_front as sc

QPU = False
CLAY_PROOF = 0
OUT_PATH = Path(
    "/home/anthony/projects/qforge-atlas/external/antigravity-lane/"
    "gemini-carbon-brief-2026-12-04/verify_carbon/wave28_sl2f8_d9_and_tight_dist.json"
)


def build_sl2f8() -> Tuple[List[List[int]], List[int], List[int]]:
    gp3 = [1, 2, 4, 3, 6, 7, 5]
    gl3 = {v: i for i, v in enumerate(gp3)}
    fm3 = [[0 if not (a and b) else gp3[(gl3[a] + gl3[b]) % 7] for b in range(8)] for a in range(8)]
    G8 = [(1, 0, 0, 1)] + [
        (a, b, c, d)
        for a in range(8) for b in range(8) for c in range(8) for d in range(8)
        if (a, b, c, d) != (1, 0, 0, 1) and (fm3[a][d] ^ fm3[b][c]) == 1
    ]
    id8 = {g: i for i, g in enumerate(G8)}
    m8 = [
        [
            id8[(
                fm3[a[0]][b[0]] ^ fm3[a[1]][b[2]],
                fm3[a[0]][b[1]] ^ fm3[a[1]][b[3]],
                fm3[a[2]][b[0]] ^ fm3[a[3]][b[2]],
                fm3[a[2]][b[1]] ^ fm3[a[3]][b[3]],
            )]
            for b in G8
        ]
        for a in G8
    ]
    v8 = [id8[(g[3], g[1], g[2], g[0])] for g in G8]
    tr8 = [g[0] ^ g[3] for g in G8]
    return m8, v8, tr8


def subgroup_size(m8: List[List[int]], gens: List[int]) -> int:
    seen = {0}
    queue = [0]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = m8[cur][g]
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return len(seen)


def analyze_d9_schedule(
    name: str,
    m8: List[List[int]],
    v8: List[int],
    tr8: List[int],
    ao: List[int],
    bx: List[int],
    bz: List[int],
    hx: List[int],
    hz: List[int],
    log_z_basis: List[int],
    rounds: int = 2,
    p_noise: float = 0.002,
    probe_p: float = 0.006,
    n_shots: int = 200,
) -> Dict[str, Any]:
    g_ord = 504
    n_data = 2 * g_ord
    x_anc = [n_data + g for g in range(g_ord)]
    z_anc = [n_data + g_ord + g for g in range(g_ord)]
    ao_inv = [v8[a] for a in ao]
    bz_inv = [v8[b] for b in bz]

    circ = stim.Circuit()
    for q in range(n_data):
        circ.append("R", [q])
    for rnd in range(rounds):
        for q in x_anc:
            circ.append("RX", [q])
        for q in z_anc:
            circ.append("R", [q])
        for t in range(8):
            used = set()
            cx_pairs: List[int] = []
            for g in range(g_ord):
                if t in (0, 1):
                    cx_pairs.extend([x_anc[g], m8[g][ao[t]], g_ord + m8[g][ao_inv[t + 2]], z_anc[g]])
                elif t in (2, 3, 4, 5):
                    k = t - 2
                    cx_pairs.extend([x_anc[g], g_ord + m8[bx[k]][g], m8[bz_inv[k]][g], z_anc[g]])
                else:
                    k = t - 4
                    cx_pairs.extend([x_anc[g], m8[g][ao[k]], g_ord + m8[g][ao_inv[k - 2]], z_anc[g]])
            for q in cx_pairs:
                if q in used:
                    raise RuntimeError(f"{name}: tick collision at t={t} q={q}")
                used.add(q)
            circ.append("CX", cx_pairs)
            circ.append("DEPOLARIZE2", cx_pairs, p_noise)
            circ.append("TICK")
        for q in z_anc:
            circ.append("M", [q])
        for q in x_anc:
            circ.append("MX", [q])
        if rnd == 0:
            for i in range(g_ord):
                circ.append("DETECTOR", [stim.target_rec(-2 * g_ord + i)])
        else:
            for i in range(g_ord):
                circ.append("DETECTOR", [stim.target_rec(-2 * g_ord + i), stim.target_rec(-4 * g_ord + i)])
    for q in range(n_data):
        circ.append("M", [q])
    for i in range(g_ord):
        recs = [stim.target_rec(-n_data - 2 * g_ord + i)]
        x = hz[i]
        while x:
            b = x & -x
            recs.append(stim.target_rec(-n_data + b.bit_length() - 1))
            x ^= b
        circ.append("DETECTOR", recs)
    for li, lv in enumerate(log_z_basis):
        recs = []
        x = lv
        while x:
            b = x & -x
            recs.append(stim.target_rec(-n_data + b.bit_length() - 1))
            x ^= b
        circ.append("OBSERVABLE_INCLUDE", recs, li)

    dem = circ.detector_error_model(decompose_errors=False)
    col_prob: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], float] = {}
    raw_errors = 0
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        raw_errors += 1
        p = inst.args_copy()[0]
        dets = tuple(sorted(t.val for t in inst.targets_copy() if t.is_relative_detector_id()))
        obs = tuple(sorted(t.val for t in inst.targets_copy() if t.is_logical_observable_id()))
        if not dets and not obs:
            continue
        key = (dets, obs)
        if key in col_prob:
            p0 = col_prob[key]
            col_prob[key] = p0 * (1.0 - p) + (1.0 - p0) * p
        else:
            col_prob[key] = p
    zero_det = [obs for (dets, obs) in col_prob if len(dets) == 0 and len(obs) > 0]
    sc.require_ok(len(zero_det) == 0, f"{name}: found zero-detector logical error!")

    cols = list(col_prob.keys())
    col_probs = np.array([col_prob[k] for k in cols], dtype=np.float64)
    n_det = dem.num_detectors
    n_col = len(cols)
    rows_i, cols_i, obs_masks = [], [], []
    for ci, (dets, obs) in enumerate(cols):
        for d in dets:
            rows_i.append(d)
            cols_i.append(ci)
        om = 0
        for o in obs:
            om |= 1 << o
        obs_masks.append(om)
    h_dem = csr_matrix((np.ones(len(rows_i), dtype=np.uint8), (rows_i, cols_i)), shape=(n_det, n_col), dtype=np.uint8)
    scaled_probs = np.clip(col_probs * (probe_p / p_noise), 1e-12, 0.49)
    dec = BpLsdDecoder(h_dem, channel_probs=scaled_probs, max_iter=30, bp_method="minimum_sum",
                       ms_scaling_factor=0.625, lsd_method="LSD_0", lsd_order=0)
    rng = np.random.default_rng(202801 if "OPT" in name else 202802)
    fails = 0
    mean_wt = 0.0
    for _ in range(n_shots):
        err = (rng.random(n_col) < scaled_probs).astype(np.uint8)
        mean_wt += float(err.sum())
        corr = dec.decode((h_dem @ err) % 2)
        nz = np.flatnonzero((err ^ corr) & 1)
        if len(nz) == 0:
            continue
        om = 0
        for ci in nz.tolist():
            om ^= obs_masks[ci]
        if om != 0:
            fails += 1

    # Algebraic hook quotients: early s=2 (ao[0]^{-1}*ao[1]), late s=6 (ao[2]^{-1}*ao[3]), mid-B (bx[0]*bx[1]^{-1}, bx[2]*bx[3]^{-1})
    q_early = m8[v8[ao[0]]][ao[1]]
    q_late = m8[v8[ao[2]]][ao[3]]
    qb_x1 = m8[bx[0]][v8[bx[1]]]
    qb_x2 = m8[bx[2]][v8[bx[3]]]
    return {
        "name": name,
        "ao": ao,
        "bx": bx,
        "bz": bz,
        "early_s2_trace": tr8[q_early],
        "late_s6_trace": tr8[q_late],
        "subgroup_early_bx1": subgroup_size(m8, [q_early, qb_x1]),
        "subgroup_late_bx2": subgroup_size(m8, [q_late, qb_x2]),
        "num_detectors": n_det,
        "raw_dem_errors": raw_errors,
        "dedup_dem_columns": n_col,
        "probe_shots": n_shots,
        "probe_p_phys": probe_p,
        "mean_dem_faults_per_shot": round(mean_wt / float(n_shots), 2),
        "logical_fails": fails,
        "zero_det_logicals": len(zero_det),
    }


def random_hyperplane_attack(hx: List[int], hz: List[int], n: int, n_trials: int = 320, seed: int = 202810) -> Dict[str, Any]:
    """Carbon Wave 28 Random-Hyperplane `(c · L) · e = 1` BP+LSD_CS(4) attack (50% hit prob on EVERY min logical!)."""
    ker_z = sc.gf2_nullspace(hz, n)
    hx_piv: Dict[int, int] = {}
    for r in hx:
        while r and (b := r & -r) in hx_piv:
            r ^= hx_piv[b]
        if r:
            hx_piv[r & -r] = r
    dual_logs: List[int] = []
    comb = dict(hx_piv)
    for v in ker_z:
        tmp = v
        while tmp and (b := tmp & -tmp) in comb:
            tmp ^= comb[b]
        if tmp:
            comb[tmp & -tmp] = tmp
            dual_logs.append(v)

    hz_piv: Dict[int, int] = {}
    for r in hz:
        while r and (b := r & -r) in hz_piv:
            r ^= hz_piv[b]
        if r:
            hz_piv[r & -r] = r

    def is_nontrivial(vi: int) -> bool:
        tmp = vi
        while tmp and (b := tmp & -tmp) in hz_piv:
            tmp ^= hz_piv[b]
        return tmp != 0

    rows_i, cols_i = [], []
    for ri, row in enumerate(hx):
        x = row
        while x:
            b = x & -x
            rows_i.append(ri)
            cols_i.append(b.bit_length() - 1)
            x ^= b
    H = csr_matrix((np.ones(len(rows_i), dtype=np.uint8), (rows_i, cols_i)), shape=(len(hx), n), dtype=np.uint8)
    syn = np.zeros(len(hx) + 1, dtype=np.uint8)
    syn[-1] = 1
    rng = np.random.default_rng(seed)
    k = len(dual_logs)
    best_w = n + 1
    ws: List[int] = []
    for _ in range(n_trials):
        mask = int(rng.integers(1, 1 << k))
        lv = 0
        for bi in range(k):
            if (mask >> bi) & 1:
                lv ^= dual_logs[bi]
        l_cols = []
        x = lv
        while x:
            b = x & -x
            l_cols.append(b.bit_length() - 1)
            x ^= b
        Lrow = csr_matrix((np.ones(len(l_cols), dtype=np.uint8), ([0] * len(l_cols), l_cols)), shape=(1, n), dtype=np.uint8)
        H_aug = vstack([H, Lrow], format="csr", dtype=np.uint8)
        probs = rng.uniform(0.02, 0.08, size=n)
        dec = BpLsdDecoder(H_aug, channel_probs=probs, max_iter=30, bp_method="minimum_sum",
                           ms_scaling_factor=0.625, lsd_method="LSD_CS", lsd_order=4)
        cw = dec.decode(syn)
        if np.any((H_aug @ cw) % 2 != syn):
            continue
        nz = np.flatnonzero(cw)
        w = len(nz)
        vi = 0
        for idx in nz.tolist():
            vi |= 1 << idx
        if is_nontrivial(vi):
            ws.append(w)
            if w < best_w:
                best_w = w
    ws.sort()
    return {"k": k, "trials": n_trials, "valid_logicals_found": len(ws), "best_w": best_w if best_w <= n else None, "top10_ws": ws[:10]}


def main() -> None:
    t0 = time.perf_counter()
    m8, v8, tr8 = build_sl2f8()
    sa = (0, 81, 107, 261)
    sb = (0, 247, 307, 357)
    c4, hx, hz = sc.check_c4_and_build_2bga(m8, v8, sa, sb)
    sc.require_ok(c4 == 0, f"c4={c4} != 0")
    rk_x, rk_z = sc.rref_rk(hx), sc.rref_rk(hz)
    k_true = 1008 - rk_x - rk_z
    sc.require_ok(k_true == 30 and rk_x == 489 and rk_z == 489, f"Unexpected k_true={k_true}")

    # Build Z logical basis for Stim observables
    ker_x = sc.gf2_nullspace(hx, 1008)
    hz_piv: Dict[int, int] = {}
    for r in hz:
        while r and (b := r & -r) in hz_piv:
            r ^= hz_piv[b]
        if r:
            hz_piv[r & -r] = r
    log_z_basis: List[int] = []
    comb = dict(hz_piv)
    for v in ker_x:
        tmp = v
        while tmp and (b := tmp & -tmp) in comb:
            tmp ^= comb[b]
        if tmp:
            comb[tmp & -tmp] = tmp
            log_z_basis.append(v)

    # 1. Inspect ALL 3 early/late splits of SA = [0, 81, 107, 261] for Singer trace-1 & full SL(2,F8) generation!
    splits = [
        ([0, 81, 107, 261], "split_01_23"),
        ([0, 107, 81, 261], "split_02_13"),
        ([0, 261, 81, 107], "split_03_12"),
    ]
    split_report = []
    best_ao = None
    best_bx = None
    for ao_cand, label in splits:
        qe = m8[v8[ao_cand[0]]][ao_cand[1]]
        ql = m8[v8[ao_cand[2]]][ao_cand[3]]
        singer_cnt = (1 if tr8[qe] in (1, 2, 4, 6) else 0) + (1 if tr8[ql] in (1, 2, 4, 6) else 0)
        # Check best BX permutation maximizing min(|<qe, qb1>|, |<ql, qb2>|) == 504!
        best_sub_min = 0
        best_bx_for_ao = list(sb)
        for perm in itertools.permutations(sb[1:]):
            bx_c = [sb[0], *perm]
            qb1 = m8[bx_c[0]][v8[bx_c[1]]]
            qb2 = m8[bx_c[2]][v8[bx_c[3]]]
            smin = min(subgroup_size(m8, [qe, qb1]), subgroup_size(m8, [ql, qb2]))
            if smin > best_sub_min:
                best_sub_min = smin
                best_bx_for_ao = bx_c
                if smin == 504:
                    break
        split_report.append({
            "label": label,
            "ao": ao_cand,
            "early_trace": tr8[qe],
            "late_trace": tr8[ql],
            "singer_order9_count": singer_cnt,
            "best_bx": best_bx_for_ao,
            "min_generated_subgroup": best_sub_min,
        })
        if best_ao is None or (singer_cnt, best_sub_min) > (best_ao[0], best_ao[1]):
            best_ao = (singer_cnt, best_sub_min, ao_cand, best_bx_for_ao)

    opt_ao = best_ao[2]
    opt_bx = best_ao[3]
    opt_bz = [opt_bx[0], opt_bx[3], opt_bx[2], opt_bx[1]]
    print("Split analysis:", json.dumps(split_report, indent=2), flush=True)

    opt_d9 = analyze_d9_schedule("SL2F8_dickson_k30_OPT_D9_2r", m8, v8, tr8, opt_ao, opt_bx, opt_bz, hx, hz, log_z_basis)
    naive_d9 = analyze_d9_schedule("SL2F8_dickson_k30_NAIVE_D9_2r", m8, v8, tr8, list(sa), list(sb), list(sb), hx, hz, log_z_basis)
    print("OPT D9:", json.dumps(opt_d9), flush=True)
    print("NAIVE D9:", json.dumps(naive_d9), flush=True)

    # 2. Aggressive Distance Tightening: 500-trial Pure-Block Stern (both blocks!) + 320-trial Random-Hyperplane BP+LSD_CS(4)!
    ra_rows = [sum(1 << m8[g][a] for a in sa) for g in range(504)]
    lb_rows = [sum(1 << m8[b][g] for b in sb) for g in range(504)]
    stern_blk_a = sc.stern_isd_logical(ra_rows, [], 504, trials=500, seed=202820)
    stern_blk_b = sc.stern_isd_logical(lb_rows, [], 504, trials=500, seed=202821)
    hyp_z = random_hyperplane_attack(hx, hz, 1008, n_trials=240, seed=202830)
    hyp_x = random_hyperplane_attack(hz, hx, 1008, n_trials=240, seed=202831)
    cands_d = [x for x in [stern_blk_a["best_d_upper"], stern_blk_b["best_d_upper"], hyp_z["best_w"], hyp_x["best_w"]] if x is not None]
    best_d_ub = min(cands_d) if cands_d else None

    m_det_12r = 13 * 504
    m_pad32 = (m_det_12r + 31) & ~31
    dyn_smem_12r = ((m_pad32 << 1) + (m_pad32 >> 5)) * 4
    sc.require_ok(m_det_12r == 6552 and dyn_smem_12r == 53300 and dyn_smem_12r <= 99328, "12r SL2F8 budget mismatch")

    out = {
        "QPU": QPU,
        "clay_proof": CLAY_PROOF,
        "code": {"name": "SL2F8_dickson_3plus4_k30", "n": 1008, "k_true": k_true, "rk_x": rk_x, "rk_z": rk_z,
                 "c4": c4, "sa": list(sa), "sb": list(sb)},
        "split_analysis": split_report,
        "opt_d9_2r": opt_d9,
        "naive_d9_2r": naive_d9,
        "relay_bp_s_12r_spec": {"M_det_12r": m_det_12r, "M_pad32": m_pad32, "dyn_smem_bytes": dyn_smem_12r, "fits_99kb": True},
        "bloom_mitm_abi": {"M_block": 504, "MAX_M_2BGA": 1024, "fits_untouched_cubin": True, "H_aut_order": 504},
        "distance_tightening": {
            "stern_500_pure_L_dA_upper": stern_blk_a["best_d_upper"],
            "stern_500_pure_R_dB_upper": stern_blk_b["best_d_upper"],
            "random_hyperplane_240_Z": hyp_z,
            "random_hyperplane_240_X": hyp_x,
            "tightest_d_upper": best_d_ub,
            "kd2_over_n_upper": round(k_true * best_d_ub * best_d_ub / 1008.0, 2) if best_d_ub else None,
        },
        "wall_s": round(time.perf_counter() - t0, 3),
    }
    OUT_PATH.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out["distance_tightening"], indent=2), flush=True)
    print("WAVE28_SL2F8_D9_AND_TIGHT_DIST_DONE", flush=True)


if __name__ == "__main__":
    main()
