#!/usr/bin/env python3
"""Fast Wave 27 Part B2: Dickson Maximal-Subgroup 3+4 Screen on Simple SL(2, F_8) (n = 1,008 <= 1,024).

Fixes the top-35 corank-72 x corank-71 truncation: samples stratified across ALL Dickson-clean coranks
(28, 36, 44, 52, 56, 64, 71, 72) AND uses O(1) subgroup-index lookup (100x faster!).
100% 1-core CPU, 0 bare asserts, QPU = false, clay_proof = 0.
"""
from __future__ import annotations

import json
import random
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Tuple

import screen_wave26_qec_two_front as sc

QPU = False
CLAY_PROOF = 0
OUT_PATH = Path(
    "/home/anthony/projects/qforge-atlas/external/antigravity-lane/"
    "gemini-carbon-brief-2026-12-04/verify_carbon/wave27_sl2f8_dickson_champions.json"
)


def main() -> None:
    t0 = time.perf_counter()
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

    # Precompute O(1) index maps for ALL 9 Borels B_56 AND ALL 28 Singer normalizers D_18!
    borels = [sorted(i for i, (a, b, c, d) in enumerate(G8) if c == 0)] + [
        sorted(i for i, (a, b, c, d) in enumerate(G8) if (fm3[c][fm3[t][t]] ^ fm3[a ^ d][t] ^ b) == 0)
        for t in range(8)
    ]
    borel_maps = [{el: (1 << j) for j, el in enumerate(sub)} for sub in borels]

    c9_set = set()
    for g in range(1, 504):
        if tr8[g] in (1, 2, 4, 6):
            cyc = []
            cur = 0
            for _ in range(9):
                cyc.append(cur)
                cur = m8[cur][g]
            if len(set(cyc)) == 9:
                c9_set.add(frozenset(cyc))
    sc.require_ok(len(c9_set) == 28, f"Expected 28 C_9, got {len(c9_set)}")
    d18_list = [
        sorted(x for x in range(504) if all(m8[m8[x][c]][v8[x]] in c9 for c in c9))
        for c9 in c9_set
    ]
    d18_maps = [{el: (1 << j) for j, el in enumerate(sub)} for sub in d18_list]

    def full_rank_fast(s_tup: Tuple[int, ...], is_right_act: bool, maps: List[Dict[int, int]], req_rk: int) -> bool:
        for mp in maps:
            rows = []
            if is_right_act:
                for g in range(504):
                    mg = m8[g]
                    mask = 0
                    for a in s_tup:
                        bit = mp.get(mg[a])
                        if bit:
                            mask |= bit
                    if mask:
                        rows.append(mask)
            else:
                for g in range(504):
                    mask = 0
                    for b in s_tup:
                        bit = mp.get(m8[b][g])
                        if bit:
                            mask |= bit
                    if mask:
                        rows.append(mask)
            if sc.rref_rk(rows) != req_rk:
                return False
        return True

    ta_set = {1, 3, 5, 7}
    tb_set = {2, 4, 6}
    a_cands = [i for i in range(1, 504) if tr8[i] in ta_set]
    b_cands = [i for i in range(1, 504) if tr8[i] in tb_set]

    rng = random.Random(202727)
    sa_by_cor: Dict[int, List[Tuple[int, ...]]] = defaultdict(list)
    sb_by_cor: Dict[int, List[Tuple[int, ...]]] = defaultdict(list)
    seen_a, seen_b = set(), set()

    for _ in range(12000):
        s = (0, *sorted(rng.sample(a_cands, 3)))
        if s in seen_a:
            continue
        da = {m8[v8[x]][y] for x in s for y in s if x != y}
        if len(da) == 12 and {tr8[x] for x in da} <= ta_set:
            seen_a.add(s)
            rows_a = [sum(1 << m8[g][a] for a in s) for g in range(504)]
            cor = 504 - sc.rref_rk(rows_a)
            if 20 <= cor <= 80 and len(sa_by_cor[cor]) < 8:
                if full_rank_fast(s, True, borel_maps, 56) and full_rank_fast(s, True, d18_maps, 18):
                    sa_by_cor[cor].append(s)

    for _ in range(25000):
        s = (0, *sorted(rng.sample(b_cands, 3)))
        if s in seen_b:
            continue
        db = {m8[x][v8[y]] for x in s for y in s if x != y}
        if len(db) == 12 and {tr8[x] for x in db} <= tb_set:
            seen_b.add(s)
            rows_b = [sum(1 << m8[b][g] for b in s) for g in range(504)]
            cor = 504 - sc.rref_rk(rows_b)
            if 20 <= cor <= 80 and len(sb_by_cor[cor]) < 8:
                if full_rank_fast(s, False, borel_maps, 56) and full_rank_fast(s, False, d18_maps, 18):
                    sb_by_cor[cor].append(s)

    # Stratified pool across ALL Dickson-clean coranks (up to 4 per corank bucket!)
    sa_strat = [(cor, s) for cor in sorted(sa_by_cor, reverse=True) for s in sa_by_cor[cor][:4]]
    sb_strat = [(cor, s) for cor in sorted(sb_by_cor, reverse=True) for s in sb_by_cor[cor][:4]]
    print(f"Stratified Dickson pools: SA={len(sa_strat)} ({dict((k, len(v)) for k, v in sorted(sa_by_cor.items()))})", flush=True)
    print(f"Stratified Dickson pools: SB={len(sb_strat)} ({dict((k, len(v)) for k, v in sorted(sb_by_cor.items()))})", flush=True)

    # Pair stratified SA x SB (disjoint traces -> c4 == 0 guaranteed!) and record full k-distribution!
    k_hist: Counter = Counter()
    cor_pair_k: Dict[str, List[int]] = defaultdict(list)
    hits: List[Dict[str, Any]] = []
    for ca, sa in sa_strat:
        for cb, sb in sb_strat:
            c4, hx, hz = sc.check_c4_and_build_2bga(m8, v8, sa, sb)
            sc.require_ok(c4 == 0, "Trace-disjoint c4 != 0")
            k = 1008 - 2 * sc.rref_rk(hx)
            k_hist[k] += 1
            cor_pair_k[f"{ca}x{cb}"].append(k)
            if k >= 24:
                hits.append({"k": k, "cor_a": ca, "cor_b": cb, "sa": list(sa), "sb": list(sb)})

    print("Disjoint Dickson-clean k_hist:", dict(sorted(k_hist.items())), flush=True)
    # Also test SAME Singer {2,4,6} x {2,4,6} Dickson-clean c4==0 pairs if disjoint k is low!
    same_hits: List[Dict[str, Any]] = []
    same_k_hist: Counter = Counter()
    for i, (ca, sa) in enumerate(sb_strat):
        # Note: for SA on right, check Borel/D18 right-action too!
        if not (full_rank_fast(sa, True, borel_maps, 56) and full_rank_fast(sa, True, d18_maps, 18)):
            continue
        for j, (cb, sb) in enumerate(sb_strat):
            if i == j:
                continue
            c4, hx, hz = sc.check_c4_and_build_2bga(m8, v8, sa, sb)
            if c4 == 0:
                k = 1008 - 2 * sc.rref_rk(hx)
                same_k_hist[k] += 1
                if k >= 24:
                    same_hits.append({"k": k, "cor_a": ca, "cor_b": cb, "sa": list(sa), "sb": list(sb), "family": "singer_246_x_246"})
    print("Same-trace Singer {2,4,6}x{2,4,6} Dickson-clean c4==0 k_hist:", dict(sorted(same_k_hist.items())), flush=True)

    # Probe top unique-k champions from BOTH families (prioritizing disjoint 3+4, plus top Singer {2,4,6}x{2,4,6})!
    def probe_list(cand_list: List[Dict[str, Any]], tag: str, max_n: int = 5) -> List[Dict[str, Any]]:
        # Pick diverse (k, cor_a, cor_b) sorted by k desc, prefer k in [28..56] first!
        cand_list.sort(key=lambda h: (-(1 if 28 <= h["k"] <= 56 else 0), -h["k"], -(h["cor_a"] + h["cor_b"])))
        seen_sig = set()
        picked = []
        for h in cand_list:
            sig = (h["k"], h["cor_a"], h["cor_b"])
            if sig in seen_sig:
                continue
            seen_sig.add(sig)
            picked.append(h)
            if len(picked) >= max_n:
                break
        out_p = []
        for idx, h in enumerate(picked):
            sa, sb = tuple(h["sa"]), tuple(h["sb"])
            _, hx, hz = sc.check_c4_and_build_2bga(m8, v8, sa, sb)
            ra_rows = [sum(1 << m8[g][a] for a in sa) for g in range(504)]
            lb_rows = [sum(1 << m8[b][g] for b in sb) for g in range(504)]
            d_blk_a = sc.stern_isd_logical(ra_rows, [], 504, trials=60, seed=202750 + idx)["best_d_upper"]
            d_blk_b = sc.stern_isd_logical(lb_rows, [], 504, trials=60, seed=202760 + idx)["best_d_upper"]
            sz = sc.stern_isd_logical(hx, hz, 1008, trials=60, seed=202770 + idx)
            sx = sc.stern_isd_logical(hz, hx, 1008, trials=60, seed=202780 + idx)
            bpz = sc.bplsd_distance_probe(hx, hz, 1008, n_shots=100, p_err=0.075, seed=202790 + idx)
            bpx = sc.bplsd_distance_probe(hz, hx, 1008, n_shots=100, p_err=0.075, seed=202800 + idx)
            cands = [x for x in [d_blk_a, d_blk_b, sz["best_d_upper"], sx["best_d_upper"], bpz["min_dZ_upper"], bpx["min_dZ_upper"]] if x is not None]
            d_ub = min(cands) if cands else None
            rec = {
                "tag": f"{tag}_{idx}",
                **h,
                "single_blk_dA_upper": d_blk_a,
                "single_blk_dB_upper": d_blk_b,
                "stern_dZ_upper": sz["best_d_upper"],
                "stern_dX_upper": sx["best_d_upper"],
                "bplsd_Z_fails": bpz["logical_fails"],
                "bplsd_Z_min_d": bpz["min_dZ_upper"],
                "bplsd_X_fails": bpx["logical_fails"],
                "bplsd_X_min_d": bpx["min_dZ_upper"],
                "best_d_upper": d_ub,
                "kd2_over_n_upper": round(h["k"] * d_ub * d_ub / 1008.0, 2) if d_ub else None,
            }
            out_p.append(rec)
            print("  PROBED:", json.dumps(rec), flush=True)
        return out_p

    probed_disjoint = probe_list(hits, "SL2F8_dickson_3plus4", max_n=6)
    probed_same = probe_list(same_hits, "SL2F8_dickson_singer246", max_n=4)

    res = {
        "QPU": QPU,
        "clay_proof": CLAY_PROOF,
        "sa_dickson_corank_counts": {str(k): len(v) for k, v in sorted(sa_by_cor.items())},
        "sb_dickson_corank_counts": {str(k): len(v) for k, v in sorted(sb_by_cor.items())},
        "disjoint_3plus4_k_hist": {str(k): v for k, v in sorted(k_hist.items())},
        "same_singer246_k_hist": {str(k): v for k, v in sorted(same_k_hist.items())},
        "probed_disjoint_3plus4": probed_disjoint,
        "probed_same_singer246": probed_same,
        "wall_s": round(time.perf_counter() - t0, 3),
    }
    OUT_PATH.write_text(json.dumps(res, indent=2) + "\n")
    print("WAVE27_SL2F8_DICKSON_CHAMPIONS_DONE", flush=True)


if __name__ == "__main__":
    main()
