# qforge-lab-nonabelian-2bga-w8-sl2f8-z127

Non-abelian 2BGA / Frobenius / Dickson finite-lab results (qforge-lab Campaign 35).

## Guardrails
- `QPU = false` | `clay_proof = 0`
- Strict `EXACT` vs `<=` distance framing
- No RSA/AES compromise claims; no quantum-supremacy claims
- Aliases: `node-a` / `node-b` / `qforge-lab`

## Contents
1. **EXACT** `d_Z >= 20`, `d_X >= 20` zero-DRAT on `Z_127 ⋊_19 Z_3 [[762,30]]` (`part_a/`, 3/3 positive controls).
2. **EXACT** `d_Z >= 20`, `d_X >= 20` re-cert on `Z_73 ⋊_8 Z_3 [[438,18]]`.
3. `Z_127 ⋊_2 Z_7 [[1778,50, <= 63]]` — **upper bounds only** (`wave26/`, `kd^2/n <= 111.61`).
4. `SL(2,F_8)` Dickson `[[1008,30, <= 96]]` — **upper bound only** (`wave28/`, `kd^2/n <= 274.29`; 0/200 fails at p=0.006 is a Stim probe, not an exact distance).

## HOLD
- AK1.1 Part B 50k GPU Coset-LSE (`part_b_champions_50k_results.json`) was still running at audit time — **not included**. Do not cite decoder "1.60x win" until that receipt seals.
