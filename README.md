# qforge-lab-nonabelian-2bga-w8-sl2f8-z127

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Finite lab package for non-abelian bivariate-bicycle / Frobenius-type quantum LDPC constructions: exact zero-DRAT distance lower bounds on selected codes, plus honest upper-bound-only champions on larger groups including a simple non-solvable `SL(2, F_8)` Dickson example.

Classical simulation / algebraic MITM / Stim probes only; no quantum hardware used.

## Key results

| Code | Result | Framing | Source |
|---|---|---|---|
| `Z_127 ⋊_19 Z_3` `[[762,30]]` (w=8, D=9) | `d_Z ≥ 20`, `d_X ≥ 20` | **EXACT** zero-DRAT; 3/3 positive controls | `part_a/part_a_z127_w8_k30_exact_d20.json` |
| `Z_73 ⋊_8 Z_3` `[[438,18]]` | `d_Z ≥ 20`, `d_X ≥ 20` | **EXACT** zero-DRAT | `part_a/part_a_z73_438_exact_d20.json` |
| `Z_127 ⋊_2 Z_7` `[[1778,50]]` | `d ≤ 63` (best upper), `kd²/n ≤ 111.61` | **upper bound only** | `wave26/wave26_qec_true_hz_audit.json` |
| `Z_127 ⋊_2 Z_7` `[[1778,56]]` 5×3 cand1, cand3 | `d_Z ≥ 16`, `d_X ≥ 16` (upper bound `≤ 64`) | **EXACT** zero-DRAT; 5/5 positive controls; replayed in the W34 audit | [qforge-lab-c36-z127-exact-d16-and-peel-gate](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c36-z127-exact-d16-and-peel-gate) |
| `SL(2,F_8)` Dickson `[[1008,30]]` | `d ≤ 96`, `kd²/n ≤ 274.29`; Stim probe 0/200 fails @ p=0.006 | **upper bound only** (Stim is not exact distance) | `wave28/wave28_sl2f8_d9_and_tight_dist.json` |

## How to verify

```bash
python3 -c "import json; d=json.load(open('part_a/part_a_z127_w8_k30_exact_d20.json')); print(d['checks'], d['exact_dZ_lower_bound'], d['exact_dX_lower_bound'])"
python3 wave28/verify_wave28_sl2f8_d9_and_tight_dist.py   # writes JSON beside the script unless you patch OUT_PATH
python3 wave27/verify_wave27_sl2f8_dickson_champions.py
```

## Layout

- `part_a/` — sealed exact-distance receipts
- `prover/` — C++ exact d≥20 prover source for `[[762,30]]`
- `wave26/` / `wave27/` / `wave28/` — upper-bound audits and verifiers
- `receipts/` — local replay JSON

## Scope and limits

- AK1.1 Part B (700k-shot Coset-LSE) is sealed in [qforge-lab-c35-grand-closure-coset-lse-700k](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c35-grand-closure-coset-lse-700k) (C35 closure).
- Cite decoder LER ratios only from that sealed Part B receipt (overall `20/700k` vs `41/700k`, Fisher `p = 0.00985`); do not invent ratios here.
- Keep `EXACT` and `≤` labels strict.

## Related repos

- [qforge-lab-c36-z127-exact-d16-and-peel-gate](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c36-z127-exact-d16-and-peel-gate) — EXACT d ≥ 16 on `[[1778,56,≤64]]`, SL(2,F5)×Z7 finding, pre-silicon peel gate
- [qforge-lab-c35-grand-closure-coset-lse-700k](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c35-grand-closure-coset-lse-700k) — sealed AK1.1 Part B / C35 Coset-LSE closure

Other public `qforge-lab-*` packages in this org:

- [qforge-lab-ai22-lean-affine-fonollosa](https://github.com/cloudseedingtechnologies-ux/qforge-lab-ai22-lean-affine-fonollosa) — Lean formalizations of an affine short discrete-log collision lemma and a Fonollosa upper-bound statement
- [qforge-lab-bb-circuits](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-circuits) — Circuit-level checks for bivariate-bicycle qLDPC codes (schedules, Stim, DRAT)
- [qforge-lab-bb-codes](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-codes) — Independent distance lower/upper checks for BB-144 and BB-192
- [qforge-lab-bb-w7-asymmetric-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-w7-asymmetric-c34prep) — Asymmetric weight-7 bivariate-bicycle constructions and prep artifacts
- [qforge-lab-bh4-catalog](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bh4-catalog) — Catalog of BH4-related finite constructions and checkers
- [qforge-lab-carbon-lean-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-carbon-lean-c34prep) — Carbon/Cobalt Lean 4.36 dual-kernel proof suite (#1–#50)
- [qforge-lab-fonollosa-n10-641-755](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-641-755) — Fonollosa N_min(10) band receipts for moduli 641–755
- [qforge-lab-fonollosa-n10-closure-1016](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-closure-1016) — Conditional exact settlement N_min(10)=1016 with 569–1015 chain
- [qforge-lab-lean-fonollosa-bb](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-fonollosa-bb) — Lean + ledger tooling around Fonollosa / BB finite results
- [qforge-lab-lean-qpe](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-qpe) — Lean formalizations of QPE coset law and Shor end-to-end lemmas
- [qforge-lab-nonabelian-frobenius-bb-w7](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-frobenius-bb-w7) — Non-abelian Frobenius BB codes with exact zero-DRAT distances
- [qforge-lab-shor-credit-study](https://github.com/cloudseedingtechnologies-ux/qforge-lab-shor-credit-study) — Finite classical Shor post-processing credit study with null baselines
- [qforge-lab-starlight-30q-frobenius-v164](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-30q-frobenius-v164) — ≤30-qubit classical Frobenius statevector kernels + V164 exact-integer LLL
- [qforge-lab-starlight-lightning](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-lightning) — Starlight/Lightning quantum-language and simulation stack artifacts
- [qforge-lab-symons192-exact-d16-closure](https://github.com/cloudseedingtechnologies-ux/qforge-lab-symons192-exact-d16-closure) — EXACT distance d=16 closure for Symons-192 [[192,20]]
- [qforge-lab-symons192-w15-cover-c33](https://github.com/cloudseedingtechnologies-ux/qforge-lab-symons192-w15-cover-c33) — DRAT-certified d≥15 cover ledger for Symons-192 (pre-exact-d16)
- [qforge-lab-zerospill-sm86-gpu-engines](https://github.com/cloudseedingtechnologies-ux/qforge-lab-zerospill-sm86-gpu-engines) — Zero-spill sm_86 GPU engines: live Fonollosa beachhead + pre-silicon stacks

## License

MIT — see [`LICENSE`](LICENSE).
