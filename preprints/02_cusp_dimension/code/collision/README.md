# Collision certificate at \(c_M\)

Supporting package for Section 7 of the manuscript and for the report
`M2-M4-COLLISION-ATTACK-2026-12-07.md`, which is reproduced here verbatim.
The statement certified is

\[
  K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}.
\]

Two finite certificates cover complementary regions.

* **M2 (local).** In the Kœnigs coordinate at the repelling fixed point
  \(\bar c_M\), on the fundamental annulus \(A=[0.2,0.6]\), Arb ball
  arithmetic at 160 bits gives
  \(\delta\ge0.1538508336\), \(\eta\le0.0130918902\), hence
  \(\delta-\eta\ge0.1407589434>0\), and
  \(r_0^{\mathrm{M2}}\ge0.0757523432\).
* **M4 (global).** The a priori lens is covered, outside \(D(c_M,0.0755)\),
  by 123 685 grid balls of radius 0.003536. The Arb escape test excludes
  111 995 at the coarse stage and 3 331 more by certified subdivision,
  leaving 8 359 kept balls, with reflection gap
  \(\delta_\sigma\ge0.0981090268>0\).
* **Assembly.** \(0.0755<0.0757523432\), so the two regions overlap and
  \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\).

## Reproduce

The certified computation is the Arb run:

```sh
cd arb
bash run_arb.sh
```

It takes about 90 seconds with Python 3 and `python-flint` (tested with
0.9.0), and rewrites the `arb_*.json` certificates and `run_arb.log`. The
thesis of that run is: every escape decision is a ball decision, with zero
uncertified cells; the constants \(\delta,\eta,\delta_\sigma,r_0\) are
re-derived from those decisions.

The legacy double-precision cross-checks are reproduced separately:

```sh
bash run_all.sh
```

They take about 3 minutes and additionally need `numpy`, `scipy`, and
`mpmath`. The legacy values are \(\delta=0.1555121\),
\(\eta=0.0130917\), and \(\delta_\sigma=0.1029350\); the Arb values above
are slightly smaller because the Arb escape test is strictly more
conservative. The legacy `esc2.RESC = 3.4734020218` is \(3.6\times10^{-11}\)
below the escape root; the Arb run uses \(R=3.4735\), where
\(R^{3/2}-R-3=1.759\times10^{-4}>0\).

## Files

| Path | Role |
|---|---|
| `M2-M4-COLLISION-ATTACK-2026-12-07.md` | Full derivation, constants, and audit |
| `series.py`, `structure.py` | Kœnigs/\(S\) series; tree and resonance diagnostics |
| `esc2.py`, `cball.py`, `esc.py` | Escape tests: guarded point orbit; ball cross-checks |
| `m2_certify.py`, `m4_certify.py` | Legacy double certificates |
| `verify.py`, `audit.py`, `verify_final.py`, `audit_margins.py`, `recheck_mp.py` | Independent legacy checks |
| `m2_certificate.json`, `m4_certificate.json` | Legacy double certificate values |
| `arb/arb_common.py` | Arb/acb 160-bit engine, escape test, series, Cauchy tails |
| `arb/arb_m2.py`, `arb/arb_m4.py` | Coarse Arb covers and constants |
| `arb/refine.py`, `arb/recompute_refined.py` | Seven-fold subdivision; refined constants |
| `arb/legacy_sets.py`, `arb/verify_arb.py`, `arb/resolve_inconclusive.py` | Cross-checks and sample resolution |
| `arb/arb_*.json` | Arb certificates (`arb_m2_refined.json`, `arb_m4_refined.json` are the final ones) |
| `arb/run_arb.log` | Full Arb transcript |
| `run_all.sh`, `arb/run_arb.sh` | Drivers |

The `*.npy` index arrays written by the scripts are intermediate data; they
are regenerated on each run and are omitted to keep the manuscript package
small. The script and report headers record the private research state at the
time of writing; in this package the report is an archival companion, and the
manuscript statement is Section 7.

## Trust base

The finite certificate is Arb at 160 bits with zero uncertified escape
decisions. The analytic inputs — the exact self-similarity in the Kœnigs
coordinate, the annulus reduction, the a priori lens, and the assembly — are
human proofs recorded in the report and summarized in the manuscript. No
double-precision decision enters the final constants.
