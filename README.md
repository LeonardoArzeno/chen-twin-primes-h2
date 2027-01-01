# Chen's Twin Prime Constant 1.28506 and Proposition (1 - 1.67347)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25855060.svg)](https://doi.org/10.5281/zenodo.25855060)

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Version:** `v1.0.1` (December 31, 2026)  
**Zenodo:** [10.5281/zenodo.25855060](https://doi.org/10.5281/zenodo.25855060) (v1.0.1; all versions: [10.5281/zenodo.25500030](https://doi.org/10.5281/zenodo.25500030))  
**Preprint:** [`paper/chen_twin_primes_h2.pdf`](paper/chen_twin_primes_h2.pdf) (LaTeX source [`paper/chen_twin_primes_h2.tex`](paper/chen_twin_primes_h2.tex))  
**MSC 2020:** Primary 11N36; Secondary 11N05, 11P32

Self-contained manuscript, zero-float 128-bit outward-directed integer certificate, and Lean 4 formalization establishing two results for shifted primes $p + 2$ (assuming no unproved conjectures such as GRH or Elliott–Halberstam, and conditional analytically only on the publicly archived fixed-residue preprints of Pascadi `arXiv:2505.00653v2` and Wei `doi:10.5281/zenodo.24591257` together with classical refereed sieve estimates; see Section 1.3 of the manuscript):

1. **Chen's Twin Prime Theorem (`Theorem 1.1`):**
   $$\pi_{1,2}(x) \;:=\; \#\{p \le x : \Omega(p + 2) \le 2\} \;\ge\; 1.28506\,\frac{C_2 x}{(\log x)^2}$$
   for all sufficiently large $x$ (and $\ge 1.28498\,C_2 x / (\log x)^2$ using the baseline rank-4 upper tree $K_4$ alone), improving Runbo Li's published $1.2759$ (`arXiv:2405.05727v4`), Ibarra's $1.2806$, and the $1.28204$ value stated by Zhu (`doi:10.5281/zenodo.24690767`, §10) with deferred proofs.

2. **Twin Prime Proposition $(1 - 1.67347)$ (`Theorem 1.2`):**
   For $b = 67347/100000 = 0.67347$,
   $$A_{0.67347}(x) \;:=\; \#\{p \le x : p + 2 = r q,\ q \in \mathbb{P},\ r \in \{1\}\cup\mathbb{P},\ r \le q^{0.67347}\} \;>\; 3.12 \times 10^{-5}\,\frac{C_2 x}{(\log x)^2}$$
   for all sufficiently large $x$; moreover, Proposition $(1 - 1.67350)$ holds under **both** $K_4$ (margin $> 2.43 \times 10^{-5}$) and $K_{W4}$ (margin $> 1.76 \times 10^{-4}$), improving Li–Liu's $1 - 1.75$ (`arXiv:2606.05224v2`) and Wei's $1 - 1.67539$ / $1 - 1.67440$ (`doi:10.5281/zenodo.24591257`) within the same analytic input set (while Section 1.1 and Table 1 also compare against Zhu's recent priority announcements `1 - 1.67293` and `1 - 1.67174` with deferred proofs/certificates).

> **Revision note (`v1.0.1`):** Corrects the last digit of the decimal approximations of $K_4$ and $K_{W4}$ printed in equation (1.4): `3.25087188 -> 3.25087189` and `3.25068685 -> 3.25068681`. The exact rational constants (with denominator $2^{80}$), the certificate, the Lean formalization, and all stated bounds are unchanged.

## Repository Structure

- `paper/chen_twin_primes_h2.tex` & `paper/chen_twin_primes_h2.pdf`: Complete self-contained `amsart` manuscript (including explicit dependency inventory in §1.3, Lemma 3.2 for strict $r \in \{0, 1, 2\}$ greedy levels, and all 16 single-band, 100 pair-band, and 185 triple-band integer coefficients in print).
- `scripts/optimize_weight_h2.py` & `scripts/weight_h2_spec.json`: Linear-programming optimizer and exported integer weight specification ($M_0 = 840$, $E_0 = 3/40$, aligned with the fixed-residue $h = 2$ kink $t = 1/4$).
- `scripts/verify_chen_twins_h2.cpp`, `scripts/run_certificate.py`, `scripts/cert_output.json`, & `scripts/verify_chen_twins_h2_output.txt`: Zero-float 128-bit outward-directed integer verifier ($Q_{80} = 2^{80}$ delay-equation table + $44$-term Taylor cross-check + $Q_{52} = 2^{52}$ rational box bounds at $M_G = 10000$ + Eulerian B-spline step-majorant at $M_{\mathrm{eul}} = 40000$).
- `lean/TwinPrimesChenWeight.lean` & `lean/TwinPrimesChenWeight_compile.log`: Lean 4 (`v4.36.0` + Mathlib tactics) formalization (`0` `sorry`, `0` warnings, standard axioms only) kernel-checking structural admissibility across all 16 bands/100 pairs/185 triples, $W_{\mathbb{Z}}(\mathbf{n}) \le 840$ across all 171 rank $\le 2$ patterns, the algebraic minorant/subtraction steps, and the exact rational ledger inequalities.

## Reproducing All Verification Checks

```bash
# 1. Re-run zero-float 128-bit integer certificate (MSVC cl + Python 3.10+):
python scripts/run_certificate.py

# 2. Verify Lean 4 formalization (Lean v4.36.0 + Mathlib):
lake env lean lean/TwinPrimesChenWeight.lean

# 3. Compile manuscript PDF:
pdflatex paper/chen_twin_primes_h2.tex
```

## License

Code: MIT License. Manuscript/PDF: CC BY 4.0.
