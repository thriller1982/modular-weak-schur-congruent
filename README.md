# Modular Weak Schur Numbers in the Congruent Regime (`modular-weak-schur-congruent`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24893985.svg)](https://doi.org/10.5281/zenodo.24893985)

**Release v2.0.0.** Adds the all-color modulus-five formula and eventual periodicity for every positive modulus and color count. See the [release notes](docs/RELEASE-v2.0.0.md).

Self-contained **Lean 4.14.0** proofs for modular generalized weak Schur numbers in the congruent regime $\ell = qm + 1$ ($q \ge 1$), including the complete formulas modulo $4$ and $5$. The project also proves an eventual-periodicity theorem for arbitrary fixed modulus and color count. The proofs use Lean `Init`, not Mathlib. The declarations audited in [Audit.lean](Audit.lean) depend only on standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

---

## Main Results

Let $\mathrm{WS}_m(k, \ell)$ be the largest integer $n$ such that $\{1, \dots, n\}$ admits a $k$-coloring with no monochromatic weak $\ell$-Schur solution $x_1 + \dots + x_\ell \equiv y \pmod m$ using $\ell + 1$ pairwise distinct integers.

1. **Theorem 0 — First-Principles Weighted Erdős–Ginzburg–Ziv Theorem ([ModularWeakSchur/EGZ.lean](ModularWeakSchur/EGZ.lean)):**
   An independent `Init`-only formalization of the classical theorem (`egz_weighted`, `egz`); an equivalent weighted theorem was already formalized in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/e465da23299d8d4561ea6d0f4d56728c46ece88f/Mathlib/Combinatorics/Additive/ErdosGinzburgZiv.lean).
2. **Theorem A — Exact Congruent Extremal Cardinality ([ModularWeakSchur/Extremal.lean](ModularWeakSchur/Extremal.lean)):**
   For all $m \ge 2$ and $q \ge 1$, the maximum size $M_m(qm+1)$ of a weakly $(qm+1)$-sum-free set of integers **modulo $m$** is (`extremal_upper`, `extremal_lower`):
   $$M_m(qm+1) = (qm + 1) + e(m), \qquad e(m) = \begin{cases} 1, & m \in \{2, 3\}, \\ 2, & m = 4, \\ m - 3, & m \ge 5. \end{cases}$$
3. **Theorem B — Multi-Color Bound & Exact Infinite Families ([ModularWeakSchur/MultiColor.lean](ModularWeakSchur/MultiColor.lean)):**
   - Universal upper bound (`ws_upper_congruent`): $\mathrm{WS}_m(k, qm+1) \le k \cdot M_m(qm+1)$ ($m \ge 2, k \ge 1, q \ge 1$).
   - Divisible colors (`ws_exact_dvd`): $\mathrm{WS}_m(sm, qm+1) = sm \cdot M_m(qm+1)$ ($m \ge 2, q \ge 1, s \ge 1$).
   - Even modulus, odd $q$, half-multiple colors (`ws_exact_half_even`): $\mathrm{WS}_{2t}(st, (2r+1)(2t)+1) = st \cdot M_{2t}((2r+1)(2t)+1)$ ($t \ge 3, r \ge 0, s \ge 1$).
   - Base case $\ell = 1$ (`ws_exact_l_one`): $\mathrm{WS}_m(k, 1) = km$ ($m \ge 1, k \ge 1$).
4. **Theorem C — Complete All-$k$ Formula for Modulus $m = 4$ ([ModularWeakSchur/ModFour.lean](ModularWeakSchur/ModFour.lean)):**
   - Extremal odd-count dichotomy (`mod4_extremal_odd_count`): for $q \ge 1$, every weakly $(4q+1)$-sum-free set modulo $4$ of size $4q+3$ has either $1$ or $4q+2$ odd integers.
   - Complete exact formula for all $k \ge 1, q \ge 1$ (`ws4_exact_all`):
     $$\mathrm{WS}_4(k, 4q+1) = k(4q+3) - (k \bmod 2).$$
5. **Theorem D — Exact Modulus-Five Formula ([`ws5_exact_all`](ModularWeakSchur/ModFive.lean)):** For $k,q\ge1$, let $M=5q+3$. Then $\mathrm{WS}_5(k,5q+1)$ is $kM-2$ for $k=1,2$, $3M-1$ for $k=3$, and $kM$ for $k\ge4$. There are exactly $20q+10$ extremal residue-count profiles. The lower bound uses twenty explicit affine templates and block concatenation.
6. **Theorem E — Eventual Periodicity ([`ws_eventually_periodic_positive`](ModularWeakSchur/Periodicity.lean)):** For each fixed $m,k\ge1$, the excess $\mathrm{WS}_m(k,qm+1)-k(qm+1)$ is eventually periodic as a function of $q$, with period $m$ (the minimal eventual period may be a proper divisor). The proof uses Hall's theorem and no numerical enumeration.

The [extension report and complete template appendix](docs/MODULUS_FIVE_AND_PERIODICITY.md) give mathematical proofs of D and E. Lean proves D's all-color formula and the necessary extremal profile classification. The count of exactly $20q+10$ profiles is justified in the mathematical text and checked on a finite grid, not asserted as a separate Lean theorem. E is also a Lean theorem: it gives the same offset $d$ for the two exact values at $q$ and $q+m$ for every sufficiently large $q$. For $m=1$ the excess is identically zero (`ws_mod_one_exact`). For $m\ge2$ the kernel proof takes a recurring bounded residue pattern, obtains an integer slope via Hall matching, and uses it to extend the coloring. The general proof is independent of the finite numerical checks.

## Prior Work and Verification Scope

[Chappelon, Revuelta Marchena, and Sanz Domínguez (2013)](https://doi.org/10.37236/2374) settled moduli $1,2,3$; their results already cover the $m=2,3$ cases of A and B here. The abstract of [D’Orville, Sim, Wong, and Ho (2025)](https://doi.org/10.1007/s11139-025-01123-5) reports exact single-color values for sufficiently large $\ell$ and, separately, multi-color values for prime $m$ with $\ell \not\equiv 1 \pmod m$ and sufficiently large $k,\ell$. The 2025 full text was not available for comparison. No first-publication claim is made for A–E. See the [literature and priority audit](docs/CANDIDATE_SCREENING.md) for what was and was not checked.

The large-parameter prime result announced in the 2025 abstract does not overlap D's congruent multicolor domain. The full text could overlap D in other ways, especially at $k=1$; our accessible-source search found no exact match for D's all-parameter formula or E, not evidence of first publication.

The unbounded coloring claims A–E are Lean theorems. The independent Python checks cover selected finite cases: exhaustive capped-profile exclusion for eight upper-bound instances of A, construction checks on wider grids, and full optimality searches for three small cases of C. See the [numerical verification report](docs/NUMERICAL_VERIFICATION.md) for exact coverage.

## Repository Structure

| Path | Description |
| :--- | :--- |
| [ModularWeakSchur/Defs.lean](ModularWeakSchur/Defs.lean) | Weak Schur predicates, `ValidColoring`, `IsModularWeakSchur`, `extremalSize` |
| [ModularWeakSchur/EGZ.lean](ModularWeakSchur/EGZ.lean) | First-principles proof of weighted & unweighted EGZ |
| [ModularWeakSchur/Extremal.lean](ModularWeakSchur/Extremal.lean) | Theorem A (`extremal_upper`, `extremal_lower`) and $m=4$ dual lemmas |
| [ModularWeakSchur/MultiColor.lean](ModularWeakSchur/MultiColor.lean) | Theorem B (`ws_upper_congruent`, `validColoring_of_residueSpec`, exact families) |
| [ModularWeakSchur/ModFour.lean](ModularWeakSchur/ModFour.lean) | Theorem C (`mod4_extremal_odd_count`, `ws4_upper_odd`, `ws4_lower_all`, `ws4_exact_all`) |
| [ModularWeakSchur/ModFive.lean](ModularWeakSchur/ModFive.lean) | Theorem D (`ws5_exact_all`), with extremal profiles, upper obstructions and exact affine constructions |
| [ModularWeakSchur/Periodicity.lean](ModularWeakSchur/Periodicity.lean) | Theorem E (`ws_eventually_periodic_positive`); bounded complements, affine pumping, and integer transportation |
| [Audit.lean](Audit.lean) | Kernel `#print axioms` check for the 29 audited declarations |
| [scripts/mod5_certificates.json](scripts/mod5_certificates.json) | Machine-readable data for the twenty modulus-five affine templates |
| [scripts/verify_numerical.py](scripts/verify_numerical.py) | Independent finite Python checks (not a proof of the general formulas) |
| [paper/paper-en.tex](paper/paper-en.tex) / [paper-en.pdf](paper-en.pdf) | Full English research paper (LaTeX + PDF) |
| [paper/paper-zh.tex](paper/paper-zh.tex) / [paper-zh.pdf](paper-zh.pdf) | Full Chinese research paper (XeLaTeX + PDF) |
| [docs/AXIOM_AUDIT.md](docs/AXIOM_AUDIT.md) | Clean-build and axiom-audit record |
| [docs/NUMERICAL_VERIFICATION.md](docs/NUMERICAL_VERIFICATION.md) | Numerical verification summary & observed outputs |
| [docs/CANDIDATE_SCREENING.md](docs/CANDIDATE_SCREENING.md) | Theorem-by-theorem literature and priority audit |
| [docs/MODULUS_FIVE_AND_PERIODICITY.md](docs/MODULUS_FIVE_AND_PERIODICITY.md) | Detailed proof and all 20 affine templates for D; general periodicity proof for E |
| [docs/REPRODUCTION.md](docs/REPRODUCTION.md) | Full build & verification commands |
| [verify.ps1](verify.ps1) | End-to-end automated verification script |

---

## Quick Verification

```powershell
.\verify.ps1 -Clean
```

See [docs/REPRODUCTION.md](docs/REPRODUCTION.md) and [docs/AXIOM_AUDIT.md](docs/AXIOM_AUDIT.md) for detailed instructions and observed audit records.

## Author and Licenses

Author and maintainer: [thriller1982](https://github.com/thriller1982).

- Source code: [MIT License](LICENSE).
- Documentation and papers: [Creative Commons Attribution 4.0 International](LICENSE-DOCS).

## Citation

Cite the v2.0.0 source code and bilingual papers using the Zenodo version DOI [10.5281/zenodo.24893985](https://doi.org/10.5281/zenodo.24893985).
The [v1.0.0 archive](https://doi.org/10.5281/zenodo.24888603) covers the earlier release.

## How to cite

**thriller1982** ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)). Cite the archived version via [DOI 10.5281/zenodo.24893985](https://doi.org/10.5281/zenodo.24893985) or use [CITATION.cff](CITATION.cff).
