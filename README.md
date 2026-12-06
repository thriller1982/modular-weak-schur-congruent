# Modular Weak Schur Numbers in the Congruent Regime (`modular-weak-schur-congruent`)

Pure **Lean 4.14.0** formalization (zero Mathlib, zero external libraries, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) solving open problems for **modular generalized weak Schur numbers** $\mathrm{WS}_m(k, \ell)$ in the congruent regime $\ell = qm + 1$ ($q \ge 1$), together with a complete all-$k$ formula for modulus $m = 4$.

---

## Main Results

Let $\mathrm{WS}_m(k, \ell)$ be the largest integer $n$ such that $\{1, \dots, n\}$ admits a $k$-coloring with no monochromatic weak $\ell$-Schur solution $x_1 + \dots + x_\ell \equiv y \pmod m$ using $\ell + 1$ pairwise distinct integers.

1. **Theorem 0 — First-Principles Weighted Erdős–Ginzburg–Ziv Theorem ([ModularWeakSchur/EGZ.lean](ModularWeakSchur/EGZ.lean)):**
   Formalized from scratch in pure Lean 4 `Init` (`egz_weighted`, `egz`).
2. **Theorem A — Exact Congruent Extremal Cardinality ([ModularWeakSchur/Extremal.lean](ModularWeakSchur/Extremal.lean)):**
   For all $m \ge 2$ and $q \ge 1$, the maximum size $M_m(qm+1)$ of a weakly $(qm+1)$-sum-free integer set is (`extremal_upper`, `extremal_lower`):
   $$M_m(qm+1) = (qm + 1) + e(m), \qquad e(m) = \begin{cases} 1, & m \in \{2, 3\}, \\ 2, & m = 4, \\ m - 3, & m \ge 5. \end{cases}$$
3. **Theorem B — Multi-Color Bound & Exact Infinite Families ([ModularWeakSchur/MultiColor.lean](ModularWeakSchur/MultiColor.lean)):**
   - Universal upper bound (`ws_upper_congruent`): $\mathrm{WS}_m(k, qm+1) \le k \cdot M_m(qm+1)$ ($m \ge 2, k \ge 1, q \ge 1$).
   - Divisible colors (`ws_exact_dvd`): $\mathrm{WS}_m(sm, qm+1) = sm \cdot M_m(qm+1)$ ($m \ge 2, q \ge 1, s \ge 1$).
   - Even modulus, odd $q$, half-multiple colors (`ws_exact_half_even`): $\mathrm{WS}_{2t}(st, (2r+1)(2t)+1) = st \cdot M_{2t}((2r+1)(2t)+1)$ ($t \ge 3, s \ge 1$).
   - Base case $\ell = 1$ (`ws_exact_l_one`): $\mathrm{WS}_m(k, 1) = km$ ($m \ge 1, k \ge 1$).
4. **Theorem C — Complete All-$k$ Formula for Modulus $m = 4$ ([ModularWeakSchur/ModFour.lean](ModularWeakSchur/ModFour.lean)):**
   - Extremal odd-count dichotomy (`mod4_extremal_odd_count`): every weakly $(4q+1)$-sum-free set of size $4q+3$ has either $1$ or $4q+2$ odd integers.
   - Complete exact formula for all $k \ge 1, q \ge 1$ (`ws4_exact_all`):
     $$\mathrm{WS}_4(k, 4q+1) = k(4q+3) - (k \bmod 2).$$

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| [ModularWeakSchur/Defs.lean](ModularWeakSchur/Defs.lean) | Weak Schur predicates, `ValidColoring`, `IsModularWeakSchur`, `extremalSize` |
| [ModularWeakSchur/EGZ.lean](ModularWeakSchur/EGZ.lean) | First-principles proof of weighted & unweighted EGZ |
| [ModularWeakSchur/Extremal.lean](ModularWeakSchur/Extremal.lean) | Theorem A (`extremal_upper`, `extremal_lower`) and $m=4$ dual lemmas |
| [ModularWeakSchur/MultiColor.lean](ModularWeakSchur/MultiColor.lean) | Theorem B (`ws_upper_congruent`, `validColoring_of_residueSpec`, exact families) |
| [ModularWeakSchur/ModFour.lean](ModularWeakSchur/ModFour.lean) | Theorem C (`mod4_extremal_odd_count`, `ws4_upper_odd`, `ws4_lower_all`, `ws4_exact_all`) |
| [Audit.lean](Audit.lean) | Kernel `#print axioms` check across all 12 main theorems |
| [scripts/verify_numerical.py](scripts/verify_numerical.py) | Independent Python DP & backtracking verification |
| [paper/paper-en.tex](paper/paper-en.tex) / [paper-en.pdf](paper-en.pdf) | Full English research paper (LaTeX + PDF) |
| [paper/paper-zh.tex](paper/paper-zh.tex) / [paper-zh.pdf](paper-zh.pdf) | Full Chinese research paper (XeLaTeX + PDF) |
| [docs/AXIOM_AUDIT.md](docs/AXIOM_AUDIT.md) | Uncached build & axiom audit log |
| [docs/NUMERICAL_VERIFICATION.md](docs/NUMERICAL_VERIFICATION.md) | Numerical verification summary & observed outputs |
| [docs/CANDIDATE_SCREENING.md](docs/CANDIDATE_SCREENING.md) | Problem selection & honest literature/priority status |
| [docs/REPRODUCTION.md](docs/REPRODUCTION.md) | Full build & verification commands |
| [verify.ps1](verify.ps1) | End-to-end automated verification script |

---

## Quick Verification

```powershell
.\verify.ps1 -Clean
```

See [docs/REPRODUCTION.md](docs/REPRODUCTION.md) and [docs/AXIOM_AUDIT.md](docs/AXIOM_AUDIT.md) for detailed instructions and observed audit records.
