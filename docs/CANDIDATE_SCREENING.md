# Candidate Screening and Literature Context

## 1. Selection Criteria

To produce a genuinely self-contained, research-grade Lean 4 result without external libraries (no Mathlib), candidates were screened against four criteria:
1. **Openness / Clear Gap:** Not already solved across the full target family in accessible literature.
2. **Structural Depth Beyond Single-Color Enumeration:** Genuine combinatorial/number-theoretic obstruction plus infinite exact constructions.
3. **Pure Lean 4.14.0 (`Init` only) Feasibility:** Clean first-principles formalization without requiring `Mathlib` algebraic geometry or continuous analysis.
4. **Independent Computability:** Exhaustive DP and backtracking cross-checks independent of the Lean proof scripts.

## 2. Literature Audit & Priority Transparency

- **Chappelon, Revuelta, and Sanz (2013)**, *"Modular Schur numbers"*, *Electronic Journal of Combinatorics* 20(2), `#P61`:
  Investigated modular generalized Schur numbers and weak Schur numbers, solving exact values for moduli $m \in \{1, 2, 3\}$ and leaving $m \ge 4$ open.
- **D'Orville, Sim, Wong, and Ho (2025)**, *"Modular generalisations of weak Schur numbers"*, *The Ramanujan Journal* 67, Article 84:
  Publicly accessible bibliographic/abstract metadata reports exact evaluations of $\mathrm{WS}_m(1, \ell)$ for sufficiently large $\ell$ and prime $m$ with $\ell \not\equiv 1 \pmod m$, highlighting the congruent regime $\ell \equiv 1 \pmod m$ as structurally distinct. Because the full text of the 2025 article is paywalled and was not inspected in full, strict priority claims remain subject to full-text verification and peer review.

## 3. Why the Congruent Regime ($\ell = qm + 1$) Was Selected

In $\ell = qm + 1$:
- For every residue $r \bmod m$, summing $\ell = qm + 1$ copies yields $\ell \cdot r \equiv r \pmod m$.
- Consequently, no single residue class can ever contain $\ell + 1$ distinct integers in a weakly $\ell$-sum-free set, creating a **finite universal extremal bound** $M_m(qm+1)$ independent of the ambient interval $[1, n]$.
- Combined with a first-principles formalization of the Erdős–Ginzburg–Ziv theorem (`EGZ.lean`), this yields exact extremal sizes for all $m \ge 2, q \ge 1$ (Theorem A), infinite multi-color exact families via residue-profile packing (Theorem B), and a complete all-$k$ formula for $m = 4$ governed by a parity obstruction on odd color counts (Theorem C).
