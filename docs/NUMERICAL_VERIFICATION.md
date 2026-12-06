# Independent Numerical Verification Report

These finite checks use [verify_numerical.py](../scripts/verify_numerical.py) and standard Python 3, with no Lean bindings. The Python constructions and predicted sizes follow the same mathematical formulas as the papers; independent algorithms check the resulting instances. The general theorems are established by Lean, not by these tests.

## Execution Command

```powershell
python -B -I scripts/verify_numerical.py
```

## Observed Output

```text
[Theorem A - Eight Small Cases] 1279 profile trials: witnesses at M, exhaustive exclusion at M+1: PASS
[Theorem A - Grid (m=2..12, q=1..4)] Verified 44 lower-bound profiles and blocked all one-coordinate increments: PASS
[Theorem B - Lower-Bound Constructions] ws_exact_dvd=63, ws_exact_half_even=36, ws_exact_l_one=48: PASS
[Theorem C - Mod 4 Constructions (k=1..16, q=1..4)] Verified 64 explicit colorings: PASS
  Exact backtracking WS_4(1, 5): n=6 feasible=True, n+1=7 infeasible=True
  Exact backtracking WS_4(1, 9): n=10 feasible=True, n+1=11 infeasible=True
  Exact backtracking WS_4(2, 5): n=14 feasible=True, n+1=15 infeasible=True
ALL NUMERICAL CHECKS PASSED.
```

## Scope Summary

1. **Theorem A (Exhaustive Multiset Search):** For the eight `(m, q)` pairs `{(2,1), (2,2), (2,3), (3,1), (3,2), (4,1), (4,2), (5,1)}`, let `M = extremalSize m (q*m+1)` and `l = q*m+1`. The search at size `M` stopped after the first valid profile; at size `M+1` it tested every composition whose residue counts are at most `l`. Any omitted profile already forces a solution within one residue class, since `l = 1 mod m`. The reported `1,279` counts all profiles actually tested across both searches, not all profiles of both sizes.
2. **Theorem A (Maximal Profile Grid):** Checked all `44` pairs `m in [2..12]`, `q in [1..4]`, verifying via exact bitmask DP that the canonical profile of size `extremalSize m (q*m+1)` is weakly `(qm+1)`-sum-free and every single-element extension across all `m` residue classes yields a weak Schur solution. This shows the canonical profile is inclusion-maximal, not that every other profile of larger size fails on this grid.
3. **Theorem B (Multi-Color Exact Families):** Executed the residue-packing color assignment on `[1..n]` and checked every color class via exact subset-sum DP for the following parameter grids. These checks verify witness colorings, not the matching upper bounds:
   - `ws_exact_dvd`: `63` parameter triples (`m in [2..8], q in [1..3], s in [1..3]`)
   - `ws_exact_half_even`: `36` parameter triples (`t in [3..6], r in [0..2], s in [1..3]`)
   - `ws_exact_l_one`: `48` parameter pairs (`m in [1..8], k in [1..6]`)
4. **Theorem C (`m = 4` Complete Formula):** Checked `64` constructed `k`-colorings for `k in [1..16], q in [1..4]` on `[1, k*(4*q+3) - (k % 2)]`, plus exact symmetry-broken backtracking (only for the three listed instances) proving both feasibility at `n` and infeasibility at `n + 1` for `WS_4(1, 5) = 6`, `WS_4(1, 9) = 10`, and `WS_4(2, 5) = 14`.
