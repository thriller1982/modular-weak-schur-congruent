# Independent Numerical Verification Report

All numerical checks are implemented in [verify_numerical.py](../scripts/verify_numerical.py) using standard Python 3 (no Lean bindings or shared proof artifacts).

## Execution Command

```powershell
python scripts/verify_numerical.py
```

## Observed Output

```text
[Theorem A - Exhaustive Multisets] Verified 1279 residue-count multisets across (m,q) small cases: PASS
[Theorem A - Grid (m=2..12, q=1..4)] Verified 44 maximal profiles and blocked extensions: PASS
[Theorem B - Exact Constructions] ws_exact_dvd=63, ws_exact_half_even=36, ws_exact_l_one=48: PASS
[Theorem C - Mod 4 Constructions (k=1..16, q=1..4)] Verified 64 explicit colorings: PASS
  Exact backtracking WS_4(1, 5): n=6 feasible=True, n+1=7 infeasible=True
  Exact backtracking WS_4(1, 9): n=10 feasible=True, n+1=11 infeasible=True
  Exact backtracking WS_4(2, 5): n=14 feasible=True, n+1=15 infeasible=True
ALL NUMERICAL CHECKS PASSED.
```

## Scope Summary

1. **Theorem A (Exhaustive Multiset Search):** Exhaustively enumerated `1,279` residue-count compositions across `(m, q)` pairs `{(2,1), (2,2), (2,3), (3,1), (3,2), (4,1), (4,2), (5,1)}` without pruning, confirming that a weakly `(qm+1)`-sum-free multiset mod `m` exists at size `extremalSize m (q*m+1)` and no weakly `(qm+1)`-sum-free multiset exists at size `extremalSize m (q*m+1) + 1`.
2. **Theorem A (Maximal Profile Grid):** Checked all `44` pairs `m in [2..12]`, `q in [1..4]`, verifying via exact bitmask DP that the canonical profile of size `extremalSize m (q*m+1)` is weakly `(qm+1)`-sum-free and every single-element extension across all `m` residue classes yields a weak Schur solution.
3. **Theorem B (Multi-Color Exact Families):** Independently executed the residue-packing color assignment on `[1..n]` and checked every color class via exact subset-sum DP across:
   - `ws_exact_dvd`: `63` parameter triples (`m in [2..8], q in [1..3], s in [1..3]`)
   - `ws_exact_half_even`: `36` parameter triples (`t in [3..6], r in [0..2], s in [1..3]`)
   - `ws_exact_l_one`: `48` parameter pairs (`m in [1..8], k in [1..6]`)
4. **Theorem C (`m = 4` Complete Formula):** Checked `64` constructed `k`-colorings for `k in [1..16], q in [1..4]` on `[1, k*(4*q+3) - (k % 2)]`, plus exact symmetry-broken backtracking proving both feasibility at `n` and infeasibility at `n + 1` for `WS_4(1, 5) = 6`, `WS_4(1, 9) = 10`, and `WS_4(2, 5) = 14`.
