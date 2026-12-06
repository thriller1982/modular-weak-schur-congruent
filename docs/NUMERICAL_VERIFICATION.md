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
[Periodicity] 66 exact small values, 30 q-shift comparisons; confirmed m=3, k=2, q=1 is a preperiod exception: PASS
[Mod 5] 20 affine certificates structurally replayed, 1200 finite lower-bound profiles (24600 rows), 40 actual colorings cross-checked
[Mod 5] q=1..5: exact maximal profiles and single-color cap exhausted; k=1,2,3 upper endpoints excluded: PASS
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


## Modulus-five checks and their proof boundary

- **Twenty affine templates:** Four color counts $k\in\{3,4,6,7\}$ and five bases $b\in\{1,2,3,4,5\}$, with $q=b+5t$. Each pair $(A,B)$ is checked for nonnegative entries, exact baseline residue inventories, row and column sums of $B$, and support conditions that preserve the row criteria. These finite checks concern the explicit certificate data. The all-$t$ conclusion is a mathematical affine-lifting argument.
- **Independent finite cross-checks:** The original research run checked 1,200 constructed colorings ($1\le q\le30$, $1\le k\le40$) and tested small extremal and three-color cases with a complement-multiset checker. These checks do not prove the unbounded upper bounds and were not used to infer periodicity.
- **Eventual periodicity, finite cross-check:** Independently computed 66 exact values for m=2 (q=1..5) and m=3 (q=1..6), with k=1..6. There are 30 comparisons of q against q+m: m=2 with q=1..3 and m=3 with q=2..3, each at six color counts. In those comparisons the prefix length increases by k*m*m. For m=3, k=2 the offset is 0 at q=1 and 1 at q=4; the unrestricted period from q=1 is false. The general eventual statement is not inferred from these finite cases.

The same verifier command above also checks the modulus-five work, reading [the twenty machine-readable templates](../scripts/mod5_certificates.json). It checks 1,200 lower-bound residue profiles, independently materializes 40 actual colorings, and runs small exact exclusions for $k=1,2,3$. See the [extension proof and every affine template](MODULUS_FIVE_AND_PERIODICITY.md).
