#!/usr/bin/env python3
"""
Independent finite checks for Modular Weak Schur Numbers.

A: Find witnesses at M and exhaust capped residue profiles at M+1 in eight
   small cases; check 44 explicit lower-bound profiles and rule out any
   coordinate increment (inclusion maximality, not a global upper bound).
B: Check constructed colorings for the three exact families on finite grids.
C: Check constructed colorings for k=1..16, q=1..4 and independently
   certify three small exact values by exhaustive backtracking.
"""

from typing import Dict, List, Optional, Tuple

if not __debug__:
    raise SystemExit("Verification requires assertions: do not use -O or PYTHONOPTIMIZE.")


def extremal_excess(m: int) -> int:
    if m <= 3:
        return 1
    if m == 4:
        return 2
    return m - 3


def extremal_size(m: int, q: int) -> int:
    return (q * m + 1) + extremal_excess(m)


def has_weak_schur_solution_exact(m: int, l: int, elems: List[int]) -> bool:
    """DP exact check whether elems contains distinct x_1,...,x_l, y with sum(x) ≡ y (mod m)."""
    n = len(elems)
    if n < l + 1:
        return False
    # Test each distinguished output using a subset DP on the remaining indices.
    for y_idx, y in enumerate(elems):
        target = y % m
        # dp[j] = bitmask of residues mod m achievable using j elements from elems \ {y}
        dp = [0] * (l + 1)
        dp[0] = 1  # residue 0
        for idx, x in enumerate(elems):
            if idx == y_idx:
                continue
            r = x % m
            for j in range(l - 1, -1, -1):
                mask = dp[j]
                if mask:
                    # cyclic shift of bitmask on m bits
                    shifted = ((mask << r) | (mask >> (m - r))) & ((1 << m) - 1) if r != 0 else mask
                    dp[j + 1] |= shifted
        if (dp[l] >> target) & 1:
            return True
    return False


def is_multiset_wsf(m: int, l: int, counts: Tuple[int, ...]) -> bool:
    """Exact check whether a residue-count tuple (c_0,...,c_{m-1}) is weakly l-sum-free mod m."""
    total = sum(counts)
    if total <= l:
        return True
    for y_res in range(m):
        if counts[y_res] == 0:
            continue
        target = y_res
        dp = [0] * (l + 1)
        dp[0] = 1
        for r in range(m):
            cnt = counts[r] - (1 if r == y_res else 0)
            for _ in range(cnt):
                for j in range(l - 1, -1, -1):
                    mask = dp[j]
                    if mask:
                        shifted = ((mask << r) | (mask >> (m - r))) & ((1 << m) - 1) if r != 0 else mask
                        dp[j + 1] |= shifted
        if (dp[l] >> target) & 1:
            return False
    return True


def verify_extremal_exhaustive_small() -> int:
    """Find a witness at M and rule out all profiles at M+1 in eight small cases."""
    cases = [
        (2, 1), (2, 2), (2, 3),
        (3, 1), (3, 2),
        (4, 1), (4, 2),
        (5, 1),
    ]
    checked = 0
    for m, q in cases:
        l = q * m + 1
        M = extremal_size(m, q)
        # Enumerate capped profiles: l+1 points in one residue force a solution
        # since l is congruent to 1 modulo m. No symmetry reduction is needed.
        def gen_compositions(target_sum: int, parts: int, cap: int):
            if parts == 1:
                if 0 <= target_sum <= cap:
                    yield (target_sum,)
                return
            for first in range(min(target_sum, cap) + 1):
                for rest in gen_compositions(target_sum - first, parts - 1, cap):
                    yield (first,) + rest

        found_M = False
        for tup in gen_compositions(M, m, l):
            checked += 1
            if is_multiset_wsf(m, l, tup):
                found_M = True
                break
        assert found_M, f"Failed to find WSF multiset of size {M} for m={m}, q={q}"

        # Exhaust all capped profiles at M+1 unless a counterexample is found.
        # Larger profiles would have a size M+1 subset, so no additional search is needed.
        found_M1 = False
        for tup in gen_compositions(M + 1, m, l):
            checked += 1
            if is_multiset_wsf(m, l, tup):
                found_M1 = True
                break
        assert not found_M1, f"Unexpected WSF multiset of size {M+1} for m={m}, q={q}!"
    return checked


def verify_extremal_lower_profiles_grid() -> int:
    """Check lower-bound profiles and inclusion maximality for m=2..12, q=1..4."""
    verified = 0
    for m in range(2, 13):
        for q in range(1, 5):
            l = q * m + 1
            M = extremal_size(m, q)
            if m <= 3:
                tup = (l, 1) + (0,) * (m - 2)
            elif m == 4:
                tup = (2 * q + 1, 1, 2 * q + 1, 0)
            else:
                tup = (q * m - 1, m - 1) + (0,) * (m - 2)
            assert sum(tup) == M
            assert is_multiset_wsf(m, l, tup), f"Lower bound profile failed for m={m}, q={q}"
            # Verify no superset obtained by incrementing any coordinate is WSF
            for r in range(m):
                tup_plus = list(tup)
                tup_plus[r] += 1
                assert not is_multiset_wsf(m, l, tuple(tup_plus)), (
                    f"Incremented tuple unexpectedly WSF for m={m}, q={q}, r={r}"
                )
            verified += 1
    return verified


def pack_color_from_spec(m: int, k: int, n: int, spec: List[List[int]]) -> List[int]:
    """Mirror Lean's packColor exactly on x in 1..n (returns 0-indexed color list for 1..n)."""
    coloring = [0] * (n + 1)
    for x in range(1, n + 1):
        r = x % m
        idx = (x - 1) // m
        rem = idx
        chosen = k - 1
        for c in range(k):
            if rem < spec[c][r]:
                chosen = c
                break
            rem -= spec[c][r]
        coloring[x] = chosen
    return coloring


def verify_coloring_valid(m: int, k: int, l: int, n: int, coloring: List[int]) -> None:
    classes: List[List[int]] = [[] for _ in range(k)]
    for x in range(1, n + 1):
        classes[coloring[x]].append(x)
    for c, cls in enumerate(classes):
        assert not has_weak_schur_solution_exact(m, l, cls), (
            f"Found monochromatic weak Schur sol in color {c} for m={m}, k={k}, l={l}, n={n}"
        )


def base_profile(m: int, q: int, j: int) -> int:
    if m <= 3:
        if j == 0:
            return q * m + 1
        if j == 1:
            return 1
        return 0
    if m == 4:
        if j == 0 or j == 2:
            return 2 * q + 1
        if j == 1:
            return 1
        return 0
    if j == 0:
        return q * m - 1
    if j == 1:
        return m - 1
    return 0


def verify_theorem_b() -> Tuple[int, int, int]:
    # Part 1: ws_exact_dvd
    dvd_count = 0
    for m in range(2, 9):
        for q in range(1, 4):
            for s in range(1, 4):
                k = s * m
                l = q * m + 1
                n = k * extremal_size(m, q)
                spec = [
                    [base_profile(m, q, (r + m - (c % m)) % m) for r in range(m)]
                    for c in range(k)
                ]
                col = pack_color_from_spec(m, k, n, spec)
                verify_coloring_valid(m, k, l, n, col)
                dvd_count += 1

    # Part 2: ws_exact_half_even
    half_count = 0
    for t in range(3, 7):
        m = 2 * t
        for r_param in range(0, 3):
            q = 2 * r_param + 1
            l = q * m + 1
            cap = (r_param + 1) * m - 1
            for s in range(1, 4):
                k = s * t
                n = k * extremal_size(m, q)
                spec = []
                for c in range(k):
                    s0 = 2 * (c % t)
                    spec.append([cap if (res == s0 or res == s0 + 1) else 0 for res in range(m)])
                col = pack_color_from_spec(m, k, n, spec)
                verify_coloring_valid(m, k, l, n, col)
                half_count += 1

    # Part 3: ws_exact_l_one
    l1_count = 0
    for m in range(1, 9):
        for k in range(1, 7):
            n = k * m
            spec = [[1 for _ in range(m)] for _ in range(k)]
            col = pack_color_from_spec(m, k, n, spec)
            verify_coloring_valid(m, k, 1, n, col)
            l1_count += 1

    return dvd_count, half_count, l1_count


def mod4_spec(k: int, q: int) -> List[List[int]]:
    s = k // 4
    rem = k % 4
    bal = [q, q + 1, q + 1, q]
    spec = []
    for c in range(k):
        if c < 4 * s:
            sh = c % 4
            spec.append([base_profile(4, q, (r + 4 - sh) % 4) for r in range(4)])
        else:
            if rem == 1:
                spec.append(list(bal))
            elif rem == 2:
                sh = c - 4 * s
                spec.append([base_profile(4, q, (r + 4 - sh) % 4) for r in range(4)])
            else:  # rem == 3
                idx = c - 4 * s
                if idx < 2:
                    sh = idx + 2
                    spec.append([base_profile(4, q, (r + 4 - sh) % 4) for r in range(4)])
                else:
                    spec.append(list(bal))
    return spec


def verify_theorem_c_constructions() -> int:
    count = 0
    for k in range(1, 17):
        for q in range(1, 5):
            l = 4 * q + 1
            n = k * (4 * q + 3) - (k % 2)
            spec = mod4_spec(k, q)
            col = pack_color_from_spec(4, k, n, spec)
            verify_coloring_valid(4, k, l, n, col)
            count += 1
    return count


def exact_ws4_backtrack(k: int, l: int, n: int) -> Optional[List[int]]:
    """
    Exact backtracking search (with symmetry breaking on first use of colors)
    to find a valid k-coloring of [1..n] for m=4, l, or return None if impossible.
    """
    classes: List[List[int]] = [[] for _ in range(k)]
    assign = [0] * (n + 1)

    def can_add(cls: List[int], x: int) -> bool:
        return not has_weak_schur_solution_exact(4, l, cls + [x])

    def dfs(x: int, max_used_color: int) -> bool:
        if x > n:
            return True
        limit = min(k - 1, max_used_color + 1)
        for c in range(limit + 1):
            if can_add(classes[c], x):
                classes[c].append(x)
                assign[x] = c
                if dfs(x + 1, max(max_used_color, c)):
                    return True
                classes[c].pop()
        return False

    if dfs(1, -1):
        return assign
    return None


def verify_theorem_c_exhaustive_small() -> List[Tuple[int, int, int, bool, bool]]:
    """Confirm exact optimality (n feasible, n+1 infeasible) via backtracking for small (k, q)."""
    cases = [(1, 1), (1, 2), (2, 1)]
    results = []
    for k, q in cases:
        l = 4 * q + 1
        n = k * (4 * q + 3) - (k % 2)
        sat_n = exact_ws4_backtrack(k, l, n) is not None
        unsat_n1 = exact_ws4_backtrack(k, l, n + 1) is None
        assert sat_n, f"Expected [1..{n}] feasible for WS_4({k}, {l})"
        assert unsat_n1, f"Expected [1..{n+1}] infeasible for WS_4({k}, {l})"
        results.append((k, q, n, sat_n, unsat_n1))
    return results


def main() -> None:
    ex_small = verify_extremal_exhaustive_small()
    print(f"[Theorem A - Eight Small Cases] {ex_small} profile trials: witnesses at M, exhaustive exclusion at M+1: PASS")

    grid_A = verify_extremal_lower_profiles_grid()
    print(f"[Theorem A - Grid (m=2..12, q=1..4)] Verified {grid_A} lower-bound profiles and blocked all one-coordinate increments: PASS")

    dvd_n, half_n, l1_n = verify_theorem_b()
    print(
        f"[Theorem B - Lower-Bound Constructions] ws_exact_dvd={dvd_n}, "
        f"ws_exact_half_even={half_n}, ws_exact_l_one={l1_n}: PASS"
    )

    thmc_n = verify_theorem_c_constructions()
    print(f"[Theorem C - Mod 4 Constructions (k=1..16, q=1..4)] Verified {thmc_n} explicit colorings: PASS")

    bt_res = verify_theorem_c_exhaustive_small()
    for k, q, n, sat_n, unsat_n1 in bt_res:
        print(f"  Exact backtracking WS_4({k}, {4*q+1}): n={n} feasible={sat_n}, n+1={n+1} infeasible={unsat_n1}")
    print("ALL NUMERICAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
