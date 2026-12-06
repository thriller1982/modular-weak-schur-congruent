# Lean 4 Kernel and Axiom Audit

- Toolchain: [Lean 4.14.0](../lean-toolchain), commit `410fab728470`.
- Dependencies: Lean core `Init` only; no Mathlib or external Lake package.
- Audit entry: [Audit.lean](../Audit.lean).

## Reproduction

```powershell
.\verify.ps1 -Clean
```

The verifier removes only the checkout's checked `.lake` cache, preserves the manifest, disables Lake artifact-cache use, treats build warnings as errors, and runs a single Lean worker. It then executes `lake env lean --trust=0 -j 1 Audit.lean`, checks exactly the 29 expected declarations against the standard-axiom allowlist, and runs Python's independent finite checks.

## Observed axiom output

```text
'ModularWeakSchur.egz_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.egz' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.extremal_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.extremal_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws_upper_congruent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws_exact_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws_exact_half_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws_exact_l_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.mod4_extremal_odd_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws4_upper_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws4_lower_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws4_exact_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.modFive_extremal_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_lower_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_concat' depends on axioms: [propext, Quot.sound]
'ModularWeakSchur.ws5_upper_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_exact_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_exact_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_exact_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_exact_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws5_exact_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.weakSchurSol_iff_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.weakSchurSol_iff_of_residue_pattern' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.transport_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.periodic_pump_of_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.periodicColoringResidueStep_to_shift' depends on axioms: [propext, Quot.sound]
'ModularWeakSchur.ws_eventually_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws_mod_one_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularWeakSchur.ws_eventually_periodic_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope and self-audit

- `ws5_exact_all` proves the exact value using the original `IsModularWeakSchur` predicate: feasibility at the proposed endpoint and infeasibility at the next integer. Both parameters are positive; the case `q = 0` is governed by the existing `ws_exact_l_one`.
- `modFive_extremal_profile` proves the necessary classification. The converse and the exact count `20q+10` are in the mathematical text, not separate kernel claims.
- `ws_eventually_periodic` covers fixed `m ≥ 2` and `k ≥ 1`, with the same offset for `q` and `q+m` past a threshold. `ws_eventually_periodic_positive` also covers `m = 1`, using `ws_mod_one_exact`; it does not assert a minimal period or a computable threshold.
- The proof uses distinct elements, not necessarily distinct residues. The bounded complement theorem reserves the designated right-hand element, and transports residue multiplicities with distinct positions.
- The 20 literal Lean templates and JSON data were compared entry by entry. Lean checks the finite template conditions by reduction and proves the affine lift for all `q`; the separately bounded Python tests are not evidence of an unbounded recurrence.
- The 14 project Lean files are scanned recursively (excluding `.git` and `.lake`) for `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, and `ofReduceBool`. The source scan supplements, but does not replace, kernel and dependency checks.
