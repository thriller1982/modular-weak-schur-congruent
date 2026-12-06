# Lean 4 Kernel & Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.14.0` ([lean-toolchain](../lean-toolchain))
- **Dependencies:** Pure Lean 4 core (`Init` only; zero Mathlib, zero external Lake packages)
- **Audit Script:** [Audit.lean](../Audit.lean)

## Uncached Build Verification

The clean check removes only the checkout's verified `.lake` cache, preserves the manifest, disables Lake artifact-cache use for the build, and makes build warnings fatal:

```powershell
.\verify.ps1 -Clean
```

The two Lean commands in the verifier are:

```powershell
lake --no-cache --wfail build
lake env lean --trust=0 -j 1 Audit.lean
```

Trust level zero rechecks imported compiled declarations rather than trusting their correctness. The script requires exactly one summary for each of the 12 expected names and rejects any axioms outside the standard three-name allowlist. That is a dependency audit of the listed declarations, not a check of whether a natural-language claim matches a formal statement.

## `#print axioms` Output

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
```

## Source Hygiene Scan

The verifier recursively scans project `*.lean` files, including untracked sources, but not `.git` or `.lake`, for the case-sensitive tokens `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, and `ofReduceBool`. The current checkout has seven Lean files and zero matches. This textual check is a guardrail, not a substitute for kernel checking or the axiom audit.
