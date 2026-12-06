# Lean 4 Kernel & Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.14.0` ([lean-toolchain](../lean-toolchain))
- **Dependencies:** Pure Lean 4 core (`Init` only; zero Mathlib, zero external Lake packages)
- **Audit Script:** [Audit.lean](../Audit.lean)

## Uncached Build Verification

Before running the axiom check, the entire `.lake` build cache was deleted and rebuilt from scratch:

```powershell
. ..\Enter-Lean.ps1
Remove-Item -Recurse -Force .lake
lake build
lake env lean Audit.lean
```

Build result: exit code `0`, zero warnings, all 6 library modules (`Defs`, `EGZ`, `Extremal`, `MultiColor`, `ModFour`, root `ModularWeakSchur`) compiled cleanly.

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

Regex scan across `*.lean` and `ModularWeakSchur\*.lean` for `\bsorry\b|\baxiom\b|native_decide|ofReduceBool`:
- **0 matches** (`sorry`, custom `axiom`, `native_decide`, and `Lean.ofReduceBool` are completely absent).
