# Release v2.0.0

## What is new

- `ws5_exact_all`: the exact modular weak Schur number modulo five for every positive color count and every positive congruent-regime parameter.
- `ws_eventually_periodic_positive`: for fixed positive modulus and color count, the excess is eventually invariant under a shift by the modulus in the congruent-regime parameter. This is an eventual period, not a claim of minimality.
- The artifacts include updated English and Chinese manuscripts, independent finite tests, and an Init-only Lean 4.14.0 proof with 29 declarations checked at trust level zero. The exact count of extremal modulus-five profiles is a mathematical result with finite numerical checks, not a separate Lean enumeration theorem.

## Verify

Run `./verify.ps1 -Clean` in PowerShell for a clean build, axiom audit and numerical checks. Compare the PDF and source archive digests with `SHA256SUMS.txt`.

Code is MIT; manuscripts and documentation are CC BY 4.0.
