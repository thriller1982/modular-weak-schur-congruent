# Reproduction Guide

## Requirements

- Lean and Lake from Lean **4.14.0**, pinned in [lean-toolchain](../lean-toolchain). No external Lake packages or Mathlib.
- Python 3 (standard library only). Use a real installed executable rather than the Windows Store alias.
- For rebuilding the papers only: TeX with XeLaTeX, fontspec/Latin Modern for the English paper, and xeCJK plus the CJK fonts selected in [paper-zh.tex](../paper/paper-zh.tex).

## One-command verification (PowerShell)

From the repository root:

```powershell
.\verify.ps1 -Clean
# If Python is not found automatically:
.\verify.ps1 -Clean -Python 'C:\path\to\python.exe'
```

If an adjacent Enter-Lean.ps1 exists one level above the checkout, the script loads it; otherwise it uses lean and lake already available on PATH (for example via elan and the pinned toolchain). If a local setup script is present, inspect it before running. The verifier checks the Lean version and runs with one Lean worker.

-Clean removes only the checkout's .lake directory after verifying its location and refusing links or reparse points; it does not remove lake-manifest.json. Without -Clean, the build may reuse valid local products. Both modes disable the Lake artifact cache and make build warnings fatal. Expected last line: ALL VERIFICATION CHECKS PASSED.

## Manual commands

Start in a fresh checkout without a .lake cache, using the pinned toolchain:

```powershell
$env:LEAN_NUM_THREADS = '1'
lake --no-cache --wfail build
lake env lean --trust=0 -j 1 Audit.lean
python -B -I scripts/verify_numerical.py
```

Compare the Lean output with [the recorded axiom summaries](AXIOM_AUDIT.md). The one-command verifier also performs the recursive source scan and enforces the axiom allowlist. The same Python run verifies the twenty affine templates in [scripts/mod5_certificates.json](../scripts/mod5_certificates.json) and selected modulus-five cases. See [Numerical Verification](NUMERICAL_VERIFICATION.md) for what each check establishes, and [the extension report](MODULUS_FIVE_AND_PERIODICITY.md) for the all-parameter arguments. Isolated mode ignores Python environment variables; do not enable optimization because the numerical verifier requires assertions.

## Rebuilding the bilingual PDFs

From the checkout's paper directory, run the respective engine twice. The second pass resolves cross-references. Check the exit code of each invocation; the files are generated in that directory.

```powershell
Set-Location paper
xelatex -halt-on-error -interaction=nonstopmode paper-en.tex
xelatex -halt-on-error -interaction=nonstopmode paper-en.tex
xelatex -halt-on-error -interaction=nonstopmode paper-zh.tex
xelatex -halt-on-error -interaction=nonstopmode paper-zh.tex
```

The checked-in PDFs live at the repository root, not in this source directory.
After a successful build, review every page and copy the new PDFs to the root.
On the audited MiKTeX setup the Chinese build emits LaTeX release-compatibility
warnings from the installed CJK stack. The checked-in build had no missing
glyphs, undefined references, or overflowing boxes, and all fonts are embedded
with Unicode mappings.
