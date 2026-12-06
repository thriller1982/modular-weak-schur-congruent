# Reproduction Guide

## 1. Environment

- **Lean Toolchain:** `leanprover/lean4:v4.14.0` (specified in [lean-toolchain](../lean-toolchain))
- **Dependencies:** Pure Lean 4 `Init` only (no Mathlib, no external Lake packages)
- **Python:** Python 3.x (standard library only, no third-party packages required)
- **LaTeX:** TeX / MiKTeX with `pdflatex` (English paper) and `xelatex` + `xeCJK` (Chinese paper, using Windows `SimSun` / `SimHei` / `FangSong` / `Microsoft YaHei UI`)

## 2. One-Command Full Verification

From the repository root (`modular-weak-schur-congruent`):

```powershell
.\verify.ps1
```

Pass `-Clean` to delete `.lake` before rebuilding from scratch:

```powershell
.\verify.ps1 -Clean
```

## 3. Manual Step-by-Step Commands

### Lean 4 Build & Axiom Audit

```powershell
. ..\Enter-Lean.ps1
Remove-Item -Recurse -Force .lake -ErrorAction SilentlyContinue
lake build
lake env lean Audit.lean
```

Expected: exit code `0`, zero warnings, and every audited theorem in [Audit.lean](../Audit.lean) prints only `[propext, Classical.choice, Quot.sound]`.

### Independent Numerical Verification

```powershell
python scripts/verify_numerical.py
```

### Rebuilding the Bilingual PDFs

```powershell
Set-Location paper
pdflatex -interaction=nonstopmode paper-en.tex
pdflatex -interaction=nonstopmode paper-en.tex
xelatex -interaction=nonstopmode paper-zh.tex
xelatex -interaction=nonstopmode paper-zh.tex
Copy-Item paper-en.pdf ..\, -Force
Copy-Item paper-zh.pdf ..\, -Force
```
