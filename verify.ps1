param(
    [switch]$Clean
)

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
$ParentEnterLean = Join-Path (Split-Path -Parent $RepoRoot) "Enter-Lean.ps1"

if (Test-Path $ParentEnterLean) {
    . $ParentEnterLean
}

Push-Location $RepoRoot
try {
    if ($Clean -and (Test-Path ".lake")) {
        Write-Host "[1/4] Removing .lake cache for clean build..."
        Remove-Item -Recurse -Force ".lake"
    } else {
        Write-Host "[1/4] Building Lean 4 library..."
    }

    & lake build
    if ($LASTEXITCODE -ne 0) { throw "lake build failed with exit code $LASTEXITCODE" }

    Write-Host "[2/4] Running #print axioms audit (Audit.lean)..."
    $auditOut = & lake env lean Audit.lean 2>&1
    if ($LASTEXITCODE -ne 0) { throw "lake env lean Audit.lean failed with exit code $LASTEXITCODE" }
    $auditOut | ForEach-Object { Write-Host $_ }

    foreach ($line in $auditOut) {
        if ($line -match "sorryAx|ofReduceBool|native_decide") {
            throw "Forbidden axiom or tactic artifact detected: $line"
        }
    }

    Write-Host "[3/4] Scanning Lean source files for sorry / custom axioms / native_decide..."
    $leanFiles = @(Get-Item "*.lean") + @(Get-ChildItem "ModularWeakSchur\*.lean")
    $bad = Select-String -Path $leanFiles -Pattern "\bsorry\b|\baxiom\b|native_decide|ofReduceBool"
    if ($bad) {
        $bad | ForEach-Object { Write-Host $_ }
        throw "Forbidden Lean keyword found in source files."
    }
    Write-Host "Source scan clean (0 matches)."

    Write-Host "[4/4] Running independent Python numerical verification..."
    & python scripts/verify_numerical.py
    if ($LASTEXITCODE -ne 0) { throw "scripts/verify_numerical.py failed with exit code $LASTEXITCODE" }

    Write-Host "ALL VERIFICATION CHECKS PASSED."
}
finally {
    Pop-Location
}
