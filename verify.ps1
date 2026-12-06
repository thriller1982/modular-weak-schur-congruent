param([switch]$Clean, [string]$Python)

$ErrorActionPreference = 'Stop'
$Root = (Resolve-Path -LiteralPath $PSScriptRoot).ProviderPath
$Link = [System.IO.FileAttributes]::ReparsePoint
if ((Get-Item -LiteralPath $Root -Force).Attributes -band $Link) {
    throw 'Run this script from a real checkout, not a symlink or junction.'
}

# Walk without crossing reparse points, rejecting links to project sources or
# links anywhere inside a cache selected for removal.
function Get-CheckedFiles($Directory, [switch]$Cache) {
    $dirs = New-Object 'System.Collections.Generic.Stack[string]'
    $dirs.Push($Directory)
    while ($dirs.Count -gt 0) {
        foreach ($entry in Get-ChildItem -LiteralPath ($dirs.Pop()) -Force) {
            if (!$Cache -and $entry.Name -in @('.git', '.lake')) { continue }
            if ($entry.Attributes -band $Link) {
                if ($Cache -or $entry.PSIsContainer -or $entry.Extension -eq '.lean') {
                    throw "Refusing to traverse link/reparse point: $($entry.FullName)"
                }
                continue
            }
            if ($entry.PSIsContainer) { $dirs.Push($entry.FullName) }
            elseif (!$Cache -and $entry.Extension -eq '.lean') { $entry }
        }
    }
}

function Remove-ProjectCache {
    $expected = Join-Path $Root '.lake'
    # Listing the parent detects a dangling cache link as well.
    $cache = Get-ChildItem -LiteralPath $Root -Force | Where-Object { $_.Name -ceq '.lake' }
    if ($null -eq $cache) { return }
    if (!$cache.PSIsContainer -or ($cache.Attributes -band $Link)) {
        throw 'Refusing to remove .lake: not a real project cache directory.'
    }
    $resolved = (Resolve-Path -LiteralPath $expected).ProviderPath
    if ($resolved -cne $expected -or $cache.FullName -cne $expected) {
        throw "Refusing to remove unexpected path: $resolved"
    }
    Get-CheckedFiles $resolved -Cache
    Write-Host "Removing project cache: $resolved"
    Remove-Item -LiteralPath $resolved -Recurse -Force
}

function Find-PythonInterpreter {
    if ($Python) {
        return (Get-Command -Name $Python -CommandType Application | Select-Object -First 1).Source
    }
    $onWindows = $env:OS -eq 'Windows_NT'
    $commands = @(Get-Command -Name python3, python -CommandType Application -All -ErrorAction SilentlyContinue)
    foreach ($exe in $commands) {
        # Microsoft Store aliases can try to install/update Python rather than run it.
        if (!$onWindows -or $exe.Source -notmatch '[\\/]WindowsApps[\\/]') { return $exe.Source }
    }
    if ($onWindows -and $env:LOCALAPPDATA) {
        $managedRoot = Join-Path $env:LOCALAPPDATA 'Python'
        if (Test-Path -LiteralPath $managedRoot -PathType Container) {
            $managed = Get-ChildItem -LiteralPath $managedRoot -Directory -Filter 'pythoncore-3.*' |
                Where-Object { Test-Path -LiteralPath (Join-Path $_.FullName 'python.exe') -PathType Leaf } |
                Sort-Object Name -Descending | Select-Object -First 1
            if ($managed) { return (Join-Path $managed.FullName 'python.exe') }
        }
    }
    throw 'No installed interpreter found. Pass -Python with the full path to an installed Python 3 executable.'
}

$EnterLean = Join-Path (Split-Path -Parent $Root) 'Enter-Lean.ps1'
if (Test-Path -LiteralPath $EnterLean -PathType Leaf) { . $EnterLean }
$oldThreads = $env:LEAN_NUM_THREADS
$env:LEAN_NUM_THREADS = '1'
Push-Location -LiteralPath $Root
try {
    Write-Host '[1/4] Scanning project Lean sources (excluding .git and .lake)...'
    $leanFiles = @(Get-CheckedFiles $Root)
    if (!$leanFiles.Count) { throw 'No Lean source files found.' }
    $hits = Select-String -LiteralPath $leanFiles.FullName -CaseSensitive -Pattern '\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool)\b'
    if ($hits) {
        $hits | ForEach-Object { Write-Host $_ }
        throw 'Forbidden Lean keyword or artifact found in project sources.'
    }
    Write-Host "Source scan clean ($($leanFiles.Count) files, 0 matches)."

    Write-Host '[2/4] Building the project with Lean 4.14.0...'
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '^Lean \(version 4\.14\.0,') {
        throw "Expected Lean 4.14.0, got: $version"
    }
    Write-Host $version
    if ($Clean) { Remove-ProjectCache }
    & lake --no-cache --wfail build
    if ($LASTEXITCODE -ne 0) { throw "Lake build failed with exit code $LASTEXITCODE." }

    Write-Host '[3/4] Rechecking with trust level 0 and checking the declared theorem allowlist...'
    $auditOut = & lake env lean --trust=0 -j 1 Audit.lean 2>&1
    if ($LASTEXITCODE -ne 0) {
        $auditOut | ForEach-Object { Write-Host $_ }
        throw "Audit.lean failed with exit code $LASTEXITCODE."
    }
    $expected = @(
        'egz_weighted', 'egz', 'extremal_upper', 'extremal_lower',
        'ws_upper_congruent', 'ws_exact_dvd', 'ws_exact_half_even', 'ws_exact_l_one',
        'mod4_extremal_odd_count', 'ws4_upper_odd', 'ws4_lower_all', 'ws4_exact_all',
        'modFive_extremal_profile', 'ws5_lower_seed', 'ws5_concat', 'ws5_upper_three',
        'ws5_exact_one', 'ws5_exact_two', 'ws5_exact_three', 'ws5_exact_ge_four', 'ws5_exact_all',
        'weakSchurSol_iff_complement', 'weakSchurSol_iff_of_residue_pattern', 'transport_slope',
        'periodic_pump_of_slope', 'periodicColoringResidueStep_to_shift', 'ws_eventually_periodic', 'ws_mod_one_exact', 'ws_eventually_periodic_positive'
    )
    $knownAxioms = @('propext', 'Classical.choice', 'Quot.sound')
    $seen = @()
    # Lean may wrap a long declaration's axiom list at the printer width.
    # Join only the recognized shape; every resulting summary is still
    # matched strictly and its names checked against the allowlists below.
    $auditText = ($auditOut | ForEach-Object { [string]$_ }) -join [Environment]::NewLine
    $auditText = [regex]::Replace(
        $auditText,
        "(?m)^'[A-Za-z0-9_.]+' depends on axioms: \[[A-Za-z0-9_.,\s]*\](?=\r?$)",
        { param($match) $match.Value -replace '\r?\n[ \t]*', ' ' }
    )
    foreach ($line in ($auditText -split '\r?\n')) {
        $str = ([string]$line).Trim()
        if (!$str) { continue }
        Write-Host $str
        if ($str -cmatch "^'ModularWeakSchur\.([A-Za-z0-9_]+)' depends on axioms: \[([^\]]*)\]$") {
            $name = $Matches[1]
            $axioms = @($Matches[2] -split ',\s*')
        } elseif ($str -cmatch "^'ModularWeakSchur\.([A-Za-z0-9_]+)' does not depend on any axioms$") {
            $name = $Matches[1]
            $axioms = @()
        } else {
            throw "Unexpected axiom audit output: $str"
        }
        if ($name -cnotin $expected -or $name -cin $seen) { throw "Unexpected or duplicate axiom summary: $name" }
        foreach ($ax in $axioms) {
            if ($ax -cnotin $knownAxioms) { throw ('Unexpected axiom for {0}: {1}' -f $name, $ax) }
        }
        $seen += $name
    }
    if ($seen.Count -ne $expected.Count) {
        $missing = $expected | Where-Object { $_ -cnotin $seen }
        throw "Missing axiom summaries: $($missing -join ', ')."
    }
    Write-Host "Allowed axiom dependencies confirmed for all $($seen.Count) declarations."

    Write-Host '[4/4] Running independent Python numerical verification...'
    $pythonExe = Find-PythonInterpreter
    & $pythonExe -B -I scripts/verify_numerical.py
    if ($LASTEXITCODE -ne 0) { throw "Numerical verification failed with exit code $LASTEXITCODE." }
    Write-Host 'ALL VERIFICATION CHECKS PASSED.'
}
finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $oldThreads
}
