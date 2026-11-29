param([string]$Lean = 'lean')
$ErrorActionPreference = 'Stop'
$tool = (Get-Command $Lean -ErrorAction Stop).Source
$artifactDir = Join-Path ([IO.Path]::GetTempPath()) ('mixed-cycle-lean-' + [guid]::NewGuid())
[void](New-Item -ItemType Directory $artifactDir)
$previousSearch = $env:LEAN_PATH
Push-Location $PSScriptRoot
try {
    $version = (& $tool --version) -join ' '
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.8\.0[, ]') { throw "Expected Lean 4.8.0; detected $version" }
    Write-Output $version
    $env:LEAN_PATH = $artifactDir
    foreach ($module in @('Forest', 'OneCycle', 'MixedCycle', 'GeneralGraph')) {
        $log = & $tool -o (Join-Path $artifactDir "$module.olean") "$module.lean" 2>&1
        $code = $LASTEXITCODE
        $log | Write-Output
        if ($code -ne 0 -or (($log -join ' ') -match 'sorryAx|declaration uses .sorry.')) {
            throw "Proof check failed for $module"
        }
    }
    Write-Output "Checked all four modules. Compiled files are in $artifactDir"
}
finally {
    $env:LEAN_PATH = $previousSearch
    Pop-Location
}
