param(
    [Parameter(Mandatory = $true)]
    [string]$Target,
    [string]$ProjectId,
    [string]$RootClaim = "CLAIM-ROOT",
    [string]$TargetClaim = "CLAIM-TARGET",
    [string]$LegacyGraph,
    [string]$Normalization = "project-canonical",
    [ValidateSet("formalization", "certificate", "sat", "script")]
    [string[]]$AllowedCheckKind,
    [string[]]$ForbiddenInputPrefix,
    [ValidateSet("off", "audit", "enforce")]
    [string]$SemanticInterfaceMode = "enforce",
    [switch]$DryRun
)

$ErrorActionPreference = "Stop"
$Arguments = @(
    "$PSScriptRoot\install.py",
    "--target", $Target,
    "--root-claim", $RootClaim,
    "--target-claim", $TargetClaim
    "--semantic-interface-mode", $SemanticInterfaceMode
)
if ($ProjectId) {
    $Arguments += @("--project-id", $ProjectId)
}
if ($LegacyGraph) {
    $Arguments += @("--legacy-graph", $LegacyGraph, "--normalization", $Normalization)
}
foreach ($Kind in $AllowedCheckKind) {
    $Arguments += @("--allowed-check-kind", $Kind)
}
foreach ($Prefix in $ForbiddenInputPrefix) {
    $Arguments += @("--forbidden-input-prefix", $Prefix)
}
if ($DryRun) {
    $Arguments += "--dry-run"
}
python @Arguments
exit $LASTEXITCODE
