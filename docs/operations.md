# Operations

## Import

```powershell
.\scripts\import.ps1 -Target <project> -ProjectId project-id
```

The import refuses collisions and creates a minimal open graph. Run:

```powershell
<project>\proof-engine.ps1 check
```

## Migrate copied infrastructure

For an existing schema-v3 graph, run the import adapter first in dry-run mode:

```powershell
.\scripts\import.ps1 -Target <project> `
  -ProjectId project -LegacyGraph <project>\research\proof-graph.json `
  -TargetClaim CLAIM-EXACT-TARGET -Normalization project-canonical-v1 `
  -DryRun
```

Run the same command without `-DryRun` to write the runtime and project data.
The migration receipt and byte-exact source snapshot live under
`.proof-engine/migration/`. The adapter rejects legacy earned edges and does
not delete the source infrastructure; cleanup happens only after the new build
passes and the exact deletion list has been reviewed.

## Build

```powershell
.\proof-engine.ps1 build
```

This runs static proof-engine gates, replays candidate/earned checks, verifies
the documentation contract, and executes every step in
`.proof-engine/build.json`. Commands are arrays and never run through a shell.

Registered checks and build scripts are trusted project inputs and inherit
the caller's OS permissions and environment. The working directory restricts
path resolution, not filesystem or network permissions; the engine provides
process lifetime/resource controls, not an OS sandbox.

## Guarded Lean builds

Do not start `lean` or `lake` directly in a project with a configured Lean
development graph. First freeze the evidence-bound semantic plan, then build
one dependency-ready entity by its immutable folder manifest:

```powershell
.\proof-engine.ps1 lean plan freeze --root-entity ENT-PROJECT-TARGET
.\proof-engine.ps1 lean frontier
.\proof-engine.ps1 lean install-compiler-hook
.\proof-engine.ps1 lean work claim `
  --entity ENT-NEXT-READY-GATE --agent-id reviewer-17 --mode review
.\proof-engine.ps1 lean attest `
  --entity ENT-NEXT-READY-GATE `
  --agent-id reviewer-17 --reviewer reviewer-17 `
  --fresh-agent-simulation "Independently reconstructed every declared input, recipe step, dependency, and exact Gate conclusion from the frozen contract." `
  --failure-probe "Removed each dependency and changed the carrier and conclusion; every mutation exposed a missing input or contract mismatch." `
  --black-box-audit "Matched every proof action and output to a pinned declaration, semantic component, or declared dependency with no hidden premise."
.\proof-engine.ps1 lean work claim `
  --entity ENT-NEXT-READY-GATE --agent-id implementer-17 --mode kernelization
.\proof-engine.ps1 lean build `
  --entity ENT-NEXT-READY-GATE --agent-id implementer-17
```

Default review records use declared local IDs. The attestation command releases
the review claim; a distinct declared implementation or verification owner
then claims kernelization. These IDs record separation but are not external
identity authentication. A project that explicitly disables
`independent_review_policy` with a nonblank reason may claim kernelization
directly and is labeled as review-opted-out.

Claim, checkpoint, release, and kernel promotion are mandatory Git milestones.
The engine commits only the exact owned gate directory (or the folder prefixes
declared by a decomposition claim), using a temporary index so unrelated staged
or unstaged files remain outside the commit. Claiming preserves pre-existing
owned work as a baseline; releasing cannot discard uncommitted owned files.
For a long-running task, seal an intermediate checkpoint explicitly:

```powershell
.\proof-engine.ps1 lean work milestone `
  --entity ENT-NEXT-READY-GATE --agent-id agent-17 `
  --message "proof: checkpoint normalized frequency transport"
```

The commit and exact scope are recorded in
`.proof-engine/data/lean-git-milestones.json`. Git `HEAD` advances through a
compare-and-swap, so a concurrent commit forces the caller to retry from the
new parent rather than losing either line's work.

For a gate verified before mandatory milestones existed, create the missing
recovery commit without replaying Lean:

```powershell
.\proof-engine.ps1 lean work backfill-kernel-milestone `
  --entity ENT-LEGACY-GREEN --agent-id consistency-owner
```

Backfill requires a current kernel receipt, pinned source/check bytes, and a
fresh canonical importable artifact. It commits only the exact gate scope and
does not grant evidence. Coverage also reports staged, unstaged, and untracked
gate files as claimed, unclaimed, kernel-only drift, or unregistered paths.
The pre-commit hook rejects direct commits containing `ProofEngineGates` paths;
use the lifecycle commands so every gate change has ownership and a milestone.

The graph, semantic-plan, dependency-frontier, minimal-proof-cone, and syntax
checks finish before the subprocess is created. A failed check therefore
consumes no Lean build slot. The command and cwd come from the frozen
`gate.json`; an Agent cannot choose a broader target at build time. Static
source filling may proceed in parallel, but only entities whose dependencies
are kernel-only may compile or promote.

Execution-ready unmaterialized composites use the exact fenced Gate signature
from their WORKCARD as the claim artifact, subject to the same current
adversarial attestation and frozen-contract checks as atomic leaves. This
avoids an Entry-before-claim deadlock without weakening semantic admission.

The claim pins only the target's transitive semantic closure. Before deciding
whether another worker's edit invalidates local work, inspect it explicitly:

```powershell
.\proof-engine.ps1 lean work drift `
  --entity ENT-NEXT-READY-GATE --agent-id agent-17
```

`AMBIENT-DRIFT` is an unrelated manifest/component edit or a compatible global
refreeze and does not block the focused pre-build gate. `TRUE-DRIFT` names the
changed target, dependency, expansion action, or semantic component inside the
claim closure and must be reviewed before work continues. Registry reads retry
concurrent atomic replacement, while refreeze and mutation commands serialize
their publication under the project lock.

Each entity workcard under `.proof-engine/generated/lean-workcards/` preserves
the exact paper-backed proof recipe across context compaction. Every recipe
step names its inputs, transformation, output, side conditions, and pinned
reference. When the registered formalization check covers every folder source:

```powershell
.\proof-engine.ps1 lean verify `
  --entity ENT-NEXT-READY-GATE --check CHECK-GATE --agent-id implementer-17
```

Promotion pins a kernel receipt and changes the next frontier; editing the
manifest instead invalidates the frozen plan.

`proof-engine lean init --install-hook` also installs `.githooks/pre-commit`
and sets `core.hooksPath`. The hook performs the staged version of the same
check and blocks orphan or import-only Lean additions.

Use `--git-root PATH` when the Lean project is a canonical nested Git
repository. `lean install-compiler-hook` installs user-level guarded launchers:
raw `lean`, `lake`, and `lake env lean` attempts below a managed project stop
before compiler startup. The manifest build command is the sole permit and its
environment variable is scoped to that subprocess. Parsed source is cached by
SHA, and unchanged gate builds perform one focused scan rather than two full
tree scans.

## Register an edge and evidence

The CLI can create graph nodes and evidence records. The JSON files remain the
source of truth and are designed for code review.

```powershell
.\proof-engine.ps1 edge activate EDGE-TARGET --owner task-17
.\proof-engine.ps1 reference pin REF-1 --edge EDGE-TARGET `
  --path evidence\paper.txt --locator "Theorem 3.2" --anchor "Theorem 3.2" `
  --contract evidence\theorem-3.2-contract.json
.\proof-engine.ps1 checker register CHECK-1 --edge EDGE-TARGET `
  --kind formalization --input lean\Main.lean --input evidence\paper.txt `
  --input evidence\theorem-3.2-contract.json `
  --input evidence\binding-contract-map.json `
  --forbidden-token sorry --forbidden-token admit `
  --command lake env lean lean\Main.lean
```

Then register the exact binding, strength review, scope review, resource
consumption, and route fingerprint. The binding uses
`--reference-contract-manifest evidence\binding-contract-map.json`; that
manifest maps every source requirement as exact, stronger, or through an
already reachable bridge claim. `proof-engine --help` and each subcommand's
`--help` show the complete arguments.

## Promote

```powershell
.\proof-engine.ps1 edge candidate EDGE-TARGET
.\proof-engine.ps1 edge kernel-bind EDGE-TARGET --entity-id ENT-PROJECT-TARGET
.\proof-engine.ps1 edge review EDGE-TARGET `
  --reviewer-id reviewer-stable-id `
  --artifact evidence\EDGE-TARGET-independent-review.json
$manifest = .\proof-engine.ps1 transition prepare EDGE-TARGET
.\proof-engine.ps1 transition apply $manifest
```

Preparation performs static gates and captures exact state hashes. Apply
rejects any intervening graph or evidence drift, reruns the checker, commits the
receipt and generated views, then commits the reachability-bearing graph last.

## Update

```powershell
.\proof-engine.ps1 update
```

The configured GitHub release is resolved with the authenticated `gh` CLI.
If a managed runtime file was edited locally, the update aborts with the exact
conflict. Project data is not touched.

## Recovery

- A stale prepared transition can be discarded and prepared again.
- A failed apply leaves the edge candidate and target reachability unchanged.
- If an old review claim remains after policy migration, release it with
  `lean work release --entity ENTITY --agent-id OLD-OWNER`. Under the default
  policy, acquire a fresh review claim and attest before a distinct owner claims
  kernelization. Under an explicit review opt-out, the implementation owner may
  claim kernelization directly.
- A stale lock is reclaimed only after its age threshold and a dead local PID
  are both established.
- Generated status files may be regenerated with `proof-engine render`.
- Never mark an edge earned by hand; a missing receipt is a failed audit.
