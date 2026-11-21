# Proof Engine Infrastructure

Registered mathematical prose can be made fail-closed with
`policy.source_text_integrity_policy`.  In `enforce` mode the configured text
suffixes are checked on every reference and check input for escape/control-byte
corruption; check inputs may additionally carry sorted `required_tokens`
canaries for load-bearing notation.

Proof Engine Infrastructure is a fail-closed, project-neutral package for
turning proof work into auditable claim-level evidence. Its public defaults are
project-neutral. Optional local profiles can load private instructions and
hash-pinned compatibility rules; see [local configuration](PERSONAL_CONFIGURATION.md).

Current release: `v2.6.1`

The engine deliberately separates two things:

- project data: claims, proof edges, references, checks, resources, routes, and
  reviews under `.proof-engine/`;
- managed runtime: the versioned engine copied into `.proof-engine/runtime/`.

Updating the runtime preserves mathematical project data. If a registered
check explicitly audits managed runtime source, the installer re-pins only
those managed-file inputs to the newly installed bytes and records every old
and new digest in `install.json`; project-owned inputs are never refreshed by
that migration.

## What is fail-closed

A target is closed only when it is reachable from declared root claims through
earned hyperedges. An edge cannot become earned by editing a status field. The
only promotion path is an atomic transition that freshly verifies:

1. graph and lifecycle validity;
2. pinned references when an edge cites external theorems;
3. machine/formalization checks;
4. source-signature contracts that enumerate every cited theorem hypothesis
   and require an exact, stronger, or already-earned bridge for each one;
5. exact claim bindings whose proof object, statement, canonical source,
   cited source snapshot, source contract, and mapping manifest are jointly
   pinned by a declared checker;
6. parent-to-child strength preservation;
7. scope review, including direct-target permission;
8. resource coverage, budgets, and unique consumption;
9. route fingerprints and negative-evidence bookkeeping.
10. branch-local death semantics: a failed method retires only its route;
    exhausting an edge or claim requires exact coverage plus pinned evidence.
11. immutable per-symbol definition gates: every mathematical letter/object
    has a unique source anchor, full semantic identity, dependency closure,
    and complete consumer contract.
12. schema-v2 claim guards: guarded equivalences name every nondegenerate and
    degenerate branch plus an adversarial counterexample, count bounds retain
    parameterized witness families, source references are hash-pinned by the
    verifying check, open obligations cannot be promoted as analytic outputs,
    and inventories may forbid retired definition IDs from re-entering their
    live transitive closure.
13. scoped analytic-output evidence: partial geometry, algebra, and finite
    formalizations default to `support-only`; projects may require an explicit
    `full-producer` scope before a check can discharge a proved
    predicate/principal-difference ledger entry.
14. bilateral predicate transitions: enforced routes bind source and target
    predicates separately on both actual and principal sides, so neither side
    of a centered object can be changed alone.
15. definition-contract revocation: disproved consumer contracts remain
    auditable but cannot count toward live definition coverage or block a
    semantically corrected checker with their obsolete identity hash.

Wholly project-produced proofs do not fabricate a literature dependency: an
edge may explicitly set `requirements.references=false`, use an empty binding
`reference_ids` array, and earn through its jointly pinned formalization or
certificate, statement, and canonical project source.

If any gate fails, graph reachability is unchanged.

## Immutable definition gates

File hashes and theorem signatures are not enough to prevent object drift. A
symbol such as `t`, `p`, `c`, or `d` can retain its spelling while changing
domain, endpoint convention, normalization, multiplicity, quantifier order,
or analytic role. `.proof-engine/data/definitions.json` provides a
separate fail-closed identity layer.

Each definition locks:

- one symbol inside one explicit namespace;
- kind, literal definition, domain, codomain, aliases, and dependencies;
- quantifier order, normalization, sign, endpoints, and multiplicity;
- one or more project-contained exact source anchors, each required to occur
  exactly once;
- an identity SHA-256 and a separately hash-pinned immutable seal receipt.

Definition IDs are append-only. The CLI intentionally has no refresh or
replace command. A genuinely changed definition requires a new ID and new
consumer contracts; changing registry text, source anchors, or seals causes
static `check` and `status` to fail.

A consumer contract names an `input-inventory` definition. Its
`definition_ids` and usage rows must exactly equal the inventory's transitive
dependency closure. Thus omitting one dependent letter is a gate failure, not
an informal review issue. Contracts are supported for edges, routes,
references, and checks, and pin the consumer's own semantic identity so a
later route/acceptance change cannot reuse an old definition surface.

For a clean rollback or replacement route, a schema-v2 inventory may set
`claim_guard.forbidden_dependency_ids` to a sorted list of immutable historical
definition IDs. The inventory still uses the ordinary complete transitive
closure; import and future validation fail if any forbidden definition is
reachable. This does not hide or prune dependencies: the route must construct a
new clean dependency spine that gates every live symbol without the retired
object.

Import one reviewed surface atomically:

```powershell
.\proof-engine.ps1 definition import --manifest definitions-import.json
.\proof-engine.ps1 definition list
```

The import creates immutable definition and contract seals and refuses every
existing ID. New projects and omitted policy blocks use `enforce`; an explicit
`audit` or `off` mode is a reduced-assurance compatibility choice. Enforced
projects may require exact edge/route IDs or lifecycle states.
It may also protect every future live route on selected edges and require
specific Reference Gate/check consumers, so registering a new route cannot
bypass an already sealed symbol surface.

For semantic corrections that every later positive route must retain, add a
`route_dependency_guards` entry under `definition_gate_policy`. Each entry
selects edge IDs and route lifecycle states and lists immutable definition IDs
that must occur in the union of the route's complete input-surface contracts.
An active, candidate, or earned route that bypasses (for example) a quotient
integrality guard, an arithmetic-slot no-go, or a corrected canonical target is
then rejected even if it supplies a different internally complete inventory.
An invalid historical edge whose acceptance itself used a wrong object or
coefficient can be listed in `revoked_edge_ids`. It remains present as
auditable history while every future activation, candidacy, or earned
transition is rejected before evidence can attach.
Analytic routes can additionally require a `predicate_transitions` ledger.
Every local actual-side enlargement or restriction must name the corresponding
principal predicate, the principal-difference obligation, its status, and its
producing checks. A candidate or earned route cannot carry an open principal
difference. This prevents a distribution theorem for an enlarged actual row
from being credited against the original principal.

Status surfaces are also fail-closed. `status` and `render` validate the live
graph, registries, hashes, bindings, and static evidence before displaying a
closure state; they cannot repeat a stored `CLOSED` label after a bound source
has drifted. Expensive checker commands are still replayed by `check --run`,
`build`, and the atomic earned transition.

For safe parallel work, every live edge has an exclusive normalized workspace,
and an owner may hold only one active edge. An earned intermediate must already
name at least one live downstream consumer, so parallel work cannot silently
produce an orphan that the global proof graph cannot schedule.

## Strict assertion evidence

Projects can configure imported inputs, positive derived conclusions, and
negative conclusions independently:

```json
{
  "policy": {
    "assertion_evidence_policy": {
      "root": {
        "required": true,
        "allowed_modes": ["declared-input", "machine"]
      },
      "positive": {
        "required": true,
        "allowed_modes": ["machine"]
      },
      "negative": {
        "required": true,
        "allowed_modes": ["machine"]
      }
    }
  }
}
```

The default root modes separate declared premises from proved imports.
`declared-input` pins the exact bytes and clause of a `declared-problem` or
`explicit-hypothesis` without claiming that it was proved. `machine` is used
for a `proved-import` and for every new positive deduction. Machine evidence
may name registered references as nested inputs, but every source, contract,
and mapping manifest must be pinned by every consuming check. A citation cannot
replace the new deduction that consumes it.

The policy also distinguishes an unresolved obligation from an asserted
result. Open, active, and unclaimed work may remain evidence-free because it
claims no mathematical conclusion. Required categories cover:

- every root consumed by a candidate or earned proof cone;
- every candidate or earned positive edge;
- every retired-edge exhaustion certificate;
- every exhausted-claim certificate.

Retired or superseded routes are administrative branch history. They are
validated if they carry an explicit reviewed record, but route retirement alone
is not mathematical negation and does not require machine assertion evidence.
Unused planning roots may remain unasserted until a live proof cone consumes
them.

Each asserted subject carries an `assertion_evidence` object that pins the
evidence-free subject hash and an exact statement file. The modes have distinct
roles:

- `declared-input` is admitted only for a `declared-problem` or
  `explicit-hypothesis` root. It pins a verbatim clause and claims no proof;
- `reference-gate` remains available only through an explicit compatibility
  policy. It includes a
  hash-pinned contract manifest
  whose exact reference set and conclusions match registered source-signature
  contracts. Every source requirement must be mapped text-exactly and occur in
  the pinned input statement;
- `machine` is mandatory for positive derived edges. Every listed
  formalization, SAT, certificate, or script check pins the exact statement and a
  machine-binding manifest. That manifest binds the subject hash, checks,
  nested Reference Gate inputs, and explicit object, scope, normalization,
  quantifiers, and conclusion. `check --run` and `build` replay the checks;
- `reviewed-artifact` is available only when a project's negative policy
  admits it. It pins the exact negative subject, statement, supporting files,
  reviewer, time, scope, and verdict. It can retire that exact route; it does
  not prove the target false or exhaust a broader route family unless that
  stronger negative subject is itself what was reviewed.

An assertion's exact statement must contain nonblank UTF-8 text. Retirement
and exhaustion evidence must contain bytes beyond whitespace; refresh cannot
repin an empty negative record. These minimum content checks do not judge the
truth or adequacy of the argument. Separate supporting data files can be empty
when the bound statement and substantive review explain their meaning.
Ordinary bindings also require a nonblank statement, a nonempty proof object
and canonical source. Strength, scope, resource-use and route evidence must
contain content. Registration, refresh and the final promotion gate enforce
these roles even for a script-only project. Empty checker inputs remain allowed.

With the policy enabled, guarded `lean build` also runs the strict static gate
before compiler startup. A prose no-go note, status label, unbound citation,
an unrelated green script, or a correct calculation over the wrong carrier or
normalization therefore cannot authorize a mathematical transition.
Use the polarity-aware policy object above to select explicit requirements.

### Sealed semantic interfaces

Sealed semantic interfaces bind a green checker to its mathematical edge.
A formalization or SAT command is machine evidence only after it is bound
to a hash-pinned `semantic_interface_manifest`. New projects default to:

```json
{
  "policy": {
    "semantic_interface_policy": {
      "mode": "enforce",
      "required_check_kinds": ["formalization", "sat"],
      "allowed_positive_reference_kinds": [
        "formal-library-exact",
        "machine-certificate-exact",
        "published-source-exact"
      ]
    }
  }
}
```

For Lean, the manifest freezes one interface module, one implementation module,
the exact output theorem and expected proposition names, every input claim as
either an explicit root hypothesis or an exact proved producer, every
Reference-Gate axiom, and the exact expected axiom surface. After
the registered build passes, Proof Engine creates its own isolated Lean query,
runs it with `--trust=0`, checks every declaration at its expected type, and
compares `#print axioms` with the declared inputs. An implementation that proves
the wrong carrier, silently omits an input theorem, adds an undeclared axiom, or
redefines the expected proposition cannot earn the edge merely because its own
wrapper prints success. `WORK.md` remains guidance; the frozen interface is the
machine authority.

For SAT, the existing SAT manifest is also the semantic manifest. It additionally
pins a human-reviewable interface file, the canonical mathematical problem, and
the exact input/output claim IDs. The existing SAT contract still pins the
encoder, instance, producer, output, decoder, verifier, and replay command. SAT
may prove an exact finite edge, but it may not smuggle an external theorem through
an untyped reference list or promote a finite instance to a uniform result.

A strict positive reference now binds three layers: an exact source extract and
statement, a reviewed source artifact, and a typed axiom in the same frozen Lean
interface consumed by the endpoint. Mutable project prose such as `WORK.md`,
status ledgers, or attack notes is not admitted as an external theorem source.
This is an operational separation of interface sealing from proof work, not a
cryptographic defense against a repository owner who maliciously rewrites every
pinned file and hash.

### Default strict graph-to-kernel closure

Omitted semantic, definition, kernel-composition,
assertion, and independent-review policies select strict checks. Empty objects are also
strict for semantic, definition, and kernel-composition policy. Assertion
policies must declare all three polarity objects, and independent-review policy
must declare `enabled`; malformed partial objects fail validation. Planning
states remain usable and report `OPEN`; strict evidence is required only when a
claim is asserted, an edge becomes a candidate, or an earned receipt is relied
on. Explicit compatibility opt-outs remain available, but status and receipts
carry a policy-reduced assurance label.

Every consumed root must state one role:

- `declared-problem` or `explicit-hypothesis`, with `declared-input` assertion
  evidence pinned by `claim assertion-declared`;
- `proved-import`, with `proved_import.entity_id` and
  `proved_import.close_declaration` naming an existing kernel-only Lean
  producer, plus machine assertion evidence for the imported theorem.

A Lean semantic input has one of these exact shapes:

```json
{
  "claim_id": "CLAIM-HYPOTHESIS",
  "mode": "root-hypothesis",
  "axiom_fqn": "Project.Interface.hypothesis",
  "expected_type_fqn": "Project.Interface.Hypothesis"
}
```

`root-hypothesis` is a conditional interface input and cannot close the default
strict kernel-composition path while it remains an opaque project axiom. For
strict closure, replace that input with a kernel-backed `proved-import` /
`proved-producer` receipt. A separately parameterized Lean theorem may be
kernel-valid, but this bridge does not promote the opaque `root-hypothesis` row
itself.

```json
{
  "claim_id": "CLAIM-PROVED",
  "mode": "proved-producer",
  "producer_entity_id": "ENT-PRODUCER",
  "declaration_fqn": "Project.Producers.proved",
  "expected_type_fqn": "Project.Interface.Proved"
}
```

For a non-root input, the second object also includes the unique
`producer_edge_id`. The mapped output entity must consume exactly its frozen
direct dependency entities in parser-derived `derived_dependencies`; manifest
membership alone is insufficient. A final target edge must map to a frozen Lean
root assembly, and its formalization check must be the check recorded by the
current kernel receipt.

The normal promotion order is:

```powershell
.\proof-engine.ps1 claim assertion-declared CLAIM-HYPOTHESIS `
  --statement evidence\problem-statement.md `
  --clause "exact clause occurring verbatim in the statement"
.\proof-engine.ps1 edge activate EDGE-TARGET --owner implementer-stable-id
# Register and attach definitions, the semantic formalization check, binding,
# route, scope, strength, resources, and machine assertion evidence.
.\proof-engine.ps1 edge candidate EDGE-TARGET
.\proof-engine.ps1 edge kernel-bind EDGE-TARGET --entity-id ENT-ROOT
.\proof-engine.ps1 edge review EDGE-TARGET `
  --reviewer-id reviewer-stable-id `
  --artifact evidence\EDGE-TARGET-independent-review.json
$pending = .\proof-engine.ps1 transition prepare EDGE-TARGET
.\proof-engine.ps1 transition apply $pending
```

The review artifact is JSON with exactly `schema_version`, `edge_id`,
`contract_sha256`, `implementer_id`, `reviewer_id`, `reviewed_at_utc`,
`verdict`, and a nonempty `findings` array. `verdict` is
`accepts-current-contract`; `contract_sha256` is the current
`edge_review_contract_sha256`, and `implementer_id` is the stable owner captured
when the edge became a candidate. Kernel binding must precede review so the
review hash covers the final `kernel_chain`.

Review IDs are local declared identities, not authenticated people or agents.
Accordingly the full label is
`machine-verified-declared-independent-review-recorded`; the record proves
hash-bound separation of two declared IDs. Lean attestation, kernelization
claim, preflight, promotion, and re-verification all reject the same declared
ID acting as reviewer and implementation/verification owner.

Harder or stronger intermediate lemmas are allowed when they preserve the
original target, object, assumptions, quantifiers, normalization, and
conclusion and the exact transport back to the original target is formalized
and consumed. Difficulty alone is never a rejection criterion. A failed route
is administrative branch history; it is not logical negation or mathematical
exhaustion without the separate exact machine-backed exhaustion contract.
For `edge retire` and `claim exhaust`, pass a fixed ISO-8601
`--certified-at` together with `--assertion-manifest`; that timestamp is part
of the subject hash and lets the machine binding be prepared before mutation.

### Solid research bases

The optional `paths.research_base` registry uses
`policy.research_base_policy.mode = "enforce"`. The registry names exactly one
open minimal frontier, classifies every graph edge and every route relative to
it, records the provenance of every root, and lists every permitted or
forbidden rewire. An earned edge is positive research knowledge only when its
classification is `kernel` and its formalization check is consumed by that
edge. External foundations may instead be exact admitted Reference Gates; a
citation can never prove a project-local bridge.

The route classes distinguish the primary minimal statement, equivalent
reparameterizations, strictly stronger sufficient programs, independent
alternatives, supporting reductions, branch-local negative evidence, and
historical records. Complete coverage is mandatory. Consequently an impressive
stronger route remains available without changing what the project reports as
its real mathematical difficulty.

Runtime updates never rewrite project data. A project that explicitly selects
`audit` continues to run with policy-reduced assurance while status lists
unsealed checks/reference defects. Omitted or empty semantic-interface policy
is enforced, and the definition, kernel-composition, assertion, and review
policies retain their documented strict defaults. There is no bulk migration
of old project data. A manifest that is present is always validated strictly,
even in audit mode. Checks retained only as dormant registry experiments do not
need manifests until an asserted edge actually consumes them.

### SAT as machine evidence

New mathematical projects accept either a `formalization` check or a `sat`
check on each positive edge. SAT is not admitted as a bare solver status. Its
SAT manifest is also the edge's exact machine-binding manifest and pins all of
the following by path and SHA-256: the mathematical statement, mathematical
input, encoder, encoded instance, producer/solver code, machine output,
decoder, verifier, and the manifest itself through the check registry. The
registered verifier command must receive both the verifier and manifest paths,
must exit zero, and must emit its exact registered success pattern.

A `sat` outcome requires a replayable model; an `unsat` outcome requires a
replayable proof certificate. The manifest separately binds object, scope,
normalization, quantifiers, and conclusion. Consequently, a model for one
finite instance cannot authorize a uniform theorem, and an UNSAT solver log
without a checked certificate cannot authorize any positive transition.

## One-command import

After installing the wheel, initialize a project without a source checkout:

```text
python -m proof_engine install --target <project> --project-id my-proof-project
python -m proof_engine --project <project> check
python -m proof_engine --project <project> status
```

The installed `proof-engine install` and `proof-engine-install` commands accept
the same options as the source importer, including graph import and updates.
An initial `check` passing means the empty evidence registries are consistent;
the initial target remains OPEN. It is not proof of the target.

From a checkout or curated source distribution:

For package development/rebuilding, install build tools with
`python -m pip install ".[build]"`. Runtime use requires Python 3.10 or later;
the build extra supplies the TOML reader on Python 3.10.

```powershell
.\scripts\import.ps1 -Target <project> -ProjectId my-proof-project
```

Or directly with Python:

```text
python scripts/install.py --target <project> --project-id my-proof-project
```

The importer creates `.proof-engine/`, a root `proof-engine.ps1` launcher, and
a minimal open claim graph. It refuses to overwrite unrelated files. The
managed launcher disables Python bytecode writes and installs a narrow
`.proof-engine/.gitignore`, so ordinary use does not pollute the imported tree
with runtime caches.

To import an existing graph, use the same importer. A dry-run validates the
complete graph without granting earned reachability:

```powershell
.\scripts\import.ps1 -Target <project> `
  -ProjectId my-proof-project `
  -LegacyGraph <project>\research\proof-graph.json `
  -TargetClaim CLAIM-EXACT-PROJECT-TARGET `
  -Normalization project-canonical-v1 `
  -AllowedCheckKind script,certificate `
  -ForbiddenInputPrefix formalization `
  -DryRun
```

Remove `-DryRun` to import. The adapter archives the input graph under
`.proof-engine/migration/`, translates claims and obligations, retains every
route fingerprint and failure reason, and deliberately imports zero earned
edges. Deleting superseded scripts is a separate, reviewable project step.

## Daily use

```powershell
.\proof-engine.ps1 check --run
.\proof-engine.ps1 build
.\proof-engine.ps1 status
.\proof-engine.ps1 render
```

## Lean development graph

Proof Engine can govern a Lean source tree before compilation.  Initialize it
once with the real module root and the canonical main-chain root:

```powershell
.\proof-engine.ps1 lean init `
  --lean-root lean4-formalization `
  --git-root lean4-formalization `
  --include "Example/**/*.lean" `
  --root-module Example.KernelRoot `
  --install-hook
.\proof-engine.ps1 lean install-compiler-hook
```

The scan writes a machine-readable module/declaration graph under
`.proof-engine/generated/`. New work is planned as one semantic entity per
folder under the configured `gate_units_root`. Each folder has a `gate.json`
which declares exactly one kind: `atomic`, `composite`, or `expansion`.
Atomic gates bind pinned existing declarations and a fully structured proof
recipe. Composite gates mechanically assemble kernel-only child gates.
Expansion gates record an unresolved paper action and cannot contain Lean
source or start a compiler; they must first be replaced by a reviewed child
DAG and a mechanical composite recipe. The plan can be frozen before any Lean
source exists. The complete folder contracts and examples are in
[`docs/lean-gate-manifest.md`](docs/lean-gate-manifest.md).

Schema 3 also binds every target object, scope, and normalization to a
canonical semantic component in
`.proof-engine/data/lean-semantic-components.json`. A basis theorem may claim
a component only when its actual Lean signature names that component's pinned
definition. Its semantic signature is checked in the opposite direction too:
every project-local object there must be a claimed component, a planned child
gate, or a root-reachable foundation with an independent consumer. A changed
carrier or normalization is legal only through an
explicit transport theorem whose signature names both source and target
components. This prevents a fixed-block theorem, an abstract surrogate, or a
renamed conclusion from being presented as the paper's uniform actual object.
Each semantic-profile role accepts either one component id or a sorted list;
multi-object targets therefore cannot hide a factor, carrier, or normalization
behind a single convenient label. When an execution gate is materialized, its
actual Lean interface dependency cone must contain every declared target
component, and every project-local declaration in that cone must terminate at
a registered component or declared child gate. The close theorem must repeat
the gate's binder telescope exactly; adding a proof hypothesis is not a close.
An attestation and a recipe cannot override these checks.
Unformalized expansion nodes may bind an exact pinned paper definition through
a reference component, but reference components are planning-only and are
rejected by atomic/composite nodes.
Register reusable definitions before writing a gate manifest:

```powershell
.\proof-engine.ps1 lean component add SEM-PROJECT-EXACT-SUM `
  --declaration Project.exactPaperSum `
  --definition "The literal finite sum displayed in Proposition 4.2." `
  --role object --role normalization
```

For a large project, `lean component add-batch --file components.json` accepts
a schema-1 `components` array containing the same Lean- or reference-backed
records. It resolves unchanged Lean declarations from the content-addressed
parse cache and verifies the exact source digest, so adding a payload does not
rescan an unchanged multi-thousand-file tree. New or edited declarations cause
one cache refresh. The batch validates every row before committing the registry
atomically. After an official component mutation, Proof Engine discovers the
exact live manifest consumers and reconciles unclaimed open consumers into the
compatibility lock, claim scopes, and generated views. An incomplete sibling
manifest cannot block an unrelated, internally valid payload. Active claims,
kernel receipts, correction nodes, and retired nodes are never silently
rebased; they remain fail-closed and are reported as scoped-plan blockers.

A canonical component may serve several roles. Repeating `component add`, or
including the same component id in a later batch, merges only new roles and
keeps the role array sorted and unique. The merge is accepted only when the
evidence kind, exact Lean declaration or pinned reference, declaration hash,
and mathematical definition are unchanged. Any identity drift fails instead
of silently changing what the component means.

When an atomic gate creates a semantic object or proves a semantic proposition
that does not yet exist in Lean, register it in a component batch with
`evidence_kind: gate-output-definition`, its `producer_entity_id`, exact
`planned_declaration`, and pinned paper `reference_id`. The component may be
introduced only by that producer's recipe and consumed only through the frozen
entity dependency. Kernel-only promotion is refused until the planned Lean
declaration actually materializes; this avoids both circular planning and a
reference-only execution loophole. A materialized output may be a new Lean
definition, or it may be the producer's exact close theorem. The theorem form
is accepted only when `planned_declaration` equals the producer's
`lean_contract.close_declaration`, the final recipe exposes that component, and
the theorem directly proves the producer Gate. An arbitrary theorem or the
unresolved Gate declaration itself is rejected, so no dummy definition or
wrapper is needed to register a proved bound. During official batch
registration, Proof Engine preserves each reviewed `planned_declaration`
exactly. One recipe step can introduce several helper definitions and a final
theorem, so the engine verifies recipe exposure and infers object, scope, and
normalization roles without guessing or changing identity. Missing producers,
undeclared recipe outputs, and semantically unused outputs are rejected at
write time instead of surfacing later during claim or build.

When an old output row genuinely must move to the same producer's current close
theorem, use the explicit transaction rather than editing the registry or
smuggling identity drift through a batch:

```powershell
.\proof-engine.ps1 lean component rebind-output SEM-PROJECT-OUTPUT `
  --to-producer-close
```

The command derives the destination from the producer contract, verifies that
the component is an exposed recipe output and semantic-profile member,
performs a compare-and-swap registry update, and reconciles only exact
consumers.

Whole-tree diagnostic scans isolate malformed registry rows instead of
discarding the complete registry. The bad row remains a fail-closed error and
all gates that consume it stay blocked, while unrelated valid components and
their lifecycle states remain visible. Replaying an exact reviewed component
payload may fill a missing mandatory identity field; it cannot replace a
nonempty declaration, producer, reference, hash, or definition.

`--git-root` supports a canonical nested Lean repository without creating a
parallel worktree. The user-level compiler hook places guarded `lean` and
`lake` launchers before the real executables. In any directory below a managed
project they refuse raw compilation before the compiler starts; only the
manifest-selected `lean build --entity` command receives a scoped permit.
Registered legacy focused checkers may instead call
`lean draft-build --module Exact.Module --memory 16384`. This compatibility
surface resolves that exact module below the configured `lean_root`, rejects
path-like or missing modules, and invokes Lake only with the standard
`--trust=0`, warnings-as-errors, memory, and quiet flags under the managed
compiler permit. Its project-local import closure is resolved in topological
order from tracked or unignored Lean sources, including cross-subproject
imports. Reusable `.olean` outputs are confined to the one Lake `lib/lean`
directory under an explicitly allowed artifact root. Each compiler process
runs inside the exact module source root and receives a relative input path,
so long canonical Windows project paths do not cross the legacy 260-character
file-opening boundary.

The compatibility builder hashes every local source and output in the focused
import DAG. A dependency is rebuilt before its importer when its source or
artifact changed, and that rebuild propagates transitively to the target.
Legacy artifacts without a hash receipt are reused only when their filesystem
timestamp is at least as new as the source; the successful run then records an
exact content receipt. Thus an existing `.olean` cannot silently mask a local
Reference-Gate or definition change.

Canonical Windows projects may set
`policy.lean_draft_build_path_map={"drive":"T:","target":"."}`. The engine
restores the fixed `subst` mapping when absent, fails if the drive points to a
different physical directory, and translates sources by relative path only;
it never copies or re-roots project data.
Outside managed projects the launchers pass through unchanged.

```powershell
.\proof-engine.ps1 lean plan freeze --root-entity ENT-TARGET
.\proof-engine.ps1 lean frontier
```

Freezing generates one persistent workcard per entity. The graph is not fixed
at its initial size: any target which still requires rereading a paper,
repository-wide theorem search, or a new mathematical lemma must be an
expansion gate. Its reviewed children are added as sibling gate folders and
the plan is refrozen. Agents may fill atomic folders in parallel, but
compilation is dependency ordered: an entity can start only after every entity
in `dependencies` is kernel-only. All compilation goes
through the manifest command, so no target or command is improvised at build
time:

```powershell
.\proof-engine.ps1 lean work claim `
  --entity ENT-EXAMPLE --agent-id agent-17 --mode kernelization
.\proof-engine.ps1 lean build `
  --entity ENT-EXAMPLE --agent-id agent-17
.\proof-engine.ps1 lean verify `
  --entity ENT-EXAMPLE --check CHECK-EXAMPLE --agent-id agent-17
```

Expansion actions use `--mode expansion --action EXPAND-ID`. Claims are
exclusive leases recording agent id, start, heartbeat, and expiry;
`lean work heartbeat`, `lean work list`, and `lean work release` renew,
inspect, and release them. Successful kernel-only verification releases its
kernelization claim automatically. The graph and frontier display active
owners so another agent cannot silently duplicate the same node.

Every ownership transition is also a scoped Git recovery boundary. Claiming a
node first commits any pre-existing changes inside that exact gate folder;
releasing it commits all remaining owned changes before the lease disappears;
and successful kernel verification commits the gate source plus its receipt
before publishing `kernel-only` status. A recursive decomposition claim uses
only its declared folder prefixes. Ambient sibling edits are never staged or
committed. Create an additional durable checkpoint without releasing work via:

```powershell
.\proof-engine.ps1 lean work milestone `
  --entity ENT-EXAMPLE --agent-id agent-17 `
  --message "proof: checkpoint exact example gate"
```

Milestone publication uses a temporary Git index, runs scoped whitespace
validation, and advances `HEAD` with a compare-and-swap. A concurrent commit
therefore fails safely instead of overwriting history. If the owned scope is
already clean, the current `HEAD` is recorded without creating an empty commit.
The audit trail lives in `.proof-engine/data/lean-git-milestones.json`.

Projects upgraded from a pre-milestone Proof Engine may already have valid
kernel receipts while their gate folder is still untracked. Backfill that
recovery boundary without replaying Lean:

```powershell
.\proof-engine.ps1 lean work backfill-kernel-milestone `
  --entity ENT-EXAMPLE --agent-id consistency-owner
```

The command accepts only a current `kernel-only` receipt whose source, check,
and importable artifact are still fresh, then commits exactly that gate folder
through the same temporary-index/CAS transaction. It cannot create or repair
kernel evidence.

For recursive decomposition, claim the parent target once and declare both
the entity-ID and folder containment boundaries:

```powershell
.\proof-engine.ps1 lean work claim `
  --entity ENT-LARGE-GATE --agent-id expansion-owner --mode decomposition `
  --entity-prefix ENT-LARGE-GATE- `
  --folder-prefix lean/ProofEngineGates/LargeGate
```

The parent may then move from `expansion` to `composite`, and descendants may
be added below those prefixes, without losing ownership. The mathematical
target, Gate declaration, and parent manifest path remain pinned. Existing
frozen dependencies outside the prefixes are sealed evidence, not writable
claim scope. Any path escape, target change, or overlap with another active
claim fails closed.

Once every child is explicit and the parent has a nonempty mechanical recipe,
finish the state transition through the claimed transaction rather than
editing `gate_kind` as an unowned metadata patch:

```powershell
.\proof-engine.ps1 lean work complete-decomposition `
  --entity ENT-LARGE-GATE --agent-id expansion-owner --to-kind composite
```

The transaction refreshes only the selected compatibility scope, commits the
claimed Git milestone, and advances the same warm owner toward kernelization.
No standalone review job is created. Atomic completions use `--to-kind atomic`
and may not retain semantic child dependencies.

`lean work coverage` is a lightweight resource-allocation view which does not
require a globally valid semantic scan. It reports direct claims, descendants
inherited from decomposition claims, partially claimed expansion actions,
unclaimed final-root work, invalid scopes, and ownership conflicts. `--json`
emits the machine-readable view, while `--root-only` suppresses auxiliary
entities; generated
`lean-work-coverage.json` and `.md` are refreshed automatically throughout the
claim lifecycle. Once a child becomes kernel-only, dependency-derived parent
states advance automatically. Lifecycle reporting exposes only two ordinary
work classes: `expansion-required` still needs recursive decomposition, while
all decomposed atomic/composite work belongs to kernelization. A small
`needs-correction` exception quarantines a genuinely wrong semantic contract
or invalid earned evidence. The parent still needs its own formalization check
before it can become kernel-only.

Coverage takes one porcelain Git snapshot and maps staged, unstaged, and
untracked files back to gate ownership. `DIRTY-UNCLAIMED`,
`DIRTY-KERNEL-ONLY`, and `DIRTY-UNREGISTERED` are scheduling defects rather
than invisible workspace state. Ordinary `git commit` is rejected when it
contains `ProofEngineGates` paths; gate changes must pass through claim,
milestone, release, verification, or the verified legacy backfill transaction.
Dirty paths are ownership/tool diagnostics and are never counted as proof
obligations or as semantic drift.

`lean frontier` and `lean status` are operational commands: they read the
manifest DAG, frozen lock, status, and claims without parsing the entire Lean
library. They continue to report useful ownership, readiness, drift, and
diagnostic information when unrelated manifests are malformed or the global
semantic generation is temporarily inconsistent. The generated
`lean-work-graph.mmd` and root-only `lean-work-frontier.mmd` use the same
lightweight snapshot. Use `lean frontier --strict` or `lean scan` when the
complete fail-closed semantic/source validation is required. Operational
degradation never grants build or kernel evidence.

`lean progress` prints the current final-root kernel-only fraction, remaining
atomic/composite/existing-producer/expansion counts, active ownership, and the
two real work queues. `lean progress --watch` refreshes
the same view continuously; `--json` and the generated `lean-progress.json` /
`.md` provide a compact machine/dashboard surface without duplicating every
tool-metadata record. These are equal-weight graph counts, not estimates of
mathematical effort.

`lean plan reconcile` safely regenerates derived status/progress views and
classifies active claims as stable, ambient-only, scope-rebase-compatible, or
true drift. `--apply` rebases only compatible claim scopes. A selected new or
changed Gate contract is never adopted unless the operator supplies both
`--entity ENT-...` and `--accept-live-contract`; unrelated live contracts remain
outside the compatibility generation. Thus concurrent metadata can be repaired
without turning a dirty whole tree into an implicit mathematical refreeze.
`--adopt-decomposed` is the batch planning variant: it admits unclaimed,
final-root-reachable atomic/composite planning contracts that merely expose
new obligations, plus expansion completions whose Gate declarations and exact
semantic fingerprints are unchanged. It never grants review, build, or kernel
evidence, and target-changing contracts remain correction-required.

Plan snapshot age is deliberately separate from proof work. An unfrozen or
changed live manifest remains in its real expansion/kernelization phase while
the scoped admission path checks whether its exact contract may be adopted.
`claim_ready` requires kernel-only dependencies, a materializable semantic
producer closure, a current scoped contract, and no active owner. Adversarial
attestation is useful planning evidence but is not a separate job or execution
prerequisite. `preflight_ready` is stronger:
it is emitted only after a successful focused preflight whose claim scope,
manifest, semantic-component rows, and gate source hashes are still current.
Use `lean work next` for claim-ready work or
`lean work next --preflight-ready` to consume only cache-proven targets.
Kernelization claim admission and all operational schedulers use the same
admission implementation, including frozen semantic component-row hashes.
Therefore `lean work next` cannot print `CLAIM-READY`
for a node that the unchanged claim command would reject. Kernelization claim
admission repeats that decision under the registry lock before writing
ownership, so a stale or compatibility-only node fails before an agent or
compiler slot is reserved. If an explicitly selected live entity is missing
only from a legacy compatibility lock, claim admission adopts that exact entity
scope automatically; it never treats an already-frozen changed contract as
compatible. Atomic and composite nodes whose build command is still the
explicit planning placeholder `false` or `true` are likewise not claim-ready;
the exact command interface must be frozen before implementation ownership is
granted.

An unmaterialized mechanical composite is not forced to create `Entry.lean`
before it can be claimed. When its decomposition is complete and its fenced
WORKCARD contains the exact Gate declaration, that artifact is frozen exactly
as for an atomic leaf. A missing exact interface still fails closed.

When the command, paths, assumptions, and semantics of a registered check are
still correct but its pinned files changed, repin only those bytes through the
official registry transaction:

```powershell
.\proof-engine.ps1 checker refresh CHECK-EXAMPLE
```

This does not grant evidence. Existing cache or kernel receipts become stale
and the refreshed check must pass verification again.

Bind a registered checker to the immutable analytic definitions it actually
produces through the registry transaction, rather than editing `checks.json`:

```powershell
.\proof-engine.ps1 checker set-analytic-outputs CHECK-EXAMPLE `
  --definition-id DEF-OUTPUT-A --definition-id DEF-OUTPUT-B
```

Every named definition must already be sealed in the project's immutable
definition registry. Duplicate or unknown IDs fail closed.

When a pinned reference's mathematical explanation is explicitly corrected
at the same path, preserve its semantic metadata and graph attachment while
re-pinning only those bytes:

```powershell
.\proof-engine.ps1 reference refresh REF-EXAMPLE --reason "Correct the object-level statement."
```

The command validates every existing text anchor, accepts no replacement path
or metadata arguments, and records the old/new digests and reason. A changed
theorem, locator, contract, taint, or source identity requires a new reference
ID instead.

The same correction rule applies to non-earned route evidence:

```powershell
.\proof-engine.ps1 route refresh ROUTE-EXAMPLE --reason "Correct the evidence object."
```

This preserves the route fingerprint, status, lineage, edge, and review
metadata, and re-pins matching nested assertion artifacts. An earned route is
immutable and rejects refresh.

Retirement changes assertion polarity. `route retire` therefore invalidates
and audit-preserves any old positive machine assertion instead of carrying it
onto the negative route. Review the exact retirement artifact and attach the
negative assertion through the registry transaction:

```powershell
.\proof-engine.ps1 route attest-retirement ROUTE-EXAMPLE `
  --reviewer auditor-id `
  --scope "This artifact supports only the exact recorded retirement reason."
```

The command is accepted only for retired or superseded routes and creates
`reviewed-artifact` evidence with no smuggled check or reference IDs.

Verification uses the same immutable focused scope from preflight through
promotion. After the registered formalization check passes, Proof Engine
rehashes the claimed manifest, semantic scope, and every pinned gate source,
then commits the kernel receipt, `kernel-only` status, and claim release as one
scoped transaction. It does not reopen the unrelated global graph after the
expensive check. Ambient edits therefore cannot discard valid kernel evidence,
while any target, source, component, or ownership drift during the check still
fails before the receipt is written. A malformed manifest in an unrelated
concurrently edited gate is retained as ambient project debt but cannot block a
focused build or reverification; malformed selected or dependency manifests
remain fatal.

In a Lake project, the same managed compiler run must also create a fresh,
importable module artifact. Direct `lake env lean` checks are given canonical
`-o`/`-i` outputs automatically; wrapper scripts may emit module-local output,
which Proof Engine moves into Lake's configured `buildDir/lib/lean` tree after
success. The receipt binds the entry module, source hash, canonical `.olean`
path, and artifact hash. A missing artifact, changed check contract, or stale
input marks the old kernel evidence drifted and blocks downstream preflight.
Lake package-definition files named `lakefile*.lean` are build metadata and are
not scanned as proof modules. An external Lake `buildDir` is rejected unless it
lies below an exact root listed in
`policy.lean_artifact_policy.allowed_lake_build_roots`; filesystem roots and
undeclared external paths remain forbidden. External artifact receipts use the
explicit `external:` path label and still bind the exact module and artifact
hash.
Repair an already kernel-only legacy receipt without hand-editing status:

```powershell
.\proof-engine.ps1 lean verify `
  --entity ENT-EXAMPLE `
  --check CHECK-EXAMPLE `
  --agent-id maintenance-owner `
  --reverify
```

Reverification is serialized per entity but does not lock unrelated proof
work. It replays the current formalization check and atomically replaces the
old receipt and canonical artifact.

Every successful formalization check is cached before promotion using the
exact check definition, claim scope, manifest, semantic-component hashes, and
all pinned input hashes. If promotion is interrupted after Lean succeeds, retry
only the transaction without restarting Lean:

```powershell
.\proof-engine.ps1 lean verify `
  --entity ENT-EXAMPLE `
  --check CHECK-EXAMPLE `
  --agent-id worker-id `
  --promote-only
```

`--promote-only` requires a current reusable engine receipt. Evidence without
that receipt must pass the configured check before promotion.

Final-root-reachable `needs-correction` entities are an urgent ownership
frontier. If any such entity lacks an active correction claim, Proof Engine
blocks creation of new non-correction claims and reports it first as
`URGENT-CORRECTION`. Existing claims may still heartbeat or renew, so ongoing
work is not discarded. As soon as every urgent correction has an owner,
independent claims may proceed concurrently. Auxiliary or final-root-
unreachable corrections remain visible but do not stop the canonical route.

Each claim pins a hash of its target plus the complete transitive dependency
and semantic-component closure, not the repository-wide plan hash. Use
`lean work drift --entity ENT-ID --agent-id AGENT` (and `--action` for a named
expansion action) to classify live changes. `TRUE-DRIFT` means the claimed
mathematical or dependency contract changed and work must stop for review.
`AMBIENT-DRIFT` means another branch changed outside that closure; focused
pre-build validation continues. A compatible global refreeze automatically
rebases the claim while preserving its start time and ownership. Registry and
plan publications are lock-serialized, and readers retry concurrent atomic
replacement rather than diagnosing a transient generation as drift. Claim
authorization reads the lock, ownership row, and scoped component hashes in one
critical section; the resulting immutable scope snapshot is then used by the
entire focused preflight. A later global refreeze therefore cannot switch the
worker to a different plan generation between drift inspection and compiler
launch, while any live manifest or component change inside the pinned closure
still fails as `TRUE-DRIFT`.

Correction claims use a distinct stable scope keyed by the active review error
id and fingerprint. Complete refreezes, component-triggered scoped migrations,
and `lean plan upgrade-claims` preserve those fields verbatim. If the error was
resolved or its reviewed fingerprint changed, migration records a blocker and
keeps the prior correction scope; it never converts the owner into an ordinary
kernelization claim.

A frozen semantic edge is also an implementation-reachability edge. This is
deliberately distinct from final Lean `Root` reachability: an atomic child may
be built while its expansion parent still has no Lean source, and the parent
later materializes the actual import/consumer edge. Gate-folder Lean sources
are discovered automatically under `gate_units_root`, so projects do not need
to duplicate that path in historical `include_globs`. Generated module status
reports expose `root_reachable`, `semantic_plan_reachable`, and
`implementation_reachable` separately; only the first is final main-chain
reachability.

An atomic or composite workcard is not executable until a fresh reviewer has
signed the adversarial atomicity protocol. The signature is over the complete
manifest contract and therefore expires after any edit. It is accepted only
after machine component closure succeeds:

```powershell
.\proof-engine.ps1 lean attest --entity ENT-EXAMPLE `
  --agent-id fresh-agent-17 `
  --reviewer fresh-agent-17 `
  --fresh-agent-simulation "Concrete independent simulation of every recipe step ..." `
  --failure-probe "Concrete mutations used to expose hidden variables or subgoals ..." `
  --black-box-audit "Concrete mapping from every target noun to components and evidence ..."
.\proof-engine.ps1 lean plan freeze --root-entity ENT-TARGET
```

The attestation is not an escape hatch. A nonexistent output type, a basis
whose signature does not bind its claimed component, an unproved semantic
transport, or a vague same-name variable map fails before the attestation can
be recorded.

For a schema-2 project, use `lean migrate-schema3`. The migration never trusts
legacy `atomic` or `composite` labels: it preserves their known dependency DAG,
turns each old recipe step into an explicit expansion action, pins the exact
target statement as a reference-backed component, and demotes every unverified
execution claim. Nothing becomes buildable until it is reconstructed under
the current component and attestation rules.

The pre-build gate rejects plan drift, unresolved prerequisite entities,
unmaterialized interfaces, source outside the entity folder, unplanned
declaration dependencies, and syntax expansion anti-patterns. Its minimal
proof-cone check also rejects local declarations unused by the close theorem,
unplanned external declarations, and folder/helper budgets exceeded by an
attempt to formalize an irrelevant theory. The remedy is to split and cache a
necessary proof step, or revise and refreeze the reviewed semantic plan; an
unchanged full-file retry is not accepted.
Pinned assembly-basis declarations and registered child gates are true theorem
proof-cone boundaries only after their interfaces close. A registered semantic
component is also inspected through its definition body: every nested
project-local semantic object must either have its own component ID or already
be a root-reachable foundation with an independent consumer. Component-to-
component dependencies are emitted as graph edges, cycles are rejected, and an
orphan component with no component or gate consumer invalidates the plan.
Source parsing is SHA-cached under `.proof-engine/cache/`, and a gate build
locates its manifest before performing one focused graph scan. This keeps the
preflight deterministic without repeatedly reparsing an unchanged large tree.

When that focused scan reports many proof-only external declarations, do not
copy hashes or search the repository one theorem at a time. The claimed owner
can generate a read-only review artifact:

```powershell
.\proof-engine.ps1 lean contract propose-proof-closure `
  --entity ENT-EXAMPLE --agent-id AGENT
```

The proposal reuses the current parse cache when its target source and
manifest are unchanged. For every unplanned declaration it records the
official parser hash and source location, the exact registered component
signature closure, existing producer entities and basis consumers, and the
local recipe steps that directly reference it. Roles, argument
instantiations, and the final recipe-step choice remain deliberately blank.
The command never edits the Gate telescope, semantic profile, child DAG,
manifest, attestation, or plan. A consistency reviewer must fill those
mathematical fields and then apply the reviewed manifest through the normal
hash-refresh and independent-attestation lifecycle.

Every graph scan also computes that reuse information once for all visible
entities and embeds at most eight high-confidence signature matches in each
generated workcard. Querying it later is fast and does not scan Lean again:

```powershell
.\proof-engine.ps1 lean evidence candidates --entity ENT-EXAMPLE
```

The query checks the selected manifest and only the small returned source set
against the parse cache. Stale evidence fails closed; candidates are advisory
and cannot satisfy a dependency, basis, or kernel receipt until explicitly
reviewed and bound.

After registering a pinned formalization check which covers every source in the
folder, promote the entity and expose the next dependency frontier:

```powershell
.\proof-engine.ps1 lean verify --entity ENT-EXAMPLE --check CHECK-EXAMPLE
```

The installed pre-commit hook runs the same graph and lint rules over staged
Lean files. Consequently a new proof file cannot be committed merely because
it compiles: it must be inside one frozen semantic folder and match that
folder's exact proof cone.

Agents claim a semantic node before expanding its workcard or kernelizing its
Lean implementation. A whole-node `expansion` claim is valid for any open
entity, including a newly discovered atomic leaf whose exact interface is being
materialized; named action claims remain restricted to declared expansion
actions. Claims are exclusive leases and expose the agent ID and start time in
the generated graph. Successful kernel-only verification releases the matching
kernelization claim automatically; unfinished planning work must be released
explicitly.

`build` first enforces the project's `engine.update_policy`. The public default,
`pinned`, verifies the local managed-file inventory without a remote lookup.
With `latest`, it queries the latest stable GitHub release for the configured
origin and refuses project checks when the runtime is stale or the remote
release cannot be verified. In that mode, update first and rerun the build:

```powershell
.\proof-engine.ps1 update
.\proof-engine.ps1 build
```

The build command never updates managed files silently; collaborators see the
version mismatch before an expensive project replay and make the runtime
change as a separate auditable step.

`check --run` and `build` are incremental across concurrent agents. A
registered check is reused only after its complete pinned contract validates
and its content-addressed key still matches the Proof Engine execution runtime,
command executable, selected environment, and project inputs. Per-check file
locks provide cross-process single-flight, while project-wide resource slots
bound different checks to `policy.max_parallel_registered_checks` (default 2).
`--jobs` may lower one command's local worker count but never shrinks that
shared project cap. Concurrent failures are shared only with requests already
waiting; a later independent request retries. The slots are project-local, not
a machine-wide pool, so independent Proof Engine projects do not block one
another.

These cache receipts live under ignored `.proof-engine/cache/` and accelerate
development builds; they are not promotion evidence. Admission and earned-edge
transition APIs still replay checks freshly. Use `check --run --fresh` or
`build --fresh` when a new replay is wanted outside a transition. Even fresh
concurrent requests share one execution of an identical check.

The intended positive lifecycle is:

```text
unclaimed -> active -> candidate -> earned
```

`earned` is available only through `transition prepare` followed by
`transition apply`.

Failed research methods use a separate lifecycle:

```text
route unclaimed -> route active -> route candidate -> route earned
        \-> route retired
```

`route retire` records local negative evidence and never declares the logical
edge or its output claim impossible. The retired route remains in the global
negative-evidence registry but is detached from the edge's current positive
evidence, so it cannot poison a corrected sibling route. `edge retire` is
admitted only after every registered route on that edge is retired or superseded and a pinned
all-route-completeness argument is supplied. `claim exhaust` is a second gate:
it requires every incoming edge to have passed edge exhaustion and pins an
exact all-incoming-edge completeness argument. If all currently drawn branches
are retired without that claim certificate, status remains `OPEN` and reports
`expansion required`; an incomplete graph is not a global no-go theorem.

Alternative methods that are retained but not currently selected stay
`unclaimed` in the route registry and are not attached as positive evidence.
`route activate --owner ...` selects one on its edge; `route release` returns it
to the dormant branch set without losing its fingerprint.

Routes also form an explicit forest. A root route has
`lineage_kind=root` and no predecessors. A child, rollback, or alternative
names its immediate predecessor; a merge names at least two. The engine rejects
unknown or cross-edge predecessors and lineage cycles, and generated status
lists the live leaves. This keeps a local no-go attached to the exact node where
it was proved and prevents a carrier-only resemblance from silently collapsing
one branch into another.

Analytic projects can additionally enable
`policy.analytic_integrity_policy.mode = "enforce"` on selected edge IDs.
Every positive route on those edges must then pin a schema-v1 analytic
integrity manifest with:

- exact object and normalizer definition IDs;
- distinct role-bound parameter symbols;
- a principal transition and normalization check;
- an explicit strength transport whenever the target is weakened or
  strengthened;
- an exact or `asymptotic-with-error` normalizer relation; and
- the analytic cap's actual producer ownership; and
- an exact, checked assumption inventory whose obligations remain open,
  reference-gated, or discharged; and
- an exact, checked error inventory whose terms remain open, produced, or
  absorbed.

The gate rejects an object-changing weakening that claims to preserve the old
principal, a reused parameter symbol, an asymptotic relation with no named
error, a candidate/earned route backed by a conditional consumer or literature
translation instead of a premise-free producer, a candidate/earned route with
an open/reference-gated assumption, and a candidate/earned route with any
unabsorbed analytic error. The assumption and error inventories themselves
must be outputs of named checks. A produced error is not treated as closed
until a separate absorption definition and check are pinned; similarly, an
assumption is not discharged until its separate definition and check are
pinned.
Producer and normalization checks must declare the definition IDs they
produce in `analytic_output_definition_ids`. Pin a manifest before activation:

For a project with one exact minimum target, add a sorted
`minimum_target_bindings` entry under the same policy. The binding pins the
canonical cap/output for an edge and can forbid optional stronger-child
definitions from the live object inventory; a route name or strength adapter
cannot override that binding.

```powershell
.\proof-engine.ps1 route set-analytic-integrity ROUTE-ID `
  --manifest paper/research/route-analytic-integrity.json
```

This ledger is deliberately orthogonal to a successful Lean compile: a
consumer theorem with analytic hypotheses cannot manufacture its own
producer or inherit a principal across a changed object.

Candidate-to-earned transitions checkpoint each exact successful registered
check immediately.  A retry of the same immutable prepared manifest may reuse
only receipts completed after that manifest's `prepared_at` timestamp.  A new
prepared manifest therefore still forces fresh evidence, while a late check
failure or host-session interruption no longer replays an unchanged proof
cone from the beginning.

For theorem applications whose variable roles are load-bearing, add
`variable_roles` to the pinned source contract and list the consumer check in
`analytic_object_contract_policy.required_reference_variable_role_mapping_check_ids`.
Each reference consumption must then cover every frozen source role exactly in
`variable_role_mappings`.  An `exact-instance` mapping may not change roles
(for example, an inverse phase parameter cannot become a linear phase
parameter).  A changed role requires a named `proved-bridge`, transport
definitions, and evidence checks; a disproved substitution remains
`forbidden`/`open` and prevents a closure claim.

## One-command update

In an imported project:

```powershell
.\proof-engine.ps1 update
```

The updater resolves the latest GitHub release, downloads the repository with
the authenticated `gh` CLI, verifies that locally managed runtime files have
not been edited, and installs the new runtime. Project ledgers are preserved.
Projects may set `policy.positive_required_check_kinds` for all-of requirements
and `policy.positive_required_any_check_kinds` for an any-of machine boundary.
New mathematical projects require at least one `formalization` or `sat` checker
on every candidate or earned edge. An import that excludes both receives an
empty any-of list.

To select a reviewed release, pass its exact tag with `update --ref <release-tag>`
and verify the installed version afterward. Set `engine.update_policy` to
`pinned` when intentionally retaining that version offline. When a project intentionally
adopts a newer canonical runtime over locally drifted managed files, run the
installer with `--update --adopt-managed-runtime`; the installer preserves all
project config/data and writes a hash-pinned adoption receipt.

## Build contracts

Each imported project owns `.proof-engine/build.json`. `proof-engine.ps1 build`
first runs every engine gate, then checks required documentation markers, then
runs the project's declared non-shell build steps. This makes the canonical
build command part of the package rather than a copied orchestration script.

The package itself is also fail-closed. `python scripts/build.py` runs the
focused expansion/kernelization/correction/concurrency release suite and refuses to
build distributions when code changed without all three of: a version bump, a
new `CHANGELOG.md` entry, and an updated `README.md`. After tests, compile
checks, and wheel/sdist creation pass, maintainers use `--finalize` to record
the release baseline for the next change. Retired compatibility workflows are
not part of the release gate; the focused suite tests only the current work
model and build-safety invariants.

## Minimal graph workflow

```powershell
.\proof-engine.ps1 claim add CLAIM-LEMMA --title "Load-bearing lemma" `
  --object PROJECT-OBJECT --scope exact-lemma `
  --normalization project-canonical
.\proof-engine.ps1 edge add EDGE-LEMMA --title "Prove the lemma" `
  --input CLAIM-ROOT --output CLAIM-LEMMA
.\proof-engine.ps1 edge activate EDGE-LEMMA --owner task-17
```

Evidence registries are JSON by design. Their schemas and a complete synthetic
example are documented in [docs/project-format.md](docs/project-format.md).

Projects that must preserve publication credit can enable
`policy.require_attribution`. Each claim and edge then records the origin of the
statement separately from the origin of its proof, plus external creators,
project creators, source-reference IDs, and the project's exact contribution
(`audit`, `formalization`, `patch`, `new-proof`, or related roles). Attribution
references are provenance only and cannot make a working paper admissible as
positive evidence. Existing subjects can be annotated with:

```powershell
.\proof-engine.ps1 attribution set edge EDGE-LEMMA `
  --file .proof-engine/workspaces/EDGE-LEMMA/attribution.json
```

## Trust boundary

The engine does not decide whether a mathematical statement is true. It makes
the declared evidence boundary explicit, reruns configured checkers, binds
their exact inputs and outputs to claims, requires every declared source
hypothesis to be mapped without omission, prevents narrower or stronger
surrogates from silently earning graph reachability, and leaves an inspectable
receipt for every promotion.

Project policies, registered check commands, build steps and their scripts are
trusted inputs. They run with the caller's applicable OS permissions and
inherited environment, including its file, network and credential access.
The project working directory and shell-free argv handling do not provide an
OS sandbox. Hashes and receipts bind the declared contract and detect byte
drift; they do not certify executable safety or mathematical truth.

The generic software is distributed under the MIT license in LICENSE. Private
project data, captured evidence and local profiles are excluded from public packages.

## Public software and private configuration

This is the Infrastructure capability of Proof Engine 1.0.
The software package version is independent of framework generations.
The source distribution contains generic runtime, synthetic examples and tests,
not a private research workspace or its Git history.

Optional local configuration uses PROOF_ENGINE_CONFIG or, when unset,
~/.config/proof-engine/infrastructure.private.json. An explicitly empty value
disables the profile. Profiles can supply release preferences, private evidence
paths and instruction files; they do not weaken mathematical evidence contracts.
Use proof-engine-config status or instructions --topic development.

New public-default installations use pinned runtime verification without a remote
release lookup. Set engine.update_policy=latest explicitly, or through the private
profile, to retain automatic latest-release checking. Project settings take precedence.
Existing mathematical claims, signed receipts and historical evidence retain their
original scope. Publishing this software does not certify a theorem or authorize
publication of any project data.

## Runtime tools

The Python runtime has no third-party Python dependency. Build tools are declared
in pyproject.toml. Lean/Lake, SAT solvers and certificate tools are optional external
capabilities selected by project contracts; install the exact project toolchain
when using those checks. A missing selected checker blocks that check rather than
being counted as proof. No personal tool path is required by the public default.
