# Project format

An imported project owns the following data under `.proof-engine/data/`.
Runtime updates never replace mathematical project data. The only managed
field migration is for registered check inputs that explicitly name managed
runtime files: their digests are re-pinned to the newly installed runtime and
the old/new values are recorded in `install.json`.

The project also owns `.proof-engine/build.json` and migration records outside
`data/`; runtime updates do not overwrite those surfaces either.

## `definitions.json`

The definition registry prevents same-letter object drift before proof
checking. It contains append-only `definitions` and `contracts` arrays.

Every definition has an ID, symbol, namespace, kind, literal definition,
domain and codomain, ordered quantifiers, sorted dependency IDs and aliases,
normalization, sign, endpoints, multiplicity, and one or more exact source
anchors. Every anchor names a project-contained file and exact text which must
occur once. The definition identity is SHA-pinned and bound to a separate seal
under `.proof-engine/transitions/definition-seals/`.

An `input-inventory` definition depends on every definition in one complete
consumer surface. A definition contract names that inventory and must list
exactly its full transitive closure. Its usage rows occur in the same sorted
order and record role, transport, and a nonempty note. The contract pins the
semantic identity of its edge, route, reference, or check consumer and has its
own seal under `definition-contract-seals/`.

`proof-engine definition import --manifest FILE` appends a reviewed batch
atomically and refuses duplicate IDs. There is intentionally no definition
refresh or replace command. Source-anchor drift, semantic-field drift,
dependency drift, consumer drift, missing closure members, and seal drift all
fail static project validation.

`policy.definition_gate_policy` selects `off`, `audit`, or `enforce` and may
require explicit edge/route IDs or sorted lifecycle states. Fresh projects and
omitted policy blocks use `enforce`. A legacy project may explicitly select
`audit` while it inventories and seals its existing consumer surfaces; that
reduction appears in its assurance metadata.
`required_route_edge_ids` protects every current and future non-retired route
on the selected edges. `required_reference_ids` and `required_check_ids` make
the definition surface mandatory for exact external and machine inputs as
well.

`policy.lean_artifact_policy.allowed_lake_build_roots` is a sorted list of
exact directory roots under which an external Lake `buildDir` may live. The
default is empty. Every configured directory must already exist and cannot be
a filesystem root. `lakefile*.lean` files remain tracked build metadata but
are excluded from the Lean proof-module graph.

## `graph.json`

The graph is a directed acyclic hypergraph. Every edge has one or more input
claims and exactly one output claim.

```json
{
  "schema_version": 1,
  "graph_id": "example-proof-graph",
  "target_claim_id": "CLAIM-TARGET",
  "root_claim_ids": ["CLAIM-ROOT"],
  "claims": [
    {
      "id": "CLAIM-ROOT",
      "title": "Inputs",
      "kind": "root",
      "semantic_profile": {
        "object": "PROJECT-OBJECT",
        "scope": "declared-background",
        "normalization": "project-canonical"
      }
    },
    {
      "id": "CLAIM-TARGET",
      "title": "Theorem",
      "kind": "target",
      "semantic_profile": {
        "object": "PROJECT-OBJECT",
        "scope": "exact-project-target",
        "normalization": "project-canonical"
      }
    }
  ],
  "edges": [
    {
      "id": "EDGE-TARGET",
      "title": "Close the theorem",
      "inputs": ["CLAIM-ROOT"],
      "output": "CLAIM-TARGET",
      "status": "candidate",
      "owner": null,
      "acceptance": "Exact acceptance contract",
      "workspace": ".proof-engine/workspaces/EDGE-TARGET",
      "taint": [],
      "evidence": {
        "references": ["REF-1"],
        "checks": ["CHECK-1"],
        "bindings": ["BIND-1"],
        "strengths": ["STRENGTH-1"],
        "scopes": ["SCOPE-1"],
        "resources": ["USE-1"],
        "routes": ["ROUTE-1"]
      }
    }
  ]
}
```

Supported edge states are `unclaimed`, `active`, `candidate`, `earned`, and
`retired`. Direct edits to `earned` are invalid process even if the JSON shape
passes; receipts are the audit record proving that promotion used the gate.
`retired` is not the state of an ordinary failed proof attempt. Use route
retirement for that; the edge stays open for sibling methods.

### Branch-local failure and certified exhaustion

A route fingerprint is one attempted method for an edge. Retiring it records
negative evidence only at that branch. It neither falsifies the edge's
acceptance contract nor propagates death to the output claim.

Legacy migrations apply the same rule: an old failed/released route is retained
as a retired route fingerprint, while its logical edge imports as `unclaimed`.
Legacy prose cannot import an exhaustion certificate.

An edge may be retired only after all its registered routes are retired or
superseded. The edge then carries an `exhaustion` object with scope
`edge-routes`, exact `covered_route_ids`, a completeness basis, reason, pinned
evidence hash, and certification time. Adding or reopening a route invalidates
exact coverage.

A non-root claim may be declared exhausted only after all its incoming edges
are certified retired. Its separate `exhaustion` object has scope
`claim-incoming-edges` and exactly covers `covered_incoming_edge_ids`. Adding a
sibling incoming edge therefore requires explicitly reopening the claim first.
Under the default negative policy, both commands require exact machine
assertion evidence. Supply a fixed ISO-8601 `--certified-at` with
`--assertion-manifest`; the timestamp is part of the subject hash so the
machine binding can be created before the mutation.

The two allowed completeness bases are `finite-complete-enumeration` and
`logical-classification`. A list of attempts, however long, is not a
completeness proof. When every currently drawn incoming edge is retired but no
claim certificate exists, generated status remains `OPEN` and marks the claim
as `expansion required`. Thus an incomplete research graph cannot masquerade
as a global route collapse.

### Claim and proof attribution

Claims and edges may contain an `attribution` object. Set
`policy.require_attribution` to `true` to require it on every claim and edge.
The object deliberately records statement origin separately from proof origin:

```json
{
  "statement_origin": "external-source",
  "proof_origin": "mixed",
  "external_creators": ["Source Author"],
  "project_creators": ["project-authors"],
  "source_reference_ids": ["REF-WORKING-PAPER"],
  "project_contributions": ["audit", "formalization", "patch"],
  "note": "The source states the claim; the project audits and patches the proof."
}
```

Allowed statement origins are `external-source`, `project`, `mixed`, and
`standard-background`; proof origin additionally allows `none`. Project
contributions are drawn from `audit`, `formalization`, `new-proof`,
`new-result`, `patch`, `problem-formulation`, and `reproduction`.

Every external or mixed origin must name external creators and registered
source reference IDs. Every project or mixed origin, and every declared project
contribution, must name project creators. Source reference IDs in attribution
are provenance links only: they do not attach a working paper as positive proof
evidence and do not bypass the reference-kind or binding gates. Use
`proof-engine attribution set claim|edge ID --file attribution.json` to update
an existing graph subject.

## `references.json`

Each reference pins a project-local snapshot by SHA-256. Optional exact anchors
and line-slice hashes detect the common failure mode where the file survives but
the cited theorem or definition moves.

Required fields: `id`, `kind`, `path`, `sha256`, and `locator`. Reference taint
is an explicit string list; it is not treated as a hidden success.

An explicit correction to the bytes at the same pinned path may use
`proof-engine reference refresh REF-ID --reason "..."`. Refresh preserves the
reference path, kind, locator, anchors, taint, contract, and graph attachment;
it validates existing text anchors before changing the SHA-256 and appends an
auditable `refresh_history` entry. Any semantic metadata change requires a new
reference ID.

Projects that enable `policy.reference_identity_policy` may require selected
PDF references to carry a `document_identity`.  It fixes the embedded title,
author, page count and publication string, then lists theorem-level locators
with a statement, sorted printed pages and one or more identity checks.  The
engine reads the PDF Info dictionary directly and requires every locator check
to pin the exact same PDF bytes.  This distinguishes two papers by the same
author and year before a theorem contract is considered.

When `policy.require_reference_contracts` is enabled, every reference used by
a positive binding also pins a JSON `contract` file. A binding for a wholly
project-produced proof may use an empty `reference_ids` array only when its
edge explicitly sets `requirements.references` to `false`; its formalization
or certificate and canonical project source remain mandatory. The contract has
`schema_version`, `reference_id`, `theorem_id`, `source_locator`, `conclusion`,
and a `requirements` array. Each requirement has a unique `id` and the literal
source-side statement of one hypothesis, range, normalization, bound, or
applicability condition. The contract locator must equal the reference locator.
This makes a theorem's full callable signature reviewable instead of reducing
the reference gate to a file hash and theorem name.

## `checks.json`

A check contains:

- a non-shell command array;
- a project-contained working directory;
- at least one hashed input;
- timeout and required exit code;
- optional required/forbidden output regexes;
- declared assumptions, restricted by `config.json`;
- per-input forbidden source tokens such as `sorry` or `admit`.

Commands are rerun during an earned transition. Stored prior success is not
sufficient.

`status` and `render` perform complete static validation, including live file
hashes and exact bindings, before displaying reachability. They do not replay
checker commands; use `check --run`, `build`, or an earned transition for fresh
execution evidence.

## `bindings.json`

A binding connects one edge's exact output claim to a hashed proof object and a
hashed statement, plus (when `policy.require_binding_source` is enabled) the
hashed canonical manuscript or specification source from which that statement
is taken. It then names the reference and checker IDs that validate those
objects. At least one named checker must jointly pin the exact proof object,
statement, and required canonical source as hashed inputs. Every reference and
checker declared by a positive edge must be covered by its bindings, so
unrelated green evidence cannot be borrowed and an obsolete extracted statement
cannot survive a canonical-source edit.

Under `policy.require_reference_contracts`, a binding with nonempty reference
IDs also pins a `reference_contract_manifest` JSON file. It exactly covers the
binding's reference IDs and, for each reference, exactly covers every
requirement ID in the pinned source contract. A requirement mapping declares:

- `exact`, where `consumer_clause` must be text-identical to the source clause;
- `stronger`, with an explicit review explaining why the consumer implies it;
- `bridge`, with a bridge claim that is already reachable before the current
  edge is promoted.

Every mapping includes a nonempty `consumer_clause` and `review`. One declared
checker must jointly pin the proof object, statement, canonical source, cited
source snapshots, source contracts, and mapping manifest. Thus checking only
one of several source inequalities, or silently replacing a one-bounded input
by a divisor-bounded input, cannot pass merely because an arithmetic script is
green.

An analytic object contract may additionally carry an
`asymptotic_log_budget`.  Its base mass and every later saving or cost record a
canonical rational exponent of the same logarithmic variable, an unchanged
object ID, a before/after carrier, status, provenance and evidence checks.  The
engine recomputes the exponent sum, verifies the uninterrupted carrier chain,
and compares the final exponent with the declared endpoint benchmark.  Put
checks that must expose this ledger in
`analytic_object_contract_policy.required_log_budget_check_ids`; a closure
claim cannot use an open base, step or endpoint comparison.

Filtered occurrence sums use `filtration_transports`.  Both source and
target signatures state the exact summation indices, coefficient attachment,
filter predicate and whether the filter is inside or outside the occurrence
sum.  Moving a high/low cutoff across a convolution, replacing a
`(d,S)`-filtered sum by a cardinality polynomial, or otherwise changing the
signature requires a named immutable transport definition and proved checked
evidence.  Put checks that must expose this ledger in
`analytic_object_contract_policy.required_filtration_check_ids`.

## `strengths.json`

Each record repeats the edge's exact ordered inputs and output, declares
`exact` or `stronger`, pins hashes of every input and output semantic profile,
and pins the mathematical implication review. Any claim or graph drift
invalidates the record.

## `scopes.json`

The scope gate hashes the edge acceptance contract and classifies it as
`direct-target`, `supporting`, or `nontarget`. Direct-target edges need explicit
permission. It also pins the output claim's semantic profile. Current records
state `target_preserved: true` and `surrogate_substitution: false`.
`harder_than_parent` is a legacy descriptive boolean; difficulty alone does not
reject a stronger intermediate lemma whose exact transport back to the
original target is formalized and consumed.

## `resources.json`

Resources have exact rational capacities. Consumptions have exact rational
amounts, edge IDs, evidence hashes, and globally unique keys. The prospective
edge is included in budget calculation before promotion.

## Parallel ownership and consumers

Every proof edge owns a normalized project-relative `workspace`. Non-retired
edges may not share a workspace, and an owner may hold only one `active` edge.
Retired workspaces may be deliberately reused by a corrected successor route.
Every earned intermediate output must occur as an input to at least one
non-retired edge; the downstream edge need not be earned yet, but it must be
declared so the intermediate remains visible to scheduling and global closure.

## `routes.json`

Every route has a four-part fingerprint: `object`, `transform`, `interface`,
and `failure`. Fingerprints are unique. Retired or superseded routes require a
reason and retain their evidence file.

Route states are `unclaimed`, `active`, `candidate`, `earned`, `retired`, and
`superseded`. An unselected sibling route is `unclaimed`: it remains visible in
the branch registry but is not attached to the edge's positive evidence list.
This preserves disjunctive alternatives without making candidate promotion
conjunctively depend on every dormant route.

Each route declares `lineage_kind` and `predecessor_route_ids`. Roots have no
predecessors; `child`, `rollback`, and `alternative` routes have at least one;
`merge` routes have at least two. Predecessors must belong to the same logical
edge and the resulting forest must be acyclic. Register these with
`--lineage-kind` and repeated `--predecessor` arguments. The route's pinned
evidence must state the exact transition or Map; matching carrier equations are
not sufficient evidence of coefficient, normalization, or consumer equality.

Use `proof-engine route retire ROUTE --reason ... --evidence ...` for a method
failure. The command demotes an active or candidate edge back to `unclaimed`
and leaves that edge available for a sibling route. It removes the dead route
from the edge's positive evidence list while preserving the fingerprint and
no-go evidence in the global route registry. Edge and claim exhaustion
are intentionally separate commands with stronger coverage contracts.
Use `route activate ROUTE --owner OWNER` and `route release ROUTE` to switch the
selected branch without deleting its siblings.

Retirement invalidates any positive assertion evidence because a machine
transport check does not attest a negative route reason. The old assertion is
retained under audited invalidation metadata. Route retirement remains
administrative branch history and does not require mathematical negative
assertion evidence. A compatibility policy that admits `reviewed-artifact`
may use
`route attest-retirement ROUTE --reviewer ... --scope ...` after reviewing the
pinned retirement artifact; this creates polarity-correct
`reviewed-artifact` evidence. Use `--replace` only to correct an existing
retirement attestation.

If only the bytes at a route's unchanged evidence path are corrected, use
`route refresh ROUTE --reason "..."`. The transaction preserves fingerprint,
status, lineage, edge, and review metadata, re-pins matching nested assertion
artifacts, and records old/new digests. Earned route evidence is immutable and
cannot be refreshed.

For analytic routes, `policy.analytic_integrity_policy` may be enabled on a
sorted list of `required_edge_ids`. Each active, candidate, or earned route on
those edges must pin `analytic_integrity_manifest: {path, sha256}`. The
schema-v1 manifest binds object and normalizer definitions, uniquely named
parameter roles, principal and strength transitions, the normalizer relation,
the analytic cap producer, optional validated `auxiliary_check_ids` for
load-bearing finite support lemmas, an exact assumption inventory, and an exact error
inventory. A non-conditional producer must list every analytic or external
obligation as `open`, `reference-gated`, or `discharged`; each discharged
obligation names a separate immutable discharge definition and checks that
declare it as output. The error inventory has a definition and one or more
checks that declare it as an analytic output. Each
term is explicitly `open`, `produced`, or `absorbed`; produced terms name their
producer checks, and absorbed terms additionally name a checked absorption
definition. `asymptotic-with-error` relations require a separate error
definition. Object-changing transitions cannot use principal
mode `preserved`; non-identity strength transitions require a transport
definition and checks. Candidate and earned routes cannot name
`conditional-consumer` or `literature-translation` as positive producer
income, retain an undischarged assumption, or retain an open/produced error
term; positive credit requires a premise-free producer, every assumption must
be discharged, and every error must be absorbed. Every producer or principal
normalization check must list its exact semantic outputs in
`analytic_output_definition_ids`.

An enforced policy may also declare sorted `minimum_target_bindings`. Each
binding names an `edge_id`, its canonical `cap_definition_id`, and a sorted
list of `forbidden_definition_ids` for optional stronger children. Positive
routes on that edge must use the canonical cap both as `analytic_cap` and as
the strength-transition output, and their object inventory may not consume a
forbidden stronger child. This keeps valid optional research evidence without
allowing it to replace the minimum live obligation by route drift.

Use `checker set-analytic-outputs CHECK --definition-id DEF-...` to set this
field atomically. The command accepts only existing immutable definitions and
does not alter the check's command, assumptions, inputs, or consumer identity.

Use `route set-analytic-integrity ROUTE --manifest PATH` to pin or replace the
ledger before activation. The static gate rehashes and revalidates the file on
every check. `proof-engine check --run` also schedules every check ID named by
the manifest, even when that check is not traditional positive edge evidence.

## `transitions/`

`pending/` holds prepared manifests bound to exact state hashes. `receipts/`
holds successful replay receipts, including stdout/stderr hashes and tails for
each machine check. The graph is the last file committed in the transaction.

## `.proof-engine/build.json`

The build contract contains `required_documents` and `steps`. A required
document names a project-relative path plus markers that must be present and
optional stale markers that must be absent. Each step has a unique ID, a
non-shell command array, a project-contained working directory, a timeout,
expected exit code, and optional required or forbidden output regular
expressions. `proof-engine build` runs the engine gates before this contract.

## Check policy

`config.json` may restrict `policy.allowed_check_kinds` and declare
`policy.forbidden_input_prefixes`. Both are checked for every registered
checker, not only at registration time, so a TeX-only project cannot later
smuggle a formalization file into an earned transition.

Projects may also declare `policy.positive_reference_kinds`. When present,
candidate, earned, and prospective edges may consume only references whose
`kind` is in that allowlist. This lets a project retain open or retired source
pins for research without allowing them to support a positive transition.

`policy.positive_required_check_kinds` is an all-of list: every candidate,
earned, or prospective edge must consume every listed kind.
`policy.positive_required_any_check_kinds` is an any-of list: every such edge
must consume at least one listed kind. New mathematical projects default to an
empty all-of list and `["formalization", "sat"]` as the any-of list. An import
that excludes both kinds receives an empty any-of list. Existing project
configuration remains authoritative during runtime updates.

### SAT checks

A check with `kind: "sat"` must carry a hash-pinned `sat_manifest`. That same
file must be the positive assertion's `machine_binding_manifest`; it therefore
binds the exact subject hash, statement, check IDs, nested Reference Gate IDs,
and nonempty `object`, `scope`, `normalization`, `quantifiers`, and `conclusion`
fields.

The manifest's `sat_contract` pins these roles as registered check inputs:

- `problem_input`: the mathematical input encoded by the computation;
- `encoder`: code mapping that input to the SAT instance;
- `instance`: the exact encoded SAT instance;
- `producer`: the solver or deterministic producer code;
- `machine_output`: the exact model or proof certificate;
- `decoder`: code mapping machine output back to the mathematical object;
- `verifier`: the replay checker.

It also records `outcome`, `output_kind`, `output_format`, `verifier_command`,
and `success_pattern`. `sat` requires `output_kind: "model"`; `unsat` requires
`output_kind: "proof-certificate"`. The registered command must exactly equal
`verifier_command`, receive both the verifier and manifest paths, require exit
code zero, and bind the same nonempty success regex. A raw solver log is not a
certificate. The scope and quantifier contract must still match the asserted
mathematics: a fixed-instance SAT result does not prove a uniform family.

### Semantic-interface policy

`policy.semantic_interface_policy.mode` is `off`, `audit`, or `enforce`.
Absent and empty blocks are interpreted as `enforce`; legacy projects must
select `audit` explicitly. `required_check_kinds` is a sorted subset of
`formalization` and `sat`. In enforce mode each such check actually consumed by
a machine assertion or candidate/earned edge must carry a
`semantic_interface_manifest` pin registered among its exact inputs. Dormant
registry experiments do not create migration work. The file is the same file
used by the positive assertion as its
`machine_binding_manifest`; a SAT check also uses it as `sat_manifest`.

Every semantic manifest has schema version 1 and binds the exact
`subject_sha256`, `statement`, sorted `check_ids`, sorted `reference_ids`, and a
`semantic_interface` object. Common interface fields are:

- `kind`: `lean-endpoint` or `sat-finite-instance`, matching the check kind;
- `interface_owner` and `sealed_at`: nonempty separation/audit metadata;
- `output_claim_id`: the edge's literal output;
- `interface`: a SHA-pinned, checker-input specification file.

A `lean-endpoint` additionally declares:

- `implementation`, `lean_root`, optional `lakefile`, and a probe timeout;
- fully qualified `interface_module`, `proof_module`, `endpoint_fqn`, and
  `expected_type_fqn` names;
- sorted `input_claims`. A declared root uses `mode: root-hypothesis`,
  `claim_id`, `axiom_fqn`, and `expected_type_fqn`. A proved input uses
  `mode: proved-producer`, `claim_id`, `producer_entity_id`,
  `declaration_fqn`, and `expected_type_fqn`; a non-root input also names its
  unique `producer_edge_id`;
- sorted `reference_axioms`, each with its `reference_id`, interface
  `axiom_fqn`, and `expected_type_fqn`.

After the registered formalization command passes, the engine itself imports
the two modules in an isolated source file and checks each declared constant at
the expected type. It then requires the endpoint's `#print axioms` result to be
exactly the union of registered check assumptions, input-claim axioms, and
Reference-Gate axioms. Both missing and additional dependencies fail. This is
the machine-enforced input/output contract; prose type contracts do not replace
it.

`root-hypothesis` describes a conditional interface and does not close the
default strict kernel-composition path while it remains an opaque project
axiom. Strict closure requires a kernel-backed `proved-import` /
`proved-producer`; the interface row alone does not authenticate the axiom as
kernel-only evidence.

A `sat-finite-instance` additionally declares sorted `input_claim_ids`, the
exact `output_claim_id`, and `canonical_problem`. The latter must equal the SAT
contract's `problem_input`. The interface and canonical problem are registered
inputs alongside every encoder/output/verifier role described above. SAT
semantic interfaces cannot consume theorem references; a theorem-dependent
deduction needs a typed formalization edge.

For a positive Reference Gate under this policy, admitted `kind` values default
to `formal-library-exact`, `machine-certificate-exact`, and
`published-source-exact`. Each source contract adds:

- `source_extract`, a pinned file containing `source_statement` exactly once;
- `source_statement`, text-exactly equal to `conclusion`, with every requirement
  statement also present in the extract;
- `lean_axiom` with `fqn`, `expected_type_fqn`, `interface_module`, and the same
  `interface` pin used by the consuming endpoint;
- `review` with nonempty `reviewer`, `reviewed_at`, and a pinned `artifact`.

The source contract, extract, review artifact, and interface are all registered
checker inputs. Project-authored working prose and mutable status files are
forbidden positive reference sources by default. In audit mode missing
manifests and strict-reference defects are reported without blocking old
projects; a manifest that is present is never treated as audit-only.
