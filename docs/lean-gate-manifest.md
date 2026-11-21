# Lean semantic gate folders

Every formalization obligation is one stable semantic entity and one sibling
folder below `lean.json.gate_units_root`. Folders never nest. Mathematical
hierarchy and reuse live in the dependency DAG, so one shared entity is not
copied under several parents.

Every manifest uses schema 3 and declares one `gate_kind`:

- `atomic`: no semantic children; existing declarations and every proof action
  are pinned precisely enough to implement without rereading the paper.
- `composite`: has semantic children; its recipe is only the mechanical
  assembly of their kernel-only close theorems.
- `expansion`: the proof is not yet decomposed. It may retain already exposed
  semantic child dependencies, but may contain no Lean source, basis, proof
  recipe, or attestation and can never be built or promoted.

## Canonical semantic components

One semantic component id denotes one mathematical definition, but that same
definition may fill several profile roles. Re-running `lean component add`, or
submitting the id in another `add-batch`, merges roles idempotently. The engine
requires the evidence kind, declaration/reference identity, pinned declaration
hash, and definition text to match the existing row exactly; only the sorted
unique role set may grow. A mismatch is semantic drift, not an update.

Before a manifest can be execution-ready, every mathematical object, scope,
and normalization in its target profile must name a canonical component from
`.proof-engine/data/lean-semantic-components.json`. A component binds one
stable ID to one pinned, existing Lean mathematical definition. The same
definition cannot receive a second component ID; reuse the first entity.

```json
{
  "schema_version": 1,
  "components": [
    {
      "id": "SEM-PROJECT-EXACT-SUM",
      "evidence_kind": "lean-definition",
      "declaration": "Project.exactPaperSum",
      "declaration_sha256": "PINNED_DECLARATION_BLOCK_SHA256",
      "definition": "The literal finite sum displayed in Proposition 4.2.",
      "roles": ["normalization", "object", "scope"]
    }
  ]
}
```

Use `lean component add` to register it. The declaration must be a definition,
abbreviation, structure, class, or inductive mathematical object, not a theorem
or unresolved gate. Registration does not turn the definition body into an
opaque black box. Proof Engine derives its project-local semantic dependencies
from the live Lean declaration. A nested object must already have a component
ID, or be a root-reachable foundation declaration with an independent consumer.
The resulting component DAG is acyclic, and every component must be consumed by
another component or a gate.

An expansion target may instead use `evidence_kind: "reference-definition"`
with a `reference_id` and no Lean declaration. Register it with
`lean component add-reference`. This keeps a still-unformalized paper object
exact and hash-pinned without pretending it is executable. Atomic and
composite gates categorically reject reference-only components; the node must
remain expansion until an exact Lean definition is registered and selected.

## Atomic or composite manifest

```json
{
  "schema_version": 3,
  "entity_id": "ENT-EXACT-LEMMA",
  "canonical_name": "exact paper lemma",
  "gate_kind": "atomic",
  "semantic_reference_id": "REF-EXACT-LEMMA",
  "mathematical_definition": {
    "statement": "The literal mathematical statement, with no renamed premise.",
    "variables": "X, q, chi under the paper's displayed ranges",
    "semantic_profile": {
      "object": "the paper's exact sum or operator",
      "scope": "the displayed parameter domain",
      "normalization": "the paper's literal normalization",
      "component_ids": {
        "object": "SEM-PROJECT-EXACT-SUM",
        "scope": "SEM-PROJECT-EXACT-SUM",
        "normalization": "SEM-PROJECT-EXACT-SUM"
      }
    }
  },
  "lean_contract": {
    "entry_module": "Project.ProofEngineGates.ExactLemma.Entry",
    "gate_declaration": "Project.ExactLemmaGate",
    "close_declaration": "Project.exactLemma_kernelOnly"
  },
  "dependencies": [],
  "assembly_basis": [
    {
      "declaration": "Project.alreadyKernelCheckedLemma",
      "role": "rewrites the literal summand into the displayed finite decomposition",
      "check_id": null,
      "declaration_sha256": "PINNED_DECLARATION_BLOCK_SHA256",
      "component_ids": ["SEM-PROJECT-EXACT-SUM"]
    }
  ],
  "proof_contract": {
    "paper_route": "REF-EXACT-LEMMA, proof paragraphs 2-4",
    "acceptance": "Produce the declared close theorem with the exact gate type.",
    "decomposition_complete": true,
    "max_local_declarations": 8,
    "max_source_lines": 480,
    "recipe": [
      {
        "id": "STEP-1",
        "operation": "rewrite the literal finite sum by the pinned identity",
        "operation_kind": "rewrite",
        "uses": ["basis:Project.alreadyKernelCheckedLemma"],
        "bindings": [
          {
            "source": "basis:Project.alreadyKernelCheckedLemma",
            "role": "the summand identity",
            "instantiation": "instantiate X, q, chi and the displayed finite index"
          }
        ],
        "transformation": "replace each original summand by the exact displayed two-piece summand",
        "output": "the finite two-piece sum immediately preceding the target inequality",
        "output_type": "Project.ExactTwoPieceFiniteSum X q chi",
        "output_component_ids": ["SEM-PROJECT-EXACT-SUM"],
        "semantic_transports": [],
        "side_conditions": [
          {
            "condition": "the displayed finite index lies in the paper support",
            "discharged_by": "basis:Project.alreadyKernelCheckedLemma"
          }
        ],
        "reference_id": "REF-EXACT-LEMMA",
        "produces": "Project.exactLemma_kernelOnly"
      }
    ]
  },
  "adversarial_atomicity_attestation": {
    "protocol_version": 1,
    "review_mode": "adversarial-fresh-agent",
    "statement": "I have adversarially reviewed this gate as a fresh implementer. Every mathematical action, exact variable instantiation, side condition, output type, and required existing declaration is explicit. A fresh agent can implement the gate from the frozen workcard without rereading the paper or searching the repository. If this statement becomes false, the gate must be demoted to expansion before editing or building Lean source.",
    "reviewer": "fresh-agent-stable-id",
    "reviewed_at_utc": "2026-08-08T00:00:00+00:00",
    "claims": {
      "all_basis_signatures_pinned": true,
      "all_side_conditions_bound": true,
      "exact_target_signature_resolved": true,
      "explicit_variable_instantiations_complete": true,
      "fresh_agent_can_implement_from_workcard": true,
      "no_hidden_semantic_subgoals": true,
      "no_paper_reread_required": true,
      "no_repository_search_required": true,
      "no_wrapper_only_restatement": true,
      "single_mathematical_action": true
    },
    "review": {
      "black_box_audit": "At least 80 concrete characters mapping every noun to a component and evidence theorem.",
      "failure_probe": "At least 80 concrete characters recording mutations which would expose hidden subgoals.",
      "fresh_agent_simulation": "At least 80 concrete characters describing an independent workcard-only simulation."
    },
    "unresolved_risks": [],
    "contract_sha256": "GENERATED_CONTRACT_SHA256"
  },
  "build": {
    "cwd": "lean4-formalization",
    "command": [
      "lake", "env", "lean", "--trust=0", "-DwarningAsError=true",
      "-M", "16384", "Project/ProofEngineGates/ExactLemma/Entry.lean"
    ],
    "timeout_seconds": 900
  }
}
```

Do not hand-author the attestation's canonical statement or claims. Complete
the machine-bound manifest, then run `proof-engine lean attest`. The command
refuses to sign when component closure fails and binds the review to the whole
manifest hash.

A composite manifest has `gate_kind: "composite"`, at least one dependency,
and a structured recipe which binds every child entity. An atomic manifest has
no dependencies and must pin at least one existing basis declaration. Each
local basis is pinned by the SHA-256 of its parsed declaration block; external
basis requires a registered formalization check instead.

## Expansion manifest

```json
{
  "schema_version": 3,
  "entity_id": "ENT-UNRESOLVED-PAPER-STEP",
  "canonical_name": "unresolved exact paper step",
  "gate_kind": "expansion",
  "semantic_reference_id": "REF-EXACT-LEMMA",
  "mathematical_definition": {
    "statement": "The exact target which is not yet decomposed.",
    "variables": "the paper variables and displayed ranges",
    "semantic_profile": {
      "object": "the literal paper object",
      "scope": "the exact displayed scope",
      "normalization": "the exact displayed normalization",
      "component_ids": {
        "object": "SEM-PROJECT-EXACT-SUM",
        "scope": "SEM-PROJECT-EXACT-SUM",
        "normalization": "SEM-PROJECT-EXACT-SUM"
      }
    }
  },
  "lean_contract": {
    "entry_module": "Project.ProofEngineGates.Unresolved.Entry",
    "gate_declaration": "Project.UnresolvedGate",
    "close_declaration": "Project.unresolved_kernelOnly"
  },
  "dependencies": [],
  "assembly_basis": [],
  "proof_contract": {
    "paper_route": "REF-EXACT-LEMMA, proof paragraphs 5-9",
    "acceptance": "Decompose the exact target without changing its object.",
    "decomposition_complete": false,
    "max_local_declarations": 1,
    "max_source_lines": 1
  },
  "expansion_contract": {
    "completion_rule": "Replace this node by a composite only after every action is represented by frozen child gates and the parent recipe is mechanical.",
    "unresolved_actions": [
      {
        "id": "EXPAND-1",
        "question": "Extract the exact finite identity and every side condition from the pinned paper span.",
        "reference_id": "REF-EXACT-LEMMA",
        "expected_children": "one identity gate and one analytic estimate gate, or a documented smaller recursive decomposition",
        "completion_evidence": "pinned child manifests with exact objects, theorem bindings, and variable maps"
      }
    ]
  },
  "build": {
    "cwd": "lean4-formalization",
    "command": ["false"],
    "timeout_seconds": 1
  }
}
```

An expansion gate records workflow evidence, not a mathematical axiom. Reading
the paper never contributes kernel reachability. After the paper action is
partly resolved, immediately add the known child gate folders as siblings and
list them in `dependencies`; leave the parent expansion while any action is
still unresolved. Once every action is a child and the remaining parent step
is mechanical, change the parent to a composite, supply its exact recipe, and
explicitly refreeze the reviewed plan.
Expansion gates must not contain an atomicity attestation.

## Fail-closed rules

`lean plan freeze` rejects a gate when any input is unbound, a local basis
declaration has drifted, an atomic gate has children, a composite has none, or
a recipe uses unresolved phrases such as `corresponding estimate`, `published
estimate`, `similarly`, or `discharge the remaining`. Every structured step
must declare its operation kind, exact inputs, variable instantiation, output
type, and the source discharging every side condition.

Each basis row also lists the semantic component IDs it claims. Its parsed
Lean signature must mention the pinned definition for every claimed ID, and
every semantic declaration found in that signature must be one of those IDs, a
declared child gate, or an independently consumed root-reachable foundation.
Thus a conditional theorem cannot hide a one-off structure or proposition in
its parameters while claiming to be an atomic basis. Each
recipe step declares exact output component IDs. It may carry input components
forward, drop irrelevant components, or add a new component only through a
`semantic_transports` entry. Such a transport names a consumed basis theorem,
and that theorem's signature must mention both source and target definitions.
The final step's component set must equal the gate target profile. Therefore a
fixed-block statement cannot satisfy a uniform scope and an abstract atom
cannot satisfy an actual occurrence object merely because prose says so.

An atomic or composite manifest additionally requires a fresh-agent
attestation. The reviewer must independently simulate the recipe, probe likely
failure modes, and audit for black boxes. This behavioral protocol follows,
but does not replace, machine closure: false component evidence cannot be
attested into validity.

Planning does not require `Entry.lean` to exist. Filling may proceed in
parallel only on actionable atomic gates. Before the compiler starts, Proof
Engine additionally requires a frozen plan, kernel-only dependencies, exact
source-folder ownership, matching actual dependencies, a minimal local proof
cone, optimization compliance, and the manifest-selected command.
