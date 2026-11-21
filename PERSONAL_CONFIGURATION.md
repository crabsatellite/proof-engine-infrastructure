# Infrastructure local configuration

The shared default contains no private research inventory or machine path.
PROOF_ENGINE_CONFIG selects an optional schema-1 JSON profile; an empty value
disables discovery. Otherwise the optional default is
~/.config/proof-engine/infrastructure.private.json.

The release section can set update_policy to latest or pinned. Explicit project
engine.update_policy takes precedence. Public-default new projects use pinned,
which verifies managed runtime bytes without a remote lookup. Existing local
preferences can retain latest through the profile.

The instructions section maps topics to local instruction paths. private_evidence
contains paths to preserved provenance or other private records. Paths resolve
relative to the profile. proof-engine-config status prints section names;
instructions --topic development and evidence list selected local file paths.
No profile, actual evidence inventory, credential or Git history is distributed.
Personal configuration grants no publication authority and does not weaken proof
object, scope, dependency or signed-verification contracts.

## Lean graph local policy data

Project-specific Lean graph compatibility rules can be stored in a separate
JSON file and selected from the optional `runtime` section:

```json
{
  "runtime": {
    "lean_graph_private_policy": {
      "schema_version": 1,
      "path": "lean-graph-policy.private.json",
      "sha256": "<64 lowercase or uppercase hexadecimal characters>"
    }
  }
}
```

The path may be absolute or relative to the selected profile. It must name a
`.private.json` file. The SHA-256 digest pins the exact bytes. Missing files,
digest drift, duplicate JSON keys, null references, unknown fields, malformed
rules, duplicate selectors, and multiple matching rules fail closed.

The referenced policy is data only. It cannot load Python or add executable
callbacks. Schema 1 supports exact, evidence-bound rules for a preapplied
recipe reorder, a preapplied semantic-profile scope correction, a changed
single-check snapshot, and an empty-to-single-check bootstrap. It can also
list namespace prefixes removed when comparing an exact manifestless Gate
body. Prefixes are applied in listed order with exact string replacement.

With no configured reference, the policy is empty: no local contract
correction is recognized and no namespace prefix is removed. A matching local
rule only supplies the narrow unchanged-contract exception it describes.
Independent review, immutable error evidence, ownership, current manifests,
component snapshots, strict formalization checks, and every surrounding
resolver contract remain required.
