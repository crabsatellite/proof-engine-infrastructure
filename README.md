# Proof Engine Infrastructure

Current release: `v2.6.1`. Proof Engine framework generation 1.0.

Use Infrastructure when a mathematical claim depends on several proofs, checks, or alternative routes. It tracks exactly what each item proves and which conclusions need rechecking when an input changes. It is a replaceable proof-development component that [Research](https://github.com/crabsatellite/proof-engine-research) can use when dependencies become hard to track.

New to the full workflow? Start with the [Proof Engine first-project guide](https://github.com/crabsatellite/proof-engine-research#new-to-proof-engine). Resume an existing graph or proof project with its current evidence and settings. [Entry points and handoffs](https://github.com/crabsatellite/proof-engine-research/blob/main/skills/proof-engine-research/references/entry-points.md)

## Start with a claim and its evidence

Give your assistant the question, draft claim, or existing proof project. An example request is “Track the missing steps in this proof and tell me which conclusion the evidence supports.”

The assistant installs the runtime, identifies the exact claim and assumptions, imports or creates the project evidence, and reports the strongest conclusion supported. You choose the mathematical goal and decide whether to change it or release the result. The assistant explains a dependency, lost assumption, or check when it changes what you can claim. It can show the full graph or command history when you ask to reproduce or audit the work.

## Setup for the assistant

Start from an accessible checkout or a supplied distribution. Each linked private repository requires its own granted access. For a fresh setup, create an environment with `python -m venv .venv` and use its Python and CLI executables.

Use Python 3.10 or newer in a project environment and run `python -m pip install .` from this checkout, or install a supplied wheel with that same interpreter. Infrastructure ships a Python runtime. Research provides the coordinating Skill.

With a new project, initialize an existing empty directory. With an existing project, inspect its config first. The importer supports a dry run and refuses to overwrite unrelated files.

```sh
python -m proof_engine install --target "<project>" --project-id "<id>"
python -m proof_engine --project "<project>" status
```

An empty project should report `OPEN`. This verifies the setup. For real work, register exact claims and adequate checkers, then verify the supported route. Install Lean/Lake or another checker only if the chosen proof or certificate depends on it.

## Handoff

Return the exact claim, assumptions, proved scope, evidence and open obligations. [Paper Infrastructure](https://github.com/crabsatellite/paper-infrastructure-public) supports the draft-to-Lean correspondence and verification check for an Understanding handoff. Enter [Understanding 3.0](https://github.com/crabsatellite/proof-engine-understanding) with both a manuscript draft and a current Lean Kernel-Only proof of the claims being taught.

For operations and troubleshooting, see the [runtime reference](docs/runtime-reference.md), [project format](docs/project-format.md), and [optional local configuration](PERSONAL_CONFIGURATION.md).
