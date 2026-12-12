# Proof Engine Infrastructure

**You are here · Infrastructure 1.0**

Track which claims depend on which evidence.

[Research 2.0](https://github.com/crabsatellite/proof-engine-research) · **Infrastructure 1.0** · [Paper Infrastructure](https://github.com/crabsatellite/paper-infrastructure-public) · [Understanding 3.0](https://github.com/crabsatellite/proof-engine-understanding) · [Showcase 4.0](https://github.com/crabsatellite/proof-engine-showcase)

[Start here](#start-with-a-claim-and-its-evidence) · [First project](https://github.com/crabsatellite/proof-engine-research/blob/main/skills/proof-engine-research/references/first-project.md) · [Resume existing work](https://github.com/crabsatellite/proof-engine-research/blob/main/skills/proof-engine-research/references/entry-points.md)

## How the tools fit together

Start here with an existing proof or a claim that has several dependencies. Return any open steps to Research. A simple proof can go straight to manuscript review.

```mermaid
flowchart TD
    R["Research 2.0<br/>Investigate a question"]
    R -. "Optional" .-> I["Infrastructure 1.0<br/>Track dependencies"]
    R --> P["Paper Infrastructure<br/>Match paper and proof"]
    I --> P
    P -->|"Human review"| U["Understanding 3.0<br/>Explain and apply it"]
    U -->|"Proof gap"| R
    U -->|"Try again"| U
    U --> S["Showcase 4.0<br/>Teach a new reader"]
    S --> A(["A reader tries the idea"])
    A -->|"Needs clarification"| S
    A -->|"New question"| R
    classDef here fill:#115e59,stroke:#2dd4bf,stroke-width:3px,color:#ffffff
    class I here
```

The numbers mark generations of Proof Engine. For a first project, begin with Research. If you already have a proof, draft or teaching example, start where it fits.

Current release: `v2.6.1`. Proof Engine framework generation 1.0.

## Start with a claim and its evidence

If an assumption changes, the graph shows which conclusions need another check. Give your assistant the question, draft claim, or existing proof project. An example request is “Track the missing steps in this proof and tell me which conclusion the evidence supports.”

The assistant installs the runtime, identifies the exact claim and assumptions, imports or creates the project evidence, and reports the strongest conclusion supported. You choose the mathematical goal and decide whether to change it or release the result. The assistant explains a dependency, lost assumption, or check when it changes what you can claim. It can show the full graph or command history when you ask to reproduce or audit the work.

## Setup for the assistant

Clone [this repository](https://github.com/crabsatellite/proof-engine-infrastructure) or download its source. From the repository root, create a project environment with `python -m venv .venv` and use its Python and CLI executables.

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
