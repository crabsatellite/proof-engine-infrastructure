# Proof Engine Infrastructure

**You are here · Infrastructure 1.0**

Track which claims depend on which evidence.

[Research 2.0](https://github.com/crabsatellite/proof-engine-research) · **Infrastructure 1.0** · [Understanding 3.0](https://github.com/crabsatellite/proof-engine-understanding) · [Showcase 4.0](https://github.com/crabsatellite/proof-engine-showcase)

[Start here](#start-with-a-claim-and-its-evidence) · [First project](https://github.com/crabsatellite/proof-engine-research/blob/main/skills/proof-engine-research/references/first-project.md) · [Resume existing work](https://github.com/crabsatellite/proof-engine-research/blob/main/skills/proof-engine-research/references/entry-points.md)

## How the tools fit together

Bring a claim or proof directly to Infrastructure. If you want to find a problem or develop an argument, start with Research. When a claim changes, check which conclusions still hold and send unresolved steps back to Research.

```mermaid
flowchart TD
    T(["I have a topic"]) --> R["Research 2.0<br/>Propose a new question"]
    Q(["I have a question"]) --> W["Work on the question"]
    O(["I want an open problem"]) --> R2["Research 2.0<br/>Search public problems"]
    R --> W
    R2 --> W
    W --> D["Research 2.0<br/>Develop a solution"]
    W --> I["Infrastructure 1.0<br/>Check a claim or proof"]
    D -. "Optional" .-> I
    D --> E["Result and evidence"]
    E --> P["Review the manuscript and challenge its claims"]
    P -->|"Repair a gap"| D
    P -->|"Complete written argument"| V["Reviewed preprint"]
    P -->|"Verify exact statements"| K["Matching Lean proof and receipt"]
    I --> E
    B(["I already have a result"]) --> E
    K -->|"Verified draft and proof"| U["Understanding 3.0<br/>Explain and apply it"]
    E -->|"Result with a source"| S["Showcase 4.0<br/>Teach a new reader"]
    U -->|"Proof gap"| D
    U -->|"Try again"| U
    U --> S
    S --> A(["A reader tries the idea"])
    A -->|"Revise"| S
    A -->|"New question"| W
    A -->|"New topic"| R
    classDef here fill:#115e59,stroke:#2dd4bf,stroke-width:3px,color:#ffffff
    class I here
```

Research can propose questions, find public problems or develop solutions. The highlighted box shows where this repository fits.

Current release: `v2.6.2`. Proof Engine framework generation 1.0.

## Follow a proof from a tiling to a formula

[Open the Benzel walkthrough](docs/benzel.md) or [download the offline reader](https://github.com/crabsatellite/proof-engine-infrastructure/releases/download/v2.6.2/Benzel.html). Browse all seven tilings of the first board. Step through five historical checks, then switch to the reconstructed argument and remove the walk count. See exactly which conclusions lose support.

From the source checkout run `python scripts/replay_benzel.py --html Benzel.html`. The script checks the graph and finite examples offline. [Try the interactive version online](https://crabresearch.com/benzel). The article [What a Proof Lets a Paper Say](https://doi.org/10.5281/zenodo.25868672) explains how to review the claim a reader will use.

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

Return the exact claim, assumptions, proved scope, evidence and open obligations. Before handing off a result, compare the draft to the exact Lean declarations and verify the signed receipt for the same revision. Enter [Understanding 3.0](https://github.com/crabsatellite/proof-engine-understanding) with both a manuscript draft and a current Lean Kernel-Only proof of the claims being taught.

For operations and troubleshooting, see the [runtime reference](docs/runtime-reference.md), [project format](docs/project-format.md), and [optional local configuration](PERSONAL_CONFIGURATION.md).

## Research and citation

For the rules governing joint premises, alternative proofs and corrections, see [Proof Engine Infrastructure](https://doi.org/10.2139/ssrn.7237460). The [Lean proofs of the graph properties](https://github.com/CrabResearch/proof-engine-infrastructure-lean4/tree/1ae9c5d58b662e8e601951acf5cdbc609f89b03b) concern the mathematical model. To reproduce a software run, also record the inputs and configuration used here.

[The Proof Engine Programme](https://doi.org/10.2139/ssrn.7433118) describes the research goals. [Explore all four tools](https://crabresearch.com/research/proof-engine) to choose a starting point.

For this software, cite [Proof Engine Infrastructure v2.6.2](https://github.com/crabsatellite/proof-engine-infrastructure/releases/tag/v2.6.2). The number 1.0 identifies this activity within Proof Engine. The tag identifies the source code.
