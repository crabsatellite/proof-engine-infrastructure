# Minimal import canary

Generate a canary using the current package from the repository root:

```powershell
python scripts/install.py --target examples/minimal --project-id proof-engine-minimal
.\examples\minimal\proof-engine.ps1 check
.\examples\minimal\proof-engine.ps1 status
```

Or initialize it from an installed wheel:

```text
python -m proof_engine install --target examples/minimal --project-id proof-engine-minimal
```

The initial `check` verifies registry consistency. The target must remain OPEN;
no theorem has been proved. For a nonempty synthetic lifecycle see
`tests/test_cli.py::CliTest.test_cli_can_build_and_earn_complete_edge`.
That test checks control-plane behavior, not mathematical correctness.

Generated runtime, launchers and project data are excluded from the curated
source package. Generate them afresh; do not reuse a historical example runtime.
