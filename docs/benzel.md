# Seven tilings and a generating function

Cover the region with one fixed orientation of triangular tile and three orientations of straight bar. Each tile covers three cells. The first two boards have **7** and **33** tilings. The reader shows every one, with the unique exceptional tile marked in orange.

[Download the offline English and Chinese reader](https://github.com/crabsatellite/proof-engine-infrastructure/releases/download/v2.6.2/Benzel.html) or build it from the repository root with Python 3.10 or later. The command needs no network, Lean installation or research workspace. Choose a new output filename.

```sh
python scripts/replay_benzel.py --through 12 --html Benzel.html
python -m unittest discover -s tests -p test_benzel_replay.py
```

## What the two graphs show

**Recorded checks.** On 24 August 2026, Infrastructure 2.5.27 recorded five successful checks in a tiling project. The projection retains the five direct checks and the proposed edges connected with this example. An unrelated branch is omitted. Reset the diagram and step through the checks. After the fourth, the ballot sum is available but the target is still open. The fifth adds the generating function. The eight characters beside each time are the start of the archived graph digest after that change. The diagram shows the earned arrows. The times describe progress through checks, not who discovered each idea.

Each earned arrow in this history starts at the foundation. The final four checks retained a mathematical input from Conway and Lagarias as an assumption. The last target was reached under that historical condition. The [later Lean development](https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/lean4/D4KernelOnly/D4ConwayLagariasExport.lean#L13-L14) supplies that input as a theorem using a [boundary factorization](https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/lean4/D4KernelOnly/D4BoundaryFactorizationKernel.lean#L120).

**Reconstructed proof.** For a reader, it helps to see the argument itself. For the region with parameters a = m + 4 and b = 2m + 4, group the grid periodically into triangles. Exactly one tile is either a triangle out of phase with this grouping or a bar that meets three groups. Removing it gives three labelled paths. Their counts multiply at a fixed position. Two triangular cases and three bar directions yield A + C + 3H. Evaluating the sums gives the generating function. Select **Remove → Walk counts**. The path description survives, but the sum and the conclusion lose support on this route.

The script calls this repository's `validate_graph` and `graph_status` on in-memory models. In the second model the available steps are hypotheses of a dependency exercise. The script writes no proof evidence. Its finite checks independently compare direct covers for m = 0, 1 and the ballot expression with power-series arithmetic up to the selected index. This cannot check a theorem for all m or reproduce the original Lean execution.

## Inspect the mathematics

- [Tiling problem and shapes](https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/peripheral_benzel_tilings.tex#L122-L143)
- [First-defect formula](https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/d4_extension.tex#L4-L16) and [ballot sum](https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/d4_extension.tex#L310-L370)
- [The published formal statements](https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/lean4/D4KernelOnly/D4GateSpecialization.lean#L62-L106)
- Alex Chengyu Li, [Finite-Defect Path Models for Peripheral Benzel Tilings](https://doi.org/10.2139/ssrn.7344859). For the review method, see [What a Proof Lets a Paper Say](https://doi.org/10.5281/zenodo.25868672).

