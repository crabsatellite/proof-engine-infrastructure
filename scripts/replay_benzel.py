"""Replay the Benzel d=4 graph and compare two independent finite calculations."""
from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from proof_engine.model import graph_status, validate_graph

# Public, hand-curated projection of the five recorded transitions on 2026-08-24.
# The historical engine reported each check from its foundation directly.
# The last four retained the then-external Conway–Lagarias input.
HISTORY = (
    ("08:20:03", "domain", False, "23c3d1b1"),
    ("09:42:32", "defect", False, "beb55674"),
    ("11:57:55", "paths", False, "177ec008"),
    ("14:48:44", "ballot", False, "3de65e17"),
    ("19:09:23", "series", True, "f03375cc"),
)
TITLES = {
    "base": "Foundational checks", "tiles": "Type-103 tilings",
    "domain": "Owner domain", "defect": "One defect", "paths": "Three labelled paths",
    "ballot": "Cyclic ballot sum", "series": "Generating function",
    "count": "Defect count", "walks": "Walk counts", "good": "Series evaluation",
}
# Exclude the unrelated branch. The remaining five proposals were never earned
# as standalone transitions in that snapshot, even if later mathematics uses them.
PROPOSALS = [
    (["tiles"], "domain"), (["tiles", "domain"], "count"),
    (["tiles", "defect"], "paths"), (["paths"], "ballot"), (["ballot"], "series"),
]
# A separate expository graph reconstructed from the published paper.
DERIVATION = [
    (["tiles"], "domain"), (["domain"], "defect"), (["defect"], "paths"),
    (["paths"], "walks"), (["paths", "walks"], "ballot"),
    (["ballot"], "good"), (["ballot", "good"], "series"),
]


def make_graph(history: bool, step: int, omit: str | None = None) -> dict:
    """Build an in-memory model only. No project edges or receipts are installed."""
    route = [(["base"], item[1]) for item in HISTORY] if history else DERIVATION
    if not 0 <= step <= len(route):
        raise ValueError("Step outside the selected route")
    if omit is not None and (history or omit not in {v for _, v in route}):
        raise ValueError("Omission requires a step in the expository graph")
    roots = ["base", "tiles"] if history else ["tiles"]
    graph = dict(schema_version=1, graph_id="benzel-history" if history else "benzel-proof",
                 target_claim_id="series", root_claim_ids=roots, claims=[], edges=[])
    edges = route + (PROPOSALS if history else [])
    for key in roots + list(dict.fromkeys(v for _, v in edges)):
        kind = "root" if key in roots else "target" if key == "series" else "intermediate"
        graph["claims"].append(dict(
            id=key, kind=kind, title=TITLES[key], semantic_profile=dict(
                object=TITLES[key], scope="First-defect example, m >= 0",
                normalization="a=m+4, b=2m+4, T(0)=1",
            )))
    for i, (inputs, output) in enumerate(edges):
        active = i < step and output != omit
        graph["edges"].append(dict(
            id=f"e{i}", inputs=inputs, output=output, workspace=f"illustration/{i}",
            status="earned" if active else "unclaimed",
            acceptance=("Recorded endpoint at the 2026 evidence boundary" if history
                        else "Assume this published step for the dependency illustration"),
        ))
    validate_graph(graph)
    return graph


def snapshot(history: bool, step: int, omit: str | None = None) -> dict:
    graph = make_graph(history, step, omit)
    state = graph_status(graph)
    return {"reachable": sorted(state.reachable), "closed": state.target_closed}


def walks(p: int, q: int) -> int:
    """Ballot walks from height p with q up-steps and p+q down-steps."""
    return comb(p + 2*q, q) - (comb(p + 2*q, q-1) if q else 0)


def ballot(m: int) -> tuple[int, int, int]:
    def cyclic(total, shifts):
        value = 0
        u, v, w = shifts
        for x in range(total+1):
            for y in range(total-x+1):
                z = total-x-y
                value += walks(x+u, y)*walks(y+v, z)*walks(z+w, x)
        return value
    return cyclic(m+1, (0, 0, 0)), cyclic(m, (1, 1, 1)), cyclic(m, (0, 1, 1))


def series(n: int) -> list[int]:
    """Integer coefficients modulo z**(n+1), independently of the ballot formula."""
    def mul(left, right):
        return [sum(left[j]*right[k-j] for j in range(k+1)) for k in range(n+1)]

    one = [1] + [0]*n
    t = one
    for _ in range(n):
        t = [1] + mul(t, mul(t, t))[:n]
    powers = [one]
    for _ in range(9):
        powers.append(mul(powers[-1], t))

    def polynomial(coeffs):
        return [sum(c*powers[j][k] for j, c in enumerate(coeffs)) for k in range(n+1)]

    top = polynomial([0, 0, 0, 9, -6, 27, -35, 11, 2, -1])
    bottom = mul(polynomial([3, -2]), polynomial([3, -3, 1]))
    if bottom[0] != 1:
        raise ArithmeticError("Unexpected denominator at the origin")
    result = []
    for k, a in enumerate(top):
        result.append(a - sum(bottom[j]*result[k-j] for j in range(1, k+1)))
    return result



def tilings(m: int):
    """Exact covers for the two smallest examples, with no symmetry quotient."""
    if m not in (0, 1):
        raise ValueError("Use m=0 or m=1 for direct tiling enumeration")
    a, b = m+4, 2*m+4
    # The three coordinates sum to one. Pairwise distances are <= max(a,b)-1.
    span = max(a, b)
    cells = {(i, j) for i in range(-span, span+1) for j in range(-span, span+1)
             if all(1-a <= d <= b-1 for d in (j-i, 1-i-2*j, 2*i+j-1))}
    shapes = (((0, 0), (1, 0), (0, 1)), ((0, 0), (1, 0), (2, 0)),
              ((0, 0), (0, 1), (0, 2)), ((0, 0), (1, -1), (2, -2)))
    options = {c: [] for c in cells}
    for i, j in sorted(cells):
        for kind, shape in enumerate(shapes):
            tile = tuple((i+x, j+y) for x, y in shape)
            if cells.issuperset(tile):
                for c in tile:
                    options[c].append((kind, tile))

    def owner(i, j):
        return ((i, j), (i-1, j), (i, j-1))[(i-j-(a-2)) % 3]

    def cover(left, used):
        if not left:
            defects = []
            for index, (kind, tile) in enumerate(used):
                count = len({owner(*cell) for cell in tile})
                if (kind == 0 and count != 1) or (kind != 0 and count == 3):
                    defects.append(index)
            if len(defects) != 1:
                raise ArithmeticError("Expected exactly one defect per tiling")
            yield {"pieces": [tile for _, tile in used], "defect": defects[0],
                   "kind": ("stone", "bone", "bone", "bone")[used[defects[0]][0]]}
            return
        for kind, tile in options[min(left)]:
            if left.issuperset(tile):
                yield from cover(left.difference(tile), used+[(kind, tile)])
    return list(cover(cells, []))


def demonstration(n=12):
    history = [snapshot(True, step) for step in range(6)]
    expected = [False] + [item[2] for item in HISTORY]
    if [x["closed"] for x in history] != expected:
        raise ValueError("The projected history disagrees with the recorded decisions")
    table = []
    for m, coefficient in enumerate(series(n)):
        a, c, h = ballot(m)
        if a+c+3*h != coefficient:
            raise ArithmeticError(f"Coefficient mismatch at m={m}")
        table.append([str(t) for t in (a, c, h, coefficient)])
    boards = [tilings(m) for m in (0, 1)]
    if any(len(b) != int(table[j][-1]) for j, b in enumerate(boards)):
        raise ArithmeticError("Direct cover count disagrees")
    return dict(boards=boards, history=history, stamps=HISTORY, labels=TITLES, table=table,
                derivation=DERIVATION, stages=[snapshot(False, j) for j in range(8)],
                omit={v: snapshot(False, 7, v) for _, v in DERIVATION})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", type=Path, help="Write the offline interactive reader")
    parser.add_argument("--through", type=int, default=12, metavar="M")
    args = parser.parse_args()
    if not 1 <= args.through <= 80:
        parser.error("Choose a last index from 1 to 80")
    data = demonstration(args.through)
    for when, label, closed, _ in HISTORY:
        print(when, TITLES[label], "target reached" if closed else "target open")
    print("Direct covers for m = 0, 1:", *map(len, data["boards"]))
    print("m    A    C    H    A+C+3H = series coefficient")
    for m, row in enumerate(data["table"]):
        print(m, *row)
    print("Historical reachability and finite coefficient comparison only. No kernel replay.")
    if args.html:
        from benzel_view import HTML
        with args.html.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(HTML.replace("@@DATA@@", json.dumps(data, ensure_ascii=False)))


if __name__ == "__main__":
    main()
