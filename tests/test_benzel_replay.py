"""Regression checks for the historical projection and the separate proof diagram."""
import sys
import unittest
from pathlib import Path
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from replay_benzel import HISTORY, ballot, demonstration, make_graph, series, snapshot


class ReplayTests(unittest.TestCase):
    def test_archived_updates_are_direct(self):
        self.assertEqual([snapshot(True, i)["closed"] for i in range(6)], [False]*5+[True])
        graph = make_graph(True, 5)
        self.assertEqual({tuple(e["inputs"]) for e in graph["edges"] if e["status"] == "earned"},
                         {("base",)})
        self.assertEqual(HISTORY[-1][-1], "f03375cc")
        with self.assertRaises(ValueError):
            make_graph(True, 4, "domain")

    def test_reconstructed_consumers(self):
        self.assertTrue(snapshot(False, 7)["closed"])
        self.assertEqual(set(snapshot(False, 7, "walks")["reachable"]),
                         {"tiles", "domain", "defect", "paths"})
        self.assertFalse(snapshot(False, 7, "good")["closed"])
        self.assertIn("ballot", snapshot(False, 7, "good")["reachable"])
        with self.assertRaises(ValueError):
            make_graph(False, 8)

    def test_direct_covers_and_series(self):
        demo = demonstration()
        self.assertEqual(series(5), [7, 33, 164, 864, 4770, 27303])
        self.assertEqual(series(12)[-1], 9215056848)
        for m, boards in enumerate(demo["boards"]):
            a, c, h = ballot(m)
            self.assertEqual(Counter(b["kind"] for b in boards), {"stone":a+c, "bone":3*h})
            seen = set()
            for b in boards:
                cover = frozenset(frozenset(t) for t in b["pieces"])
                covered = set().union(*cover)
                region = {(i,j) for i in range(-6,7) for j in range(-6,7)
                          if all(-3-m <= d <= 3+2*m for d in (j-i,1-2*j-i,2*i+j-1))}
                self.assertEqual(covered, region)
                self.assertEqual(len(covered), 3*len(cover))
                self.assertNotIn(cover, seen)
                seen.add(cover)

