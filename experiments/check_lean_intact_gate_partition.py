"""Kernel-check the intact partition and compare its gates and wire coordinates with the physical lift."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_lean_robust_decoder import MODULES
from check_lean_positive_syndrome_partition import POSITIVE
from check_positive_wire_contraction_for_the_robust_row_mean import literal_coset_partitions, logical_controls
from boolean_gates_in_four_lift_matchings import EVEN
from equality_sign_queries import rank
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


INTACT = ("RobustIntactWire", "RobustIntactFibers", "IntactFrameSums", "RobustIntactWeights",
          "RobustIntactPartition", "RobustIntactReference")
CHECKED = ("grid_constant", "hub_wire_bit", "clean_active_model", "translate_intact", "frame_size_constant",
           "sum_table_product", "gate_record_sum", "intact_atom", "frame_atom", "partition_frames",
           "collected_weight", "summed_gates", "intact_partition", "clean_cardinality", "has_reference",
           "free_reference", "centered_intact_partition", "numbered_intact_partition")


def shear_neighborhoods():
    pairs = 0
    for side in range(1, 26):
        for x in range(side):
            for y in range(side):
                a = (x-2*y) % side
                first = ((a+2*y) % side, y)
                second = ((a+2*y+1) % side, y)
                b = (y-2*x) % side
                third = (x, (b+2*x) % side)
                fourth = (x, (b+2*x+1) % side)
                assert first == third == (x, y)
                assert second == ((x+1) % side, y)
                assert fourth == (x, (y+1) % side)
                pairs += 2
    return pairs


def independent_ranks():
    fixtures = (
        ([(-1, -2, -3)], (38, 21)),
        ([(1, -2, 3)], (73, 42)),
        ([(3, 1, 2)], (88, 50)),
        ([(-1, -2, -3), (-3, -2, -1)], (70, 40)),
    )
    count = 0
    for old, expected in fixtures:
        lift = RobustMatchingLift(old, hub_side=13)
        clean = [sum(1 << (2*site+((corner >> i) & 1)) for i, site in enumerate(sites))
                 for index, (sites, _) in enumerate(lift.base) if index not in lift.crossings for corner in EVEN]
        wires = [3 << (2*lift.modules[hubs[0]][0][0]) for hubs in lift.hubs.values()]
        highs = [1 << (2*lift.modules[m][m%6//2][0]) for m in range(len(lift.labels))]
        dimension = 2*lift.fibers-rank(clean)
        residual = 2*lift.fibers-rank((*clean, *wires, *highs))
        assert dimension-residual == len(wires)+6*len(lift.gates)
        assert (dimension, residual) == expected
        count += len(clean)
    return count


def verify(executable):
    directory = Path(__file__).resolve().parents[1] / "lean"
    version = subprocess.check_output([executable, "--version"], cwd=directory, text=True)
    assert "version 4.19.0," in version and "6caaee842e94" in version, version
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        cmd = [executable, "-t", "0", "-s", "131072", "--root=."]
        for name in (*MODULES, *POSITIVE, *INTACT):
            subprocess.run([*cmd, "-o", str(Path(temp) / (name+".olean")), name+".lean"],
                           cwd=directory, env=env, check=True)
        source = "".join(f"import {name}\n" for name in INTACT)
        source += "".join(f"#print axioms RobustLift.Positive.{name}\n" for name in CHECKED)
        report = subprocess.check_output([*cmd, "--stdin"], cwd=directory, env=env, input=source, text=True)
        print(report.rstrip(), flush=True)
        axioms = dict(re.findall(r"'RobustLift.Positive.([^']+)' depends on axioms:\s*\[([^]]*)\]", report))
        assert set(axioms) == set(CHECKED)
        assert all(set(map(str.strip, value.split(","))) <= {"propext", "Quot.sound"}
                   for value in axioms.values())
    pairs = shear_neighborhoods()
    clauses = logical_controls()
    rows = independent_ranks()
    assert pairs == 11050 and clauses == (64, 16) and rows == 90192
    assert literal_coset_partitions() == (3072, 9)
    print(f"Matched {pairs} neighboring shear pairs, {clauses[0]} signed clause tables and {clauses[1]} contractions.")
    print(f"Independent elimination recovered the full projected dimension on {rows} numbered clean rows.")
    print("Matched nine absolute partitions from 3,072 projected words at both native activities and 1/8.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    verify(parser.parse_args().lean)
