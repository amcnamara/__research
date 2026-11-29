"""Rebuild the spectral transport and compare numbered arcs with independent exact matrices."""

import argparse
import ast
from collections import Counter
from itertools import product
import os
from pathlib import Path
from random import Random
import re
import subprocess
import tempfile

from sampler_local_views import mgg_edges


def afp_arcs(side):
    result = []
    for x, y in product(range(side), repeat=2):
        slots = []
        for sign in (1, -1):
            points = [((x+sign*2*y) % side, y), (x, (y+sign*2*x) % side),
                      ((x+sign*(2*y+1)) % side, y), (x, (y+sign*(2*x+1)) % side)]
            slots.extend(a*side+b for a, b in points)
        result.append(slots)
    return result


def positive_pivots(matrix):
    """Bareiss elimination; each returned pivot is a leading principal determinant."""
    a = [row.copy() for row in matrix]
    previous = 1
    pivots = []
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot > 0
        pivots.append(pivot)
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                value, remainder = divmod(a[i][j]*pivot-a[i][k]*a[k][j], previous)
                assert remainder == 0
                a[i][j] = a[j][i] = value
        previous = pivot
    return pivots


def finite_radius(arcs):
    # The exact squared test on the basis e_i-e_last, retaining every multiplicity.
    n = len(arcs)
    neighbors = [Counter(row) for row in arcs]
    assert all(neighbors[i][j] == neighbors[j][i] for i in range(n) for j in range(n))
    base = [[50*(i == j)-sum(w*neighbors[k][j] for k, w in neighbors[i].items())
             for j in range(n)] for i in range(n)]
    centered = [[base[i][j]-base[-1][j]-base[i][-1]+base[-1][-1] for j in range(n-1)]
                for i in range(n-1)]
    return positive_pivots(centered)


def check_graph(side):
    n = side**2
    theory = afp_arcs(side)
    native = [[row[i] for i in (0, 2, 1, 3, 4, 6, 5, 7)] for row in theory]
    forward = [(v, u) for v, row in enumerate(native) for u in row[:4]]
    assert Counter((v, u) for v, u in forward if v != u) == Counter(mgg_edges(side))
    if side == 2:
        horizontal = [-1, -1, 1, 1]
        simple = {tuple(sorted((v, u))) for v, u in forward if v != u}
        assert sum((horizontal[v]-horizontal[u])**2 for v, u in forward) == 16
        assert sum((horizontal[v]-horizontal[u])**2 for v, u in simple) == 8
    rng = Random(1491+side)
    words = product((-1, 0, 1), repeat=n) if side <= 3 else (
        tuple(rng.choice((-1, 0, 1)) for _ in range(n)) for _ in range(96))
    checked = 0
    for word in words:
        a, b, f = (word.count(x) for x in (-1, 1, 0))
        variation = 4*a*b+(a+b)*f
        supply = sum((word[u]-word[v])**2 for v, u in forward)
        owned = sum((word[u]-word[v])**2 for v, row in enumerate(native) for u in row
                    if (word[v] == 0 and word[u] != 0) or (word[v] == -1 and word[u] == 1))
        assert supply == owned
        z = [n*x-(b-a) for x in word]
        norm = sum(v*v for v in z)
        inner = sum(z[v]*z[u] for v, row in enumerate(theory) for u in row)
        assert sum(z) == 0 and norm == n*variation
        assert inner+n*n*supply == 8*norm
        assert inner*inner <= 50*norm*norm and 12*variation <= 13*n*owned
        checked += 1
    pivots = finite_radius(theory)
    return native, (checked, len(pivots), sum(u == v for v, u in forward),
                    pivots[-1].bit_length() if pivots else 0)


def build(executable, expected):
    root = Path(__file__).resolve().parents[1]/"lean"
    version = subprocess.check_output([executable, "--version"], cwd=root, text=True).strip()
    assert "4.19.0" in version and "6caaee842e94" in version
    with tempfile.TemporaryDirectory() as out:
        options = dict(cwd=root, env=dict(os.environ, LEAN_PATH=out), check=True, text=True)
        command = [executable, "-t", "0", "-s", "131072", "--root=."]
        built = set()

        def compile_module(name):
            if name in built:
                return
            path = root/(name+".lean")
            source = path.read_text()
            code = re.sub(r"/-.*?-/|--[^\n]*", " ", source, flags=re.DOTALL)
            assert re.search(r"\b(?:sorry|admit|axiom)\b", code) is None, path
            for dep in re.findall(r"^import (\w+)$", code, re.MULTILINE):
                if (root/(dep+".lean")).is_file():
                    compile_module(dep)
            subprocess.run(command+["-o", str(Path(out)/(name+".olean")), path.name], **options)
            built.add(name)

        compile_module("RobustMGGMean")
        names = ["MGG.reverse_steps", "MGG.afp_arcs_eq", "MGG.arcs_as_forward", "MGG.three_way_norm",
                 "MGG.energy_is_dirichlet", "MGG.rational_radius", "MGG.gap_of_afp",
                 "Positive.numbered_interval_of_afp"]
        declarations = "import RobustMGGMean\nopen RobustLift\n"+"".join(
            f"#print axioms RobustLift.{name}\n" for name in names)
        probe = "".join(f"#eval IO.println ((vertices {s}).map (fun v => (List.finRange 8).map (neighbor {s} v)))\n"
                        for s in expected)
        output = subprocess.run(command+["--stdin"], input=declarations+probe, capture_output=True, **options)
        assumptions = re.findall(r"'RobustLift\.([^']+)' depends on axioms: \[([^]]*)\]", output.stdout)
        assert [name for name, _ in assumptions] == names
        for _, used in assumptions:
            assert set(used.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        tables = [ast.literal_eval(line) for line in output.stdout.splitlines() if line.startswith("[")]
        assert tables == list(expected.values())
        print(version, len(built), "kernel-checked local modules,", sum(8*len(x) for x in tables),
              "Lean neighbor entries")
        print("\n".join(f"{name}: {used}" for name, used in assumptions))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Also kernel-check the complete pinned dependency closure.")
    args = parser.parse_args()
    expected = {}
    for s in (1, 2, 3, 4, 6, 8, 9, 10, 12):
        expected[s], evidence = check_graph(s)
        print("Side, label tests, positive pivots, loops, final determinant bits", s, *evidence, flush=True)
    if args.lean:
        build(args.lean, expected)
