"""Check the safe-prohibition proof from sources, optionally replay both printers.

Pass --math pointing to the sibling math project. No project build directory
is used. The optional --replay compares the physical data from Lean and from
an independent printer, then runs the earlier finite caller tests.
"""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
from shutil import which
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
KERNEL = "6caaee842e94"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ENTRIES = ("SafeFindGeometry", "SafeFindExtremes")
READERS = (
    ("SafeFindRoundtrip", "checking_the_signed_words_of_the_safe_pair_caller"),
    ("SafeFindFiles", "comparing_every_signed_clause_of_the_safe_pair_caller"),
)
PROOFS = """
Raw.binary
Raw.fromClauses
Raw.filed
Raw.guarantee_iff
Raw.receipt_exact
Trace.retained
Trace.first_fault
Raw.furnished
Raw.dossier
Raw.base_clean
Raw.neighbours
Raw.numbered_all
Raw.body_iff
Print.earlier_signed
Print.final_same
Strip.recover_true
Strip.earlier_word
Strip.final_word
Strip.forbid
Padding.pad_good
Padding.pull_good
request_trace
terminal_complete
report_ready
complete_short
enumerate_sample
Joint.forth
Joint.back
eligible_iff
Plan.machine
Stacks.compile
Stacks.framing
Longest.dead_ceiling
Longest.first_reply
Longest.same_path
Longest.fails_first
Longest.all_paid
Trials.honest_and_unsafe
Trials.bad_inputs
""".split()


def require(test, diagnostic):
    if not test:
        raise RuntimeError(diagnostic)


def checked(log):
    require("sorryAx" not in log and "warning:" not in log, log)
    names = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        extra = set(re.split(r",\s*", deps)) - STANDARD
        require(not extra, (name, extra))
        names.add(name)
    return names


def inputs():
    # Both --run files have their own main, and are never imported together.
    pending = list(ENTRIES) + [name for name, _ in READERS]
    files = {}
    while pending:
        name = pending.pop()
        if name in files:
            continue
        path = SOURCE / (name + ".lean")
        code = path.read_text()
        require(not re.search(r"\b(axiom|admit|sorry|unsafe|native_decide|implemented_by)\b", code), path)
        deps = []
        for mod in re.findall(r"^import (\S+)$", code, flags=re.MULTILINE):
            if mod == "Std" or mod.startswith("Mathlib."):
                continue
            require((SOURCE / (mod + ".lean")).is_file(), mod)
            deps.append(mod)
        files[name] = deps
        pending.extend(deps)
    require(all(p.stem in files for p in SOURCE.glob("SafeFind*.lean")), files.keys())
    return files


def check(math, work, jobs, replay):
    lean, lake = (which(p) or str(Path.home() / ".elan/bin" / p) for p in ("lean", "lake"))
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)

    def run(args, data=None):
        proc = subprocess.run(args, cwd=math, env=env, text=True, input=data,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(proc.returncode == 0, (args, proc.stdout))
        return proc.stdout

    lib = math / ".lake/packages/mathlib"
    version = run([lean, "--version"]).strip()
    require("4.19.0" in version and KERNEL in version, version)
    require(run(["git", "-C", str(lib), "rev-parse", "HEAD"]).strip() == MATHLIB, lib)
    require(not run(["git", "-C", str(lib), "status", "--porcelain", "--untracked-files=no"]), lib)
    paths = [str((math / p).resolve()) for p in
             run([lake, "env", "printenv", "LEAN_PATH"]).strip().split(os.pathsep) if p]
    paths.remove(str((math / ".lake/build/lib/lean").resolve()))
    require(str((lib / ".lake/build/lib/lean").resolve()) in paths, paths)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + paths)
    print(version, "Mathlib", MATHLIB, flush=True)
    cmd = [lean, "-t", "0", "-DwarningAsError=true", "-j", "3", "--root=" + str(SOURCE)]

    def build(name):
        return checked(run(cmd + ["-o", str(work / (name + ".olean")), str(SOURCE / (name + ".lean"))]))

    modules = inputs()
    order = TopologicalSorter(modules)
    order.prepare()
    seen = set()
    count = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready = order.get_ready()
            for names in pool.map(build, ready):
                seen.update(names)
                count += 1
                if count % 25 == 0:
                    print(count, "of", len(modules), "files", flush=True)
            order.done(*ready)
    query = "".join("import " + name + "\n" for name in ENTRIES)
    query += "#check SafeFind.Raw.binary\n#check SafeFind.Raw.filed\n"
    query += "".join("#print axioms SafeFind." + name + "\n" for name in PROOFS)
    log = run(cmd + ["--stdin"], query)
    names = checked(log)
    require(names == {"SafeFind." + name for name in PROOFS}, names)
    print(log, end="")
    print(count, "modules,", len(names), "requested checks,", len(seen | names),
          "distinct declarations reporting at most standard axioms", flush=True)
    if replay:
        for module, reader in READERS:
            printed = run(cmd + ["-s", "65536", "--run", str(SOURCE / (module + ".lean"))])
            subprocess.run([sys.executable, "-B", str(ROOT / "experiments" / (reader + ".py"))],
                           input=printed, cwd=ROOT, text=True, check=True)
        subprocess.run([sys.executable, "-B", str(ROOT / "experiments" /
                        "keeping_one_solution_by_deleting_a_single_pair_pattern.py")],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--math", type=Path, default=ROOT.parent / "math")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(args.math.resolve(), Path(tmp), args.jobs, args.replay)
