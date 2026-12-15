"""Rebuild the finite EXTRACT program, public law, and independent controls.

Run on an unpacked Git archive. Pass the sibling Mathlib project to --math.
The imported project path deliberately excludes any ordinary local build.
The executable checks below are interface probes, not a supplied SAT reader.
"""

from argparse import ArgumentParser
import os
from pathlib import Path
import re
from shutil import which
import subprocess
from tempfile import TemporaryDirectory


MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
KERNEL = "6caaee842e94"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[1]
ENTRIES = ["ExtractChecked", "ExtractPolarity", "ExtractSlowdown", "ExtractMisleading"]
PROOFS = [
    "Loop.Binary.extraction",
    "Loop.Print.exact_law",
    "Loop.Print.public_clock",
    "Loop.Print.after_translation",
    "Loop.Circuit.never_false",
    "Reader.conditional_iff",
    "Odd.power_at",
    "Hostile.actual_pair",
    "Hostile.flat_header",
]


# Exercise the interpreter on a tiny table with a two-bit output header.
# Here echo tests a single bus cell against one coin, with a separate timeout.
PROBES = """import ExtractChecked
open PublicExtraction PublicExtraction.Loop
open Machine

def echo : Code where
  n := 2
  halt s := if s=0 then none else some (if s=1 then 1 else 0)
  port _ := 1
  step _ _ _ v b := ⟨if v=b then 1 else 2,0,0,0,0,0⟩

def testCode (time bit fallback : ℕ) : SearchCode :=
  ⟨.const 1,.const 1,.invoke echo (.const 1) (.const time)
    (.const bit) (.coin .top) (.const fallback)⟩

def table : Binary.Grid :=
  [[[false,false],[false,false],[true,false]],
   [[false,false],[false,false],[false,false]],
   [[false,false],[false,false],[false,false]]]

def answer (time bit fb : ℕ) (b : Bit) :=
  Binary.run (testCode time bit fb) table [b]

#eval (Binary.width table, Binary.budget (testCode 0 1 1) table)
#eval [answer 0 1 0 1, answer 0 1 1 0, answer 1 1 1 0, answer 1 1 0 1]
#eval Binary.execute (.op .limited (.const 10000) (.const 13)) ⟨table,[],[]⟩
#eval Binary.execute (.total .size (.input (.const 0) .top (.const 0))) ⟨table,[],[]⟩
#eval Binary.execute (.total (.const 100000) (.const 1)) ⟨table,[],[]⟩
#eval (Binary.collect 100000 id).length
#eval Binary.execute (.op .limited (.const 100000) (.const 0)) ⟨table,[],[]⟩
#eval Binary.fee (.op .limited (.const 10000) (.const 13)) ⟨table,[],[]⟩
#eval Binary.seek (Binary.collect 100000 id) 99999
#eval Binary.toll (testCode 1 1 0) table [1]
"""

OBSERVED = [
    "(2, 1)",
    "[some [0, 0], some [1, 1], some [0, 0], some [1, 1]]",
    "13", "1", "100000", "100000", "0", "320793", "100000", "95510",
]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def audit(log):
    names = []
    for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        deps = set(values.replace("\n", " ").split(", ")) - {""}
        require(deps <= STANDARD, (name, deps - STANDARD))
        names.append(name)
    require("sorryAx" not in log and "warning:" not in log, log)
    return names


def build(math, work):
    project = math / ".lake" / "packages" / "mathlib"
    lean, lake = (which(x) or str(Path.home() / ".elan" / "bin" / x) for x in ["lean", "lake"])
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)

    def run(args, stdin=None):
        r = subprocess.run(args, input=stdin, cwd=math, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(r.returncode == 0, (args, r.stdout))
        return r.stdout.strip()

    version = run([lean, "--version"])
    require("4.19.0" in version and KERNEL in version, version)
    require(run(["git", "-C", str(project), "rev-parse", "HEAD"]) == MATHLIB, project)
    require(not run(["git", "-C", str(project), "status", "--porcelain", "--untracked-files=no"]),
            "Modified tracked Mathlib sources")
    paths = [Path(p).resolve() if Path(p).is_absolute() else (math / p).resolve()
             for p in run([lake, "env", "printenv", "LEAN_PATH"]).split(os.pathsep) if p]
    paths = [p for p in paths if p != (math / ".lake/build/lib/lean").resolve()]
    require((project / ".lake/build/lib/lean").resolve() in paths, paths)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [work] + paths))
    print(version, "Mathlib", MATHLIB, flush=True)
    source = ROOT / "lean"
    command = [lean, "-j", "3", "-t", "0", "-DwarningAsError=true", "--root=" + str(source)]
    modules, declarations = set(), set()

    def compile_module(name):
        if name in modules:
            return
        f = source / (name + ".lean")
        code = f.read_text()
        require(re.search(r"\b(?:axiom|admit|sorry|unsafe|native_decide|implemented_by)\b", code) is None, f)
        for dep in re.findall(r"^import (\S+)$", code, flags=re.MULTILINE):
            if dep.startswith("Extract"):
                compile_module(dep)
            else:
                require(dep.startswith("Mathlib."), dep)
        log = run(command + ["-o", str(work / (name + ".olean")), str(f)])
        declarations.update(audit(log))
        modules.add(name)

    for root in ENTRIES:
        compile_module(root)
        print(root, len(modules), "modules so far", flush=True)
    imports = "".join("import " + t + "\n" for t in ENTRIES)
    query = imports + "open PublicExtraction\n#check Loop.Binary.extraction\n"
    query += "".join("#print axioms " + t + "\n" for t in PROOFS)
    log = run(command + ["--stdin"], query)
    checks = audit(log)
    require(set(checks) == {"PublicExtraction." + t for t in PROOFS}, checks)
    print(log)
    smoke = run(command + ["--stdin"], PROBES)
    require(smoke.splitlines() == OBSERVED, smoke)
    print(smoke)
    print(len(modules), "modules,", len(declarations), "distinct declarations reporting standard axioms")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--math", type=Path, default=ROOT.parent / "math")
    with TemporaryDirectory() as build_dir:
        build(parser.parse_args().math.resolve(), Path(build_dir))
