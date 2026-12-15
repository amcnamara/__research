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
ENTRIES = ["ExtractFormula", "ExtractAccessLimit", "ExtractSlowdown", "ExtractMisleading"]
PROOFS = [
    "Loop.Binary.extraction",
    "Machine.Fetch.simulate",
    "Machine.Fetch.coincides",
    "Loop.Prepared.caller",
    "Loop.Prepared.recoverLaw",
    "Loop.Prepared.extraction",
    "Loop.Prepared.physicalSearch",
    "Loop.Prepared.Whole.charged",
    "Loop.Prepared.Whole.fromString",
    "Loop.Formula.same",
    "Loop.Formula.bounded",
    "Loop.Formula.search",
    "Loop.Print.exact_law",
    "Loop.Print.public_clock",
    "Loop.Prepared.unavoidable",
    "Loop.Prepared.shared_clock",
    "Loop.Print.after_translation",
    "Loop.Circuit.never_false",
    "Reader.conditional_iff",
    "Odd.power_at",
    "Hostile.actual_pair",
    "Hostile.flat_header",
]


# Exercise the interpreter on a tiny table with a two-bit output header.
# Here echo tests a single bus cell against one coin, with a separate timeout.
# The physical test enumerates a three-bit cell source, three independent
# coins and six deadlines. The first answer controls the next read. A
# permanently stuck cell is reachable only when the first answer is one.
# The list test sends both timeout defaults through the actual list boxes.
PROBES = """import ExtractFormula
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
def printer : Code where
  n := 7
  halt s := if s=6 then some 0 else if s=7 then some 1 else none
  port s := if s=0 then 5 else if s=1 then 1 else if s=2 then 7 else
    if s=3 then 3 else 2
  step s _ _ b _ :=
    let z : Fin 8 := if s=0 then (if b=0 then 1 else 2)
      else if s=2 then (if b=0 then 4 else 3)
      else if s=3 then (if b=0 then 4 else 5)
      else if s=5 then 5 else if b=0 then 6 else 7
    ⟨z,0,0,0,0,0⟩

def consumer : Code where
  n := 4
  halt s := if s=3 then some 0 else if s=4 then some 1 else none
  port s := if s=1 then 0 else 14
  step s l r b c :=
    if s=0 then ⟨1,if c=0 then 2 else 3,0,1,1,if b=0 then 2 else 1⟩
    else if s=1 then ⟨2,0,if b+c=0 then 2 else 3,2,2,2⟩
    else ⟨if b+c+l.getD 0+r.getD 0=0 then 3 else 4,0,0,0,0,0⟩

def mock (x y lock : Bit) : Bus := fun d _ _ _ =>
  if d=1 then x else if d=2 then y else if d=3 then lock else 0

def coinWord (q : ℕ) : ℕ → Bit := fun i => if q.testBit i then 1 else 0

def exercise (i : ℕ) : ℕ × ℕ × ℕ :=
  let t := i / 64
  let x := coinWord i 3
  let y := coinWord i 4
  let lock := coinWord i 5
  let s := coinWord (i%8)
  let p := Prepared.panel printer (mock x y lock) t
  let wanted : Option Bit :=
    if t<3 ∨ (x=1 ∧ (lock=1 ∨ t<4)) then none else some (x+y+s 0+s 1+s 2)
  let u := Fetch.result consumer p s t
  let v := (Fetch.double consumer).out (Fetch.track p) (Fetch.spread s) (4*t)
  (if wanted.isSome then 1 else 0,
   if wanted.isSome && lock=1 then 1 else 0,
   if u=wanted ∧ v=wanted then 0 else 1)

def sent (x lock : Bit) (t : ℕ) : ℕ × ℕ :=
  let p := Prepared.panel printer (mock x 1 lock) t
  let call := Binary.send (Fetch.double consumer) (4*t) (4*t)
    (fun d i j k => (Fetch.track p (⟨d%15,Nat.mod_lt _ (by decide)⟩) i j k).val)
    (fun i => (Fetch.spread (coinWord 3) i).val)
  (call 0, call 1)

#eval ((Fetch.double consumer).n+1, ((List.range 384).map exercise).foldl
  (fun (x,y,z) (a,b,c) => (x+a,y+b,z+c)) (0,0,0))
#eval [sent 0 1 3, sent 1 0 3, sent 1 0 4, sent 1 1 4]
def writer : Code where
  n := 3
  halt s := if s=3 then some 0 else none
  port s := if s=0 then 5 else if s=1 then 1 else 2
  step s _ _ b _ :=
    if s=0 then ⟨if b=0 then 1 else 3,3,3,1,0,0⟩
    else if s=1 then ⟨2,if b=0 then 2 else 3,0,2,0,0⟩
    else ⟨3,if b=0 then 2 else 3,0,0,1,1⟩

def tapeSource (x y : Bit) : Bus := fun d i j k =>
  if j=0 ∧ k=0 then
    if d=1 ∧ i=1 then y else if d=2 ∧ i=0 then x else 0
  else 0

def wholeTest (q : ℕ) : Bool :=
  let x := coinWord q 0
  let y := coinWord q 1
  let j := (coinWord q 2).val
  let k := (coinWord q 3).val
  let d : Fin 15 := ⟨(q/16)%15,Nat.mod_lt _ (by decide)⟩
  let i := if q/240=4 then 1000000 else q/240
  let answer := if d=0 ∧ j=0 ∧ k=0 then
    (if i=0 then x else if i=1 then y else if i=2 then 1 else 0)
    else 0
  Prepared.panel (Prepared.Whole.cell writer) (tapeSource x y) 10 d i j k == some answer

#eval ((List.range 1200).filter wholeTest).length
#eval let f := fun t i => Prepared.panel (Prepared.Whole.cell writer) (tapeSource 0 0) t 0 i 0 0
      [f 9 2, f 9 3, f 10 3, f 9 1000000, f 10 1000000]
def formula : Formula.Tree 3 :=
  .gate ⟨0,0,0,1⟩ (.gate ⟨0,1,1,0⟩ (.name 0) (.name 2))
    (.gate ⟨0,1,1,1⟩ (.name 1) (.gate ⟨1,1,0,0⟩ (.name 0) .off))

def reading (q : ℕ) : Bit :=
  let D := Formula.build formula
  D.trace (fun i => coinWord q i.val) (Formula.lower formula []).ins.length D.out.val

def trialGate (i : ℕ) : Bool :=
  let f := coinWord i
  let e : Formula.Tree 2 := .gate ⟨f 0,f 1,f 2,f 3⟩ (.name 0) (.name 1)
  let row := (Formula.table e).getD (4+(f 5).val) []
  let b := (row.getD (f 4).val []).getD 0 false
  b == (f (2*(f 5).val+(f 4).val) == 1)

#eval (Binary.width (Formula.table formula),Binary.inputLength (Formula.table formula),
  Formula.setup formula,(List.range 8).map reading)
#eval ((List.range 64).filter trialGate).length
#eval Binary.width (Formula.table (v:=0) .off)
"""

OBSERVED = [
    "(2, 1)",
    "[some [0, 0], some [1, 1], some [0, 0], some [1, 1]]",
    "13", "1", "100000", "100000", "0", "320793", "100000", "95510",
    "(41, 128, 48, 0)",
    "[(1, 1), (0, 1), (0, 0), (0, 1)]",
    "1200",
    "[some 1, none, some 0, none, some 0]",
    "(3, 882, 13274, [0, 0, 0, 1, 1, 0, 1, 0])",
    "64", "0",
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
    query = imports + "open PublicExtraction\n#check Loop.Binary.extraction\n#check Loop.Prepared.physicalSearch\n"
    query += "#check Loop.Prepared.Whole.fromString\n"
    query += "#check Loop.Formula.search\n"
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
