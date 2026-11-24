import PhysicalPnp.HistoryWriterSchedule
import PhysicalPnp.BinarySATLiteralWriter

/-! Compiling absolute tape accesses into unit moves. Each visit starts and
ends at the origin, which gives a direct quadratic bound for a complete
copy-or-constant output plan. -/

namespace PhysicalPnp.HistoryWriter.Access

open Schedule ConeLoader
open private prefixTape extend from PhysicalPnp.BinarySATLiteralWriter

def visit (i : ℕ) (next : S→Mark→S) (paint : S→Mark→Mark→Mark) : List (Op S) :=
  List.replicate i (.move .right) ++ [.act next paint] ++ List.replicate i (.move .left)

private theorem walk (d : Direction) (i : ℕ) (raw : ℤ→Mark) (s : Store S) :
    execute (List.replicate i (.move d)) raw s =
      {s with pos:=s.pos+(i:ℤ)*d.offset} := by
  induction i generalizing s with
  | zero => simp [execute]
  | succ i ih =>
    rw [List.replicate_succ]
    change execute _ raw (step raw (.move d) s)=_
    rw [ih]
    congr 1
    simp [step]
    ring

theorem visited (i : ℕ) (next : S→Mark→S) (paint : S→Mark→Mark→Mark)
    (raw out : ℤ→Mark) (s : S) :
    execute (visit i next paint) raw ⟨0,s,out⟩ =
      ⟨0,next s (raw i),Function.update out (i:ℤ) (paint s (raw i) (out i))⟩ := by
  simp only [visit,execute_append,walk]
  simp [execute,step,Direction.offset]

@[simp] theorem visit_length (i : ℕ) (next : S→Mark→S) (paint : S→Mark→Mark→Mark) :
    (visit i next paint).length=2*i+1 := by simp [visit]; omega

abbrev Job := ℕ × (Mark→Mark)

def copy (j : Job) (to_ : ℕ) : List (Op Mark) :=
  visit j.1 (fun _ m=>m) (fun _ _ p=>p) ++ visit to_ (fun s _=>s) (fun s _ _=>j.2 s)

def rendered (raw : ℤ→Mark) (j : Job) := j.2 (raw j.1)

private theorem copied (raw out : ℤ→Mark) (s : Mark) (j : Job) (to_ : ℕ) :
    execute (copy j to_) raw ⟨0,s,out⟩ =
      ⟨0,raw j.1,Function.update out (to_:ℤ) (rendered raw j)⟩ := by
  simp [copy,visited,rendered]

def program : List Job → ℕ → List (Op Mark)
  | [], _ => []
  | j::js,i => copy j i ++ program js (i+1)

theorem program_length (jobs : List Job) (i n : ℕ) (bounded : ∀j∈jobs,j.1≤n) :
    (program jobs i).length ≤ jobs.length*(2*n+2*(i+jobs.length)+2) := by
  induction jobs generalizing i with
  | nil => simp [program]
  | cons j js ih =>
    have rest := ih (i+1) fun a ha=>bounded a (.tail _ ha)
    have h := bounded j (.head _)
    simp only [program,copy,List.length_append,visit_length,List.length_cons]
    rw [show i+(js.length+1)=(i+1)+js.length by omega,Nat.add_mul,one_mul]
    omega

private theorem printed (raw : ℤ→Mark) (s : Mark) (xs : List Mark) (jobs : List Job) :
    ∃ final, execute (program jobs xs.length) raw ⟨0,s,prefixTape xs⟩ =
      ⟨0,final,prefixTape (xs++jobs.map (rendered raw))⟩ := by
  induction jobs generalizing s xs with
  | nil => exact ⟨s,by simp [program,execute]⟩
  | cons j js ih =>
    obtain ⟨r,h⟩ := ih (raw j.1) (xs++[rendered raw j])
    refine ⟨r,?_⟩
    rw [program,execute_append,copied,←extend]
    simpa [List.append_assoc] using h

def writer (jobs : List Job) := machine markIndex (program jobs 0) .blank
def output (jobs : List Job) := display markIndex (program jobs 0) .blank

/-- Jobs can emit arbitrary marks. A delimiter after the last bit gives the
fresh full-tape format expected by the native many-one reduction. -/
theorem emits (jobs : List Job) (x y : Word)
    (spec : jobs.map (rendered (layout x [])) = y.map Mark.bit ++ [.delimiter]) :
    let M := writer jobs
    let c := M.run (M.initial x []) ((program jobs 0).length+1)
    c.control=.halt true ∧ MachineReduction.Fresh M (output jobs) y c := by
  have h := run markIndex (program jobs 0) .blank x
  obtain ⟨r,cert⟩ := printed (layout x []) .blank [] jobs
  have fresh : prefixTape []=(fun _=>Mark.blank) := by
    funext j; simp [prefixTape]
  simp only [List.length_nil,List.nil_append,spec,fresh] at cert
  change execute (program jobs 0) (layout x []) (initial .blank)=_ at cert
  rw [cert] at h
  exact ⟨h.1,h.2.1,h.2.2.trans (by funext i; simp [prefixTape,layout])⟩

end PhysicalPnp.HistoryWriter.Access
