import PhysicalPnp.FixedMirrorReader
import PhysicalPnp.ConeLoaderComparison

/-! A fixed two-phase representation realizes an integral linear observation
clock on every raw word. Both the cellular and one-head time statements
refer to the same total language and the same canonical input bits. -/
namespace PhysicalPnp.FixedMirror

/-- Two identical copies at time zero. Two radius-one ticks realize one
original tick, without a phase bit or any additional raw input. -/
def twice (D : LocalDevice) : LocalDevice where
  State := D.State × D.State
  finiteState := by letI := D.finiteState; infer_instance
  load o m := (D.load o m,D.load o m)
  tick l m r := (m.2,D.tick l.1 m.1 r.1)
  read c := D.read c.1
  quiescent := Prod.ext rfl D.quiescent

theorem double_row (D : LocalDevice) (x : Word) (t : ℕ) :
    evolve (twice D).tick ((twice D).start x) (2*t) =
      fun i => let a := evolve D.tick (D.start x) t i; (a,a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega]
    change tickLine (twice D).tick (tickLine (twice D).tick
      (evolve (twice D).tick ((twice D).start x) (2*t))) = _
    rw [ih]
    rfl

theorem double_output (D : LocalDevice) (x : Word) (t : ℕ) :
    (twice D).output x (2*t) = D.output x t := by
  unfold LocalDevice.output
  rw [double_row]
  rfl

/-- A total language with the ambient file layout and a single integral
linear observation clock. On the two-clause files it is ordinary SAT. -/
def language (x : Word) := (twice device).output x (3*x.length+3)

open FixedSearch.Crossing (bits quadratic)
open FixedSearch.Crossing.Files (Payload file file_length sat)
open FixedSearch.Crossing.Parallel (width)

theorem language_file (a b : Payload n) :
    language (file a b) = HistoryCNF.binarySATLanguage (file a b) := by
  unfold language
  rw [file_length, show 3*(8*n+11)+3 = 2*(3*width n+3) by unfold width; omega,
    double_output,canonical]

theorem local_linear : InLocalP language := by
  refine ⟨twice device,3*Polynomial.X+3,fun x => ?_⟩
  simp [language]

theorem ordinary_polynomial : InP language := inLocalP_iff_inP.mp local_linear

/-- The same input is decided at the local origin at 3L+3 ticks and
requires quadratically many transitions for the proposed ordinary head. -/
theorem matched (M : Machine) (decides : ∀x, ∃t,(M.run (M.initial x []) t).control=.halt (language x))
    (n : ℕ) (pos : 0<n) :
    ∃a : Payload n, let x := file a a
      (twice device).output x (3*x.length+3)=false ∧
      ∀t,(M.run (M.initial x []) t).control=.halt false → n*((n-1)/bits M)≤2*t := by
  obtain ⟨a,hard⟩ := quadratic M n pos (fun a b => by simpa only [language_file,sat] using decides (file a b))
  refine ⟨a,?_,hard⟩
  change language (file a a)=false
  simp [language_file,sat]

/-- A finite computation of the same detector. Its second return value
counts each update in the backwards causal cone, including blank cells. -/
def finiteOutput (D : LocalDevice) (x : Word) (t : ℕ) : Bool × ℕ :=
  let (cells,work) := contract D.tick t (segment (D.start x) (0-(t:ℤ)) (2*t+1))
  (cells.head?.any D.read,work)

theorem finiteOutput_spec (D : LocalDevice) (x : Word) (t : ℕ) :
    finiteOutput D x t = (D.output x t,t^2) := by
  simp only [finiteOutput,contract_cone]
  rfl

end PhysicalPnp.FixedMirror
