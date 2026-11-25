import PhysicalPnp.AnchoredWordWork
import PhysicalPnp.AnchoredWordCNFSize

/-! A charged compiler from raw bits to explicitly written integer samples.
The only exponential parameter in the bounds is the permitted number of
missing positions inside one clause. -/
namespace PhysicalPnp.AnchoredWord.Work

open AnchoredWordCNF (load)

def maxRules (L h : ℕ) := L*2^h
def maxStates (L h : ℕ) := 1+maxRules L h*(L+1)

theorem sizes (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (loaded : load h w = some ⟨n,rs⟩) :
    n ≤ w.length ∧ rs.length ≤ maxRules w.length h ∧ (states rs).length ≤ maxStates w.length h := by
  have limits : n ≤ w.length ∧ rs.length ≤ maxRules w.length h := by
    cases parsed : SpectralRawFormula.parse w with
    | none => simp [load, AnchoredWordCNF.loadWith, parsed] at loaded
    | some p =>
      cases comp : AnchoredWordCNF.compile h 1 p.formula with
      | none => simp [load, AnchoredWordCNF.loadWith, parsed, comp] at loaded
      | some out =>
        have eq : (⟨p.names.length,out⟩ : AnchoredWordCNF.Loaded) = ⟨n,rs⟩ := by
          simpa [load, AnchoredWordCNF.loadWith, parsed, comp] using loaded
        cases eq
        obtain ⟨names, count, _⟩ := SpectralRawFormula.parameter_bounds w p parsed
        exact ⟨names, (AnchoredWordCNF.compile_count h 1 p.formula _ comp).trans (Nat.mul_le_mul_right _ count)⟩
  have short : ∀ r ∈ rs, r.pattern.length ≤ n := AnchoredWordCNF.Size.load_width h w n rs loaded
  have widths (xs : List Ban) (each : ∀ r ∈ xs, r.pattern.length ≤ n) :
      (xs.map fun r => r.pattern.length).sum ≤ xs.length*n := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have a := each p (by simp)
      have b := ih (fun y hy => each y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  refine ⟨limits.1,limits.2,?_⟩
  have total := widths rs short
  have prod := Nat.mul_le_mul limits.2 limits.1
  rw [state_count, maxStates, Nat.mul_add, Nat.mul_one]
  omega

def emit (ds live : Dict) : List ℤ :=
  (RobustWitness.Mesh.vertices (ds.map fun q => decide (q ∈ live))).map (2 * ·)

theorem emit_eq (rs : List Ban) (n : ℕ) : emit (states rs) (reachable rs n) = samples rs n := by
  simp only [emit, samples, flags, Vector.toList_ofFn, List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (states rs) (fun q => decide (q ∈ reachable rs n))]

/-- Dictionary setup charges quadratic space/time for materializing every
prefix. The final pass charges a full membership scan per cell plus the
two amplitudes and final endpoint. -/
def outputFee (d : ℕ) := 2*(d+1)^2+d*(d+5)+2

def compileMesh (h : ℕ) (w : Word) : Meter (Option (List ℤ)) :=
  let parser := AnchoredWordCNF.Work.raw h w
  match parser.value with
  | none => ⟨none, parser.work+1⟩
  | some ⟨n,rs⟩ =>
    let ds := states rs
    let walk := run rs ds n
    ⟨some (emit ds walk.value), parser.work+walk.work+outputFee ds.length+1⟩

theorem compile_value (h : ℕ) (w : Word) :
    (compileMesh h w).value = (load h w).map (fun ⟨n, rs⟩ => samples rs n) := by
  simp only [compileMesh, AnchoredWordCNF.Work.raw_value]
  cases eq : load h w with
  | none => rfl
  | some p => obtain ⟨n,rs⟩ := p; exact congrArg some ((congrArg (emit (states rs)) (run_value rs n)).trans (emit_eq ..))

def bound (L h : ℕ) :=
  let d := maxStates L h
  let c := maxRules L h
  AnchoredWordCNF.Work.rawBound L h + (2*c+1+L*layerFee d c) + outputFee d + 1

theorem compile_work (h : ℕ) (w : Word) : (compileMesh h w).work ≤ bound w.length h := by
  have parser := AnchoredWordCNF.Work.raw_work h w
  simp only [compileMesh, AnchoredWordCNF.Work.raw_value]
  cases eq : load h w with
  | none => dsimp [bound]; omega
  | some p =>
    obtain ⟨n,rs⟩ := p
    dsimp only
    obtain ⟨hn,hc,hd⟩ := sizes h w n rs eq
    have fee : layerFee (states rs).length rs.length ≤ layerFee (maxStates w.length h) (maxRules w.length h) := by
      unfold layerFee edgeFee
      gcongr
    have out : outputFee (states rs).length ≤ outputFee (maxStates w.length h) := by unfold outputFee; gcongr
    have walk := run_work rs n
    have layers := Nat.mul_le_mul hn fee
    dsimp only [bound]
    omega

theorem written (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (loaded : load h w = some ⟨n,rs⟩) :
    (samples rs n).length ≤ 2*maxStates w.length h+1 := by
  rw [sample_count, ←state_count]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (sizes h w n rs loaded).2.2) 1

end PhysicalPnp.AnchoredWord.Work
