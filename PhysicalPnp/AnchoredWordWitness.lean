import PhysicalPnp.AnchoredWordRaw

/-! From one reachable state, follow one predecessor per bit. No final
state needs to store all the assignments that led to it. -/
namespace PhysicalPnp.AnchoredWord.Witness

def choices (prev : List (List Bool)) : List (List Bool × Bool) :=
  prev.flatMap fun q => [(q,false),(q,true)]

theorem choice (prev : List (List Bool)) (q : List Bool) (b : Bool) :
    (q,b) ∈ choices prev ↔ q ∈ prev := by cases b <;> simp [choices]

def parent (rs : List Ban) (i : ℕ) (q : List Bool) : Option (List Bool × Bool) :=
  (choices (reachable rs i)).find? fun e => decide (nextState rs e.1 e.2 = q)

private theorem prior (rs : List Ban) (i : ℕ) (q : List Bool) (hit : q ∈ reachable rs (i+1)) :
    ∃ u b, parent rs i q = some (u,b) ∧ u ∈ reachable rs i ∧ nextState rs u b = q ∧ Clear rs (i+1) q := by
  change q ∈ layer rs (i+1) (reachable rs i) at hit
  simp only [layer, List.mem_filter, decide_eq_true_eq, mem_images] at hit
  obtain ⟨u, mem, b, good⟩ := hit.2.1
  have live : (parent rs i q).isSome := List.find?_isSome.mpr
    ⟨(u,b), (choice ..).mpr mem, decide_eq_true good⟩
  obtain ⟨⟨v,c⟩, found⟩ := Option.isSome_iff_exists.mp live
  exact ⟨v,c,found,(choice ..).mp (List.mem_of_find?_eq_some found),
    of_decide_eq_true (List.find?_some (p:=fun e : List Bool × Bool => decide (nextState rs e.1 e.2 = q)) found),
    hit.2.2⟩

def back (rs : List Ban) : ℕ → List Bool → Option (List Bool)
  | 0, _ => some []
  | i+1, q => do
    let (u,b) ← parent rs i q
    return (← back rs i u) ++ [b]

theorem recover (rs : List Ban) (n : ℕ) (q : List Bool) (hit : q ∈ reachable rs n) :
    ∃ w, back rs n q = some w ∧ w.length = n ∧ Valid rs w ∧ summary rs w = q := by
  induction n generalizing q with
  | zero =>
    obtain ⟨w, len, valid, rfl⟩ := (mem_reachable ..).mp hit
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨[],rfl,rfl,valid,rfl⟩
  | succ i ih =>
    obtain ⟨u,b,found,mem,step,clear⟩ := prior rs i q hit
    obtain ⟨w,got,len,valid,rfl⟩ := ih u mem
    rw [transition] at step
    subst q
    refine ⟨w++[b],by simp [back,found,got],by simp [len],(valid_append_bit ..).mpr ⟨valid,?_⟩,rfl⟩
    simpa [len] using (clear_summary ..).mp clear

end PhysicalPnp.AnchoredWord.Witness
