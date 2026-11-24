import PhysicalPnp.ClauseSyndromeAxisTrial

/-! A polynomial witness decoder for arbitrary axis-aligned boards. At each
cell it tries at most two suffix flows, then commits to one actual setting. -/
namespace PhysicalPnp.ClauseSyndrome.Axis

open scoped symmDiff

def choose (c : Cell r) (cs : List (Cell r)) (t : Signal r) : Measured Choice :=
  let off := fit cs t
  if off.value then ⟨.off,off.trials,off.probes⟩ else
    let left := fit cs (c.left ∆ t)
    ⟨if left.value then .left else .right,off.trials+left.trials,off.probes+left.probes⟩

def report : List (Cell r) → Signal r → Measured (Option (List Choice))
  | [],t=>⟨if t=∅ then some [] else none,0,0⟩
  | c::cs,t=>
    let k := choose c cs t
    let tail := report cs (c.read k.value ∆ t)
    ⟨tail.value.map (k.value::·),k.trials+tail.trials,k.probes+tail.probes⟩

def solve (cs : List (Cell r)) (t : Signal r) := (report cs t).value

theorem solve_cons (c : Cell r) (cs : List (Cell r)) (t : Signal r) :
    solve (c::cs) t=(solve cs (c.read (choose c cs t).value ∆ t)).map ((choose c cs t).value::·) := rfl

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice) (found : solve cs t=some ks) :
    reading cs ks=some t := by
  induction cs generalizing t ks with
  | nil=>
    by_cases eq : t=∅ <;> simp [solve,report,eq] at found
    subst ks
    simpa [reading] using eq.symm
  | cons c cs ih=>
    rw [solve_cons] at found
    obtain ⟨z,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    simp [reading,ih _ _ hit]

private theorem choose_complete (c : Cell r) (cs : List (Cell r)) (axes : Aligned cs)
    (t : Signal r) (yes : t∈outputs (c::cs)) : c.read (choose c cs t).value ∆ t∈outputs cs := by
  obtain ⟨k,ok⟩ := (mem_cons ..).mp yes
  cases h0 : (fit cs t).value with
  | true=>simpa [choose,h0,Cell.read] using (fit_iff cs axes t).mp h0
  | false=>
    cases h1 : (fit cs (c.left ∆ t)).value with
    | true=>simpa [choose,h0,h1,Cell.read] using (fit_iff cs axes _).mp h1
    | false=>
      cases k with
      | off=>have good := (fit_iff cs axes t).mpr (by simpa [Cell.read] using ok)
             simp [h0] at good
      | left=>have good := (fit_iff cs axes (c.left ∆ t)).mpr ok
              simp [h1] at good
      | right=>simpa [choose,h0,h1] using ok

theorem complete (cs : List (Cell r)) (axes : Aligned cs) (t : Signal r) :
    (solve cs t).isSome=true ↔ t∈outputs cs := by
  constructor
  · rintro hit
    obtain ⟨ks,got⟩ := Option.isSome_iff_exists.mp hit
    exact (reachable ..).mpr ⟨ks,sound cs t ks got⟩
  · induction cs generalizing t with
    | nil=>simp [outputs,solve,report]
    | cons c cs ih=>
      intro possible
      have tail : Aligned cs := fun d hd=>axes d (List.mem_cons_of_mem _ hd)
      obtain ⟨ks,hit⟩ := Option.isSome_iff_exists.mp (ih tail _ (choose_complete c cs tail t possible))
      simp [solve_cons,hit]

private theorem choose_work (c : Cell r) (cs : List (Cell r)) (t : Signal r) :
    (choose c cs t).trials≤2 ∧ (choose c cs t).probes≤2*probeCap r cs.length := by
  have off := fit_probes cs t
  have left := fit_probes cs (c.left ∆ t)
  cases h : (fit cs t).value <;> simp only [choose,h,Bool.false_eq_true,if_false,if_true]
  · exact ⟨by simp [fit],by omega⟩
  · exact ⟨by simp [fit],by omega⟩

/-- Counts actual max-flow runs and their metered arc-eligibility and path
lookups. Every run has at most r+m+2 vertices and r+m+r²m unit records. -/
theorem work (cs : List (Cell r)) (t : Signal r) :
    (report cs t).trials≤2*cs.length ∧ (report cs t).probes≤2*cs.length*probeCap r cs.length := by
  induction cs generalizing t with
  | nil=>simp [report]
  | cons c cs ih=>
    obtain ⟨localRuns,localCost⟩ := choose_work c cs t
    obtain ⟨runs,spent⟩ := ih (c.read (choose c cs t).value ∆ t)
    have up := cap_mono (r:=r) le_rfl (Nat.le_succ cs.length)
    simp only [report,List.length_cons]
    constructor
    · omega
    · calc _ ≤ 2*probeCap r cs.length+2*cs.length*probeCap r cs.length := Nat.add_le_add localCost spent
           _ = 2*(cs.length+1)*probeCap r cs.length := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ up

end PhysicalPnp.ClauseSyndrome.Axis
