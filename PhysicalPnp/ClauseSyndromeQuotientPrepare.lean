import PhysicalPnp.ClauseSyndromeQuotient

/-! Remove binary cells until none remain, and lift successive witnesses
back through the saved sequence of pivots in the reverse order. The length
of the residual decreases by exactly one for each successful pass. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient

inductive Plan (r : ℕ)
  | last (cs : List (Cell r)) (target : Signal r)
  | pivot (frame : Frame r) (target : Signal r) (rest : Plan r)

def Plan.leaf : Plan r→List (Cell r) × Signal r
  | .last cs t=>(cs,t)
  | .pivot _ _ p=>p.leaf

def Plan.steps : Plan r→ℕ
  | .last _ _=>0
  | .pivot _ _ p=>p.steps+1

def Plan.restore : Plan r→List Choice→Option (List Choice)
  | .last _ _,ks=>some ks
  | .pivot f t p,ks=>(p.restore ks).bind (f.restore t)

def build : ℕ→List (Cell r)→Signal r→Plan r
  | 0,cs,t=>.last cs t
  | fuel+1,cs,t=>match locate cs with
    | none=>.last cs t
    | some f=>.pivot f t (build fuel f.next (project f.column t))

def prepare (cs : List (Cell r)) (t : Signal r) := build cs.length cs t

theorem equivalent (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) :
    (build fuel cs t).leaf.2∈outputs (build fuel cs t).leaf.1 ↔ t∈outputs cs := by
  induction fuel generalizing cs t with
  | zero=>rfl
  | succ fuel ih=>
    cases h : locate cs with
    | none=>simp [build,h,Plan.leaf]
    | some f=>
      obtain ⟨shape,valid⟩:=located _ _ h
      simpa only [build,h,Plan.leaf] using (ih f.next _).trans (shape ▸ step_iff f valid t)

theorem restores (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (yes : reading (build fuel cs t).leaf.1 ks=some (build fuel cs t).leaf.2) :
    ∃ls,(build fuel cs t).restore ks=some ls ∧ reading cs ls=some t := by
  induction fuel generalizing cs t with
  | zero=>exact ⟨ks,rfl,yes⟩
  | succ fuel ih=>
    cases h : locate cs with
    | none=>simpa only [build,h,Plan.leaf,Plan.restore] using ⟨ks,rfl,by simpa [build,h,Plan.leaf] using yes⟩
    | some f=>
      obtain ⟨shape,_⟩:=located _ _ h
      obtain ⟨as,hist,local_⟩:=ih f.next (project f.column t) (by simpa only [build,h,Plan.leaf] using yes)
      obtain ⟨out,found,ok⟩:=restore_step f t as local_
      exact ⟨out,by simp [build,h,Plan.restore,hist,found],shape ▸ ok⟩

theorem lengths (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) :
    (build fuel cs t).steps+(build fuel cs t).leaf.1.length=cs.length := by
  induction fuel generalizing cs t with
  | zero=>simp [build,Plan.steps,Plan.leaf]
  | succ fuel ih=>
    cases h : locate cs with
    | none=>simp [build,h,Plan.steps,Plan.leaf]
    | some f=>
      have shape:=(located _ _ h).1
      have count:=shrinks f
      rw [shape] at count
      have rec_:=ih f.next (project f.column t)
      simp only [build,h,Plan.leaf,Plan.steps]; omega

theorem terminal (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) (enough : cs.length≤fuel) :
    ∀c∈(build fuel cs t).leaf.1,binary c=none := by
  induction fuel generalizing cs t with
  | zero=>have e : cs=[] := List.length_eq_zero_iff.mp (by omega)
          simp [e,build,Plan.leaf]
  | succ fuel ih=>
    cases h : locate cs with
    | none=>simpa [build,h,Plan.leaf] using (locate_none cs).mp h
    | some f=>
      have less:=shrinks f
      rw [(located _ _ h).1] at less
      simpa [build,h,Plan.leaf] using (ih f.next (project f.column t) (by omega))

/-- A complete solver for the residual may be installed independently. -/
def runWith (solver : List (Cell r)→Signal r→Option (List Choice)) (cs : List (Cell r)) (t : Signal r) :=
  let p:=prepare cs t
  let core:=p.leaf
  (solver core.1 core.2).bind p.restore

theorem run_sound (solver : List (Cell r)→Signal r→Option (List Choice))
    (valid : ∀cs t ks,solver cs t=some ks → reading cs ks=some t)
    (cs : List (Cell r)) (t : Signal r) (out : List Choice) (found : runWith solver cs t=some out) :
    reading cs out=some t := by
  obtain ⟨ks,h,save⟩:=Option.bind_eq_some_iff.mp found
  obtain ⟨ls,eq,ok⟩:=restores cs.length cs t ks (valid _ _ _ h)
  exact Option.some.inj (eq.symm.trans save) ▸ ok

theorem run_complete (solver : List (Cell r)→Signal r→Option (List Choice))
    (valid : ∀cs t ks,solver cs t=some ks → reading cs ks=some t)
    (all_ : ∀cs t,(solver cs t).isSome=true ↔ t∈outputs cs)
    (cs : List (Cell r)) (t : Signal r) : (runWith solver cs t).isSome=true ↔ t∈outputs cs := by
  constructor
  · intro hit
    obtain ⟨ks,yes⟩:=Option.isSome_iff_exists.mp hit
    exact (reachable ..).mpr ⟨ks,run_sound solver valid cs t _ yes⟩
  · intro hit
    obtain ⟨ks,yes⟩:=Option.isSome_iff_exists.mp ((all_ ..).mpr ((equivalent cs.length cs t).mpr hit))
    obtain ⟨out,found,_⟩:=restores cs.length cs t ks (valid _ _ _ yes)
    simp [runWith,prepare,yes,found]

end PhysicalPnp.ClauseSyndrome.Quotient
