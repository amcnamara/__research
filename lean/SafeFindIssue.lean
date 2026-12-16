import SafeFindPromise

/- The public instruction is formed without any reply, target-existence
test, or application of the rule. The flag says whether to call it. -/
namespace SafeFind

abbrev Action := Reply × Answer
abbrev Order := Bool × Query × Action

def spareBatch : Batch := (((0,0),false,false),[])

def inspect (p : Source) (b : Batch) : Action :=
  let hit := verify p b.2
  if hit.isEmpty then ([b.1],[]) else ([],hit)

def arrange (s d m : ℕ) (p : Source) (h : History) (r : Bank) : Order :=
  let g := eligible p.1 d (columns r)
  let q : Query := (p,h,r,g)
  if g.isEmpty then (false,q,[],verify p (words p.1 m h []))
  else
    let scarce := short s r
    if scarce.isEmpty then (true,q,[],[])
    else (false,q,inspect p (scarce.headD spareBatch))

def issue (S D : Schedule) (p : Source) (h : History) : Order :=
  arrange (S p.1) (D p.1) (limit p.1 (D p.1) + 1) p h (report p.1 (S p.1) h)

/-- Return an actual verified answer, reject, or append one new ban.
The condition y is used only to prove success in the live case. -/
def Progress (p : Source) (h : History) (y : Prop) (a : Action) : Prop :=
  (a.1 = [] ∧ Checked p a.2 ∧ (y → Live p h → a.2 ≠ [])) ∨
  (∃ b, a = ([b],[]) ∧ Full p.1 h b.1 ∧ (y → Live p h → Live p (h ++ [b])))

variable {p : Source} {h : History} {s d : ℕ} {y : Prop}

theorem inspect_progress {b : Batch} (pos : 0<s) (ok : Legal p.1 h)
    (rare : b ∈ short s (report p.1 s h)) : Progress p h y (inspect p b) := by
  obtain ⟨full,all⟩ := complete_short pos ok.1 rare
  have checked := verify_checked p b.2
  unfold inspect
  dsimp only
  split
  · rename_i none
    refine Or.inr ⟨b.1,rfl,full,?_⟩
    rintro _ ⟨w,hw,gw⟩
    have diff : observe w b.1.1 ≠ b.1.2 := by
      intro eq
      exact verify_hit ((all w).mpr ⟨hw,eq⟩) gw (List.isEmpty_iff.mp none)
    exact ⟨w,hw.snoc diff,gw⟩
  · rename_i yes
    exact Or.inl ⟨rfl,checked,fun _ _ bad => yes (List.isEmpty_iff.mpr bad)⟩

theorem final_progress (pos : 0<s) (ok : Legal p.1 h)
    (z : eligible p.1 d (columns (report p.1 s h)) = []) :
    Progress p h y ([],verify p (words p.1 (limit p.1 d + 1) h [])) := by
  refine Or.inl ⟨rfl,verify_checked ..,?_⟩
  rintro _ ⟨w,hw,good⟩
  exact verify_hit ((terminal_complete ok.1
    (fun e => (column_iff pos ok.1 e).mpr) z w).mpr hw) good

def Proper (s d : ℕ) (p : Source) (h : History) (y : Prop) (o : Order) : Prop :=
  (o.1 = true ∧ ∃ r g, o.2.1 = (p,h,r,g) ∧ Ready s d p h r g) ∨
  (o.1 = false ∧ Progress p h y o.2.2)

theorem proper (S D : Schedule) (pos : 0 < S p.1) (ok : Legal p.1 h) :
    Proper (S p.1) (D p.1) p h y (issue S D p h) := by
  unfold issue arrange
  dsimp only
  split
  · rename_i term
    exact Or.inr ⟨rfl,final_progress pos ok (List.isEmpty_iff.mp term)⟩
  · rename_i go
    split
    · rename_i ask
      exact Or.inl ⟨rfl,_,_,rfl,ready pos ok
        (fun z => go (List.isEmpty_iff.mpr z)) (List.isEmpty_iff.mp ask)⟩
    · rename_i few
      refine Or.inr ⟨rfl,inspect_progress pos ok ?_⟩
      revert few
      cases short (S p.1) (report p.1 (S p.1) h) <;> simp

theorem public_call (S D : Schedule) (pos : 0 < S p.1) (ok : Legal p.1 h)
    (ask : (issue S D p h).1 = true) :
    ∃ r g, (issue S D p h).2.1 = (p,h,r,g) ∧ Ready (S p.1) (D p.1) p h r g := by
  rcases proper (y:=True) S D pos ok with a | b
  · exact a.2
  · simp [ask] at b

#print axioms public_call

end SafeFind
