import SafeFindExhibit

/-!
The visible promise refers to the actual matrix, a checked bank,
and the existence of one remaining extension after the reply. No
test for that last property occurs in the charged caller.
-/
namespace SafeFind.Strip

def Admits (a l : ℕ) (p : Source) (h : History) :=
  ∃ v, Witness a l p h l v

def Prepared (a l : ℕ) (p : Source) (h : History) (r : Bank) :=
  ∀ z∈examples a l r, CheckedExample a l p h z.1 z.2.1 z.2.2.1 z.2.2.2

def Choice (S D : Schedule) (send : Display) (c : Machine.Table) (clock : Bound) :=
  ∀ p, Padding.Shape p →
  let a := grid p.1
  let l := releases p.1
  ∀ h r g, Ready (S p.1) (D p.1) p h r g → Prepared a l p h r → Admits a l p h →
    let input := send (p,h,r,g)
    ∃ t b, t ≤ clock.eval input.length ∧ (Machine.run c input t).1=0 ∧
      (Machine.run c input t).2.2 = serialize (b : Ban) ∧ b.1∈g ∧ Admits a l p (h++[b])

variable {a l : ℕ} {p : Source} {h : History} {b : Ban}

theorem admits_iff (shape : Padding.Shape p) (d : Layout p.1 a l) (ok : InRange p.1 h) :
    Admits a l p h ↔ Live p h := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,witness_true shape d ok hv⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv,_⟩ := (final_equivalence shape d ok).mp hx
    exact ⟨_,hv⟩

theorem next_range (ok : InRange p.1 h) (good : Valid p.1 b.1) :
    InRange p.1 (h++[b]) := by
  intro k mem
  rcases List.mem_append.mp mem with m|m
  · exact ok _ m
  · rwa [List.mem_singleton.mp m]

theorem survives_iff (shape : Padding.Shape p) (d : Layout p.1 a l)
    (ok : InRange p.1 h) (good : Valid p.1 b.1) (live : Live p h) :
    Admits a l p (h++[b]) ↔ Avoid p h b := by
  rw [admits_iff shape d (next_range (p:=p) ok good)]
  refine ⟨?_,fun f => f.keep live⟩
  rintro ⟨v,⟨len,clean⟩,sat⟩ x _ all
  have old : Target p h v := ⟨⟨len,fun u mem => clean u (List.mem_append_left _ mem)⟩,sat⟩
  rw [← all _ old]
  exact clean _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem promise_iff (S D : Schedule) (send : Display) (c : Machine.Table) (clock : Bound) :
    Choice S D send c clock ↔ OnSquares S D send c clock := by
  constructor
  · intro serve p shape h r g go yes
    have d := square_layout shape
    have adm := (admits_iff shape d go.legal.1).mpr yes
    obtain ⟨t,b,w,halt,rep,mem,safe⟩ := serve p shape h r g go (displayed shape d go) adm
    exact ⟨t,b,w,halt,rep,mem,(survives_iff shape d go.legal.1 (go.full mem).1 yes).mp safe⟩
  · intro serve p shape a l h r g go _ adm
    have d := square_layout shape
    have yes := (admits_iff shape d go.legal.1).mp adm
    obtain ⟨t,b,w,halt,rep,mem,safe⟩ := serve p shape h r g go yes
    exact ⟨t,b,w,halt,rep,mem,(survives_iff shape d go.legal.1 (go.full mem).1 yes).mpr safe⟩

/-- The solver, single program and polynomial price are fixed before
the live premise. The printed measurements, all examples, all aborts
and the final projection are included. -/
theorem fromTable (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n)
    (c : Machine.Table) (clock : Bound) :
    ∃ solver : Source → Answer, ∃ fee : Source → ℕ, ∃ b : Bound,
      Plan solver fee ∧ (∀ p, fee p + wt (solver p) ≤ b.eval (wt p)) ∧
      (∀ p, Checked p (solver p)) ∧
      (∀ p, (¬∃ w, Good p w) → solver p = []) ∧
      (Choice S D tape c clock → ∀ p, (∃ w, Good p w) → ∃ w ∈ solver p, Good p w) := by
  rw [promise_iff]
  exact fromSquares S D cs cd hd pos tape tape_code c clock

#print axioms promise_iff
#print axioms fromTable
end SafeFind.Strip
