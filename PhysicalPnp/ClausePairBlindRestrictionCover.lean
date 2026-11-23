import PhysicalPnp.ClausePairBlindRestriction
import PhysicalPnp.ClausePairBlindCover

/-! Restrict the actual padded formula. False restores the original literal
and clause sequence, including the binary serialization of every variable
name. True keeps a fixed binary subsystem which forces both polarities at
one site by two length-three implication paths. -/
namespace PhysicalPnp.ClausePairBlindRestriction

open Std.Sat (CNF Literal)
open LocalReferenceSpin (Formula)
open ClausePairBlindCover (cover grow data gadget flag separated)
open ClausePairBlindPin (pin)

theorem append [DecidableEq α] (F G : CNF α) (u : α) (b : Bool) :
    restrict (F++G) u b=restrict F u b++restrict G u b := List.filterMap_append ..

private theorem old_prefix (c : CNF.Clause (Fin n)) (b : Bool) (tail : CNF.Clause (Fin (n+6))) :
    row (flag n) b (c.relabel data++tail)=(row (flag n) b tail).map (c.relabel data++·) := by
  induction c with
  | nil => simp [CNF.Clause.relabel]
  | cons l c ih =>
    obtain ⟨i,a⟩ := l
    change row (flag n) b ((data i,a)::(CNF.Clause.relabel data c++tail))=_
    rw [row_cons,if_neg (show data i≠flag n from separated i 0),ih]
    cases row (flag n) b tail <;> rfl

private theorem old_row (c : CNF.Clause (Fin n)) (b : Bool) :
    row (flag n) b (c.relabel data)=some (c.relabel data) := by simpa using old_prefix c b []

theorem grow_false (c : CNF.Clause (Fin n)) : row (flag n) false (grow c)=some (c.relabel data) := by
  by_cases binary : c.length=2
  · rw [grow,if_pos binary,old_prefix]
    simp [row]
  · rw [grow,if_neg binary,old_row]

theorem grow_true (c : CNF.Clause (Fin n)) : row (flag n) true (grow c)=
    if c.length=2 then none else some (c.relabel data) := by
  by_cases binary : c.length=2
  · rw [grow,if_pos binary,if_pos binary,old_prefix]
    simp [row]
  · rw [grow,if_neg binary,if_neg binary,old_row]

private theorem body_false (F : Formula n) : restrict (F.map grow) (flag n) false=F.relabel data := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [restrict,CNF.relabel,grow_false] at ih ⊢; exact ih

private theorem body_true (F : Formula n) : restrict (F.map grow) (flag n) true=
    CNF.relabel data (F.filter (fun c=>decide (c.length≠2))) := by
  induction F with
  | nil => rfl
  | cons c F ih => by_cases binary : c.length=2 <;> simp [restrict,CNF.relabel,grow_true,binary] at ih ⊢ <;> exact ih

def left : Formula 6 := [[(1,false),(2,true)],[(2,false),(3,true)],[(3,false),(1,false)]]
def right : Formula 6 := [[(1,true),(4,true)],[(4,false),(5,true)],[(5,false),(1,true)]]
def active : Formula 6 := left++right

theorem pin_off : restrict pin 0 false=[] := by decide +kernel
theorem pin_on : restrict pin 0 true=active := by decide +kernel

theorem cover_false (F : Formula n) : restrict (cover F) (flag n) false=F.relabel data := by
  rw [cover,append,body_false]
  change _++restrict (pin.relabel (gadget n)) (gadget n 0) false=_
  rw [relabel,pin_off]
  simp [CNF.relabel]

theorem cover_true (F : Formula n) : restrict (cover F) (flag n) true=
    CNF.relabel data (F.filter (fun c=>decide (c.length≠2)))++active.relabel (gadget n) := by
  rw [cover,append,body_true]
  change _++restrict (pin.relabel (gadget n)) (gadget n 0) true=_
  rw [relabel,pin_on]

/-- The embedded data addresses retain their original natural numbers. -/
theorem serialize_false (F : Formula n) :
    HistoryCNF.serialize (restrict (cover F) (flag n) false)=HistoryCNF.serialize F := by
  rw [cover_false]
  unfold HistoryCNF.serialize
  apply congrArg
  rw [CNF.relabel_relabel]
  rfl

/-- Each of the actual pin clauses retains exactly two literals, also after
an injective renaming and an arbitrary permutation of its three records. -/
theorem pin_row [DecidableEq α] (f : Fin 6 ↪ α) (c : CNF.Clause (Fin 6)) (member : c∈pin)
    (d : CNF.Clause α) (perm : (c.relabel f).Perm d) :
    ∃r,row (f 0) true d=some r ∧ r.length=2 ∧ ∃e∈active,r.Perm (e.relabel f) := by
  have existsRow : ∀c∈pin,∃e∈active,row 0 true c=some e ∧ e.length=2 := by decide +kernel
  obtain ⟨e,present,he,size⟩ := existsRow c member
  have kept : row (f 0) true (c.relabel f)=some (e.relabel f) := by simp [row_relabel,he]
  obtain ⟨r,hr,shape⟩ := row_perm _ _ _ perm _ _ kept
  exact ⟨r,hr,shape.length_eq.symm.trans ((List.length_map ..).trans size),e,present,shape.symm⟩

def step (F : CNF α) (a b : Literal α) : Prop :=
  [(a.1,!a.2),b]∈F ∨ [b,(a.1,!a.2)]∈F

def path (F : CNF α) (a b : Literal α) : Prop :=
  ∃p q,step F a p ∧ step F p q ∧ step F q b

private theorem step_sound (F : CNF α) (x : α→Bool) (ok : F.eval x=true)
    (a b : Literal α) (edge : step F a b) (start : x a.1=a.2) : x b.1=b.2 := by
  rcases edge with h|h <;> have c := List.all_eq_true.mp ok _ h <;>
    simpa [CNF.Clause.eval,start] using c

theorem path_sound (F : CNF α) (x : α→Bool) (ok : F.eval x=true)
    (a b : Literal α) (edges : path F a b) (start : x a.1=a.2) : x b.1=b.2 := by
  obtain ⟨p,q,h₁,h₂,h₃⟩ := edges
  exact step_sound F x ok q b h₃ (step_sound F x ok p q h₂ (step_sound F x ok a p h₁ start))

private theorem pin_paths : path active (1,true) (1,false) ∧ path active (1,false) (1,true) := by
  constructor
  · exact ⟨(2,true),(3,true),by unfold step; decide +kernel,by unfold step; decide +kernel,by unfold step; decide +kernel⟩
  · exact ⟨(4,true),(5,true),by unfold step; decide +kernel,by unfold step; decide +kernel,by unfold step; decide +kernel⟩

private def move (f : α→β) (a : Literal α) : Literal β := (f a.1,a.2)

private theorem embed_step (f : α→β) (F : CNF α) (outside : CNF β) (a b : Literal α)
    (edge : step F a b) : step (outside++F.relabel f) (move f a) (move f b) := by
  have push (c : CNF.Clause α) (mem : c∈F) : c.relabel f∈outside++F.relabel f :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c,mem,rfl⟩)
  rcases edge with h|h
  · exact Or.inl (push _ h)
  · exact Or.inr (push _ h)

private theorem embed_path (f : α→β) (F : CNF α) (outside : CNF β) (a b : Literal α)
    (way : path F a b) : path (outside++F.relabel f) (move f a) (move f b) := by
  obtain ⟨p,q,e,g,h⟩ := way
  exact ⟨_,_,embed_step f F outside _ _ e,embed_step f F outside _ _ g,embed_step f F outside _ _ h⟩

/-- The two incompatible paths are present in the actual restricted file
even when all of its source clauses disappear. -/
theorem conflicting_paths (F : Formula n) :
    let G := restrict (cover F) (flag n) true
    let pivot := gadget n 1
    path G (pivot,true) (pivot,false) ∧ path G (pivot,false) (pivot,true) := by
  simp only [cover_true]
  exact ⟨embed_path (gadget n) active _ _ _ pin_paths.1,embed_path (gadget n) active _ _ _ pin_paths.2⟩

theorem unsat_true (F : Formula n) (x : Fin (n+6)→Bool) : (restrict (cover F) (flag n) true).eval x=false := by
  apply Bool.eq_false_iff.mpr
  intro sat
  obtain ⟨on,off⟩ := conflicting_paths F
  cases bit : x (gadget n 1) with
  | false => exact Bool.noConfusion (bit.symm.trans (path_sound _ x sat _ _ off bit))
  | true => exact Bool.noConfusion (bit.symm.trans (path_sound _ x sat _ _ on bit))

end PhysicalPnp.ClausePairBlindRestriction
