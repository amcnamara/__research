import Std

namespace ALowParityTriggerAcrossTwoComponents

structure Gate (I : Type) where
  i : I
  u : I
  v : I
  b : Bool
  e : Bool

def Gate.eval {I : Type} (g : Gate I) (x : I → Bool) : Bool :=
  if x g.i = g.b then (x g.u ^^ x g.v) ^^ g.e else false

def total {I : Type} (H : List (Gate I)) (x : I → Bool) : Bool :=
  H.foldr (fun g y => g.eval x ^^ y) false

-- The cross terms need not vanish at low. They are constant on the
-- slice fixing all entries of the origin component and all deletions.
theorem sameSlice {I : Type} (z x : I → Bool)
    (inC deleted : I → Prop) (H : List (Gate I))
    (covered : ∀ g ∈ H, (inC g.i ∧ (z g.i = g.b → deleted g.u ∧ deleted g.v)) ∨
        (inC g.u ∧ inC g.v ∧ (z g.u ^^ z g.v) = g.e))
    (fixC : ∀ i, inC i → x i = z i) (fixB : ∀ i, deleted i → x i = z i) :
    total H x = total H z := by
  induction H with
  | nil => rfl
  | cons g gs ih =>
    have tail := ih (fun h hmem => covered h (List.mem_cons_of_mem g hmem))
    have head : g.eval x = g.eval z := by
      rcases covered g (List.mem_cons_self) with ⟨hi,ends⟩ | ⟨hu,hv,eq⟩
      · unfold Gate.eval
        rw [fixC _ hi]
        by_cases h : z g.i = g.b
        · rw [fixB _ (ends h).1, fixB _ (ends h).2]
        · rw [if_neg h, if_neg h]
      · have off : ∀ b : Bool, (b ^^ b) = false := by decide
        unfold Gate.eval
        rw [fixC _ hu, fixC _ hv, eq, off, ite_self, ite_self]
    change (g.eval x ^^ total gs x) = (g.eval z ^^ total gs z)
    rw [head,tail]

theorem lowPair {I : Type} [DecidableEq I] (z : I → Bool)
    (inC deleted : I → Prop) [DecidablePred deleted] (H : List (Gate I)) (f : Gate I)
    (covered : ∀ g ∈ H, (inC g.i ∧ (z g.i = g.b → deleted g.u ∧ deleted g.v)) ∨
        (inC g.u ∧ inC g.v ∧ (z g.u ^^ z g.v) = g.e))
    (link : ∀ x, f.eval x = total H x)
    (here : inC f.i) (hu : ¬ inC f.u) (hv : ¬ inC f.v)
    (ne : f.u ≠ f.v) (low : z f.i = f.b) : deleted f.u ∧ deleted f.v := by
  have changeOne (j : I) (out : ¬ inC j) (live : ¬ deleted j) :
      f.eval (fun i => if i = j then !(z i) else z i) = f.eval z := by
    rw [link,link]
    apply sameSlice z _ inC deleted H covered
    · exact fun i hi => if_neg (fun (h : i = j) => out (h ▸ hi))
    · exact fun i hi => if_neg (fun (h : i = j) => live (h ▸ hi))
  have iu : f.i ≠ f.u := fun h => hu (h ▸ here)
  have iv : f.i ≠ f.v := fun h => hv (h ▸ here)
  constructor
  · by_cases b : deleted f.u
    · exact b
    have bad : ∀ x y e : Bool, (((!x) ^^ y) ^^ e) ≠ ((x ^^ y) ^^ e) := by decide
    have eq := changeOne _ hu b
    unfold Gate.eval at eq
    dsimp only at eq
    rw [if_neg iu, if_pos rfl, if_neg (Ne.symm ne), if_pos low, if_pos low] at eq
    exact False.elim (bad _ _ _ eq)
  · by_cases b : deleted f.v
    · exact b
    have bad : ∀ x y e : Bool, ((x ^^ (!y)) ^^ e) ≠ ((x ^^ y) ^^ e) := by decide
    have eq := changeOne _ hv b
    unfold Gate.eval at eq
    dsimp only at eq
    rw [if_neg iv, if_pos rfl, if_neg ne, if_pos low, if_pos low] at eq
    exact False.elim (bad _ _ _ eq)

#print axioms sameSlice
#print axioms lowPair

end ALowParityTriggerAcrossTwoComponents
