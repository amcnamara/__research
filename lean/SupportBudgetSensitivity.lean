import SupportBudgetShallow

/-!
Two elementary lower bounds used on the same fixed-table extraction.
The first counts inputs on any one output. For the second, a positive
sensitivity at an input and a second true input differing on the measured
coordinates together cost a full extra level.
-/

namespace CompactFusion.Budget.Net

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Only this input bit may differ. -/
def Along (j : Fin n) (x y : Word n) := ∀ k, k ≠ j → x k = y k

variable (C : Net n)

def inputs (i : C.I) :=
  univ.filter fun j => ∃ x y, Along j x y ∧ C.G.val i x ∧ ¬C.G.val i y

theorem touches {i j x y} (change : Along j x y) (one : C.G.val i x)
    (zero : ¬C.G.val i y) : j ∈ C.inputs i :=
  mem_filter.mpr ⟨mem_univ _,x,y,change,one,zero⟩

theorem changed {i j} (h : j ∈ C.inputs i) :
    ∃ x y, Along j x y ∧ C.G.val i x ∧ ¬C.G.val i y := (mem_filter.mp h).2

theorem at_input {i} (op : C.G.node i = .source) : (C.inputs i).card ≤ 1 := by
  obtain ⟨_,⟨_|l,b⟩,v⟩ := C.signed i op
  · have h : C.inputs i = ∅ := by
      ext j
      simp [inputs,v,test]
    simp [h]
  have h : C.inputs i ⊆ {l} := by
    intro j t
    obtain ⟨x,y,d,a,c⟩ := C.changed t
    simp only [v,test] at a c
    by_contra m
    exact c ((d l (Ne.symm (mt mem_singleton.mpr m))).symm.trans a)
  exact (card_le_card h).trans (by simp)

theorem inputs_meet {i a b} (op : C.G.node i = .meet a b) :
    C.inputs i ⊆ C.inputs a ∪ C.inputs b := by
  intro j t
  obtain ⟨x,y,d,v,w⟩ := C.changed t
  have m := (C.G.andGate op).2.2
  obtain ⟨l,r⟩ := (m x).mp v
  by_cases e : C.G.val a y
  · exact mem_union_right _ (C.touches d r (fun hb => w ((m y).mpr ⟨e,hb⟩)))
  · exact mem_union_left _ (C.touches d l e)

theorem inputs_join {i a b} (op : C.G.node i = .join a b) :
    C.inputs i ⊆ C.inputs a ∪ C.inputs b := by
  intro j t
  obtain ⟨x,y,d,v,w⟩ := C.changed t
  have m := (C.G.orGate op).2.2
  rcases (m x).mp v with l|r
  · exact mem_union_left _ (C.touches d l (fun ha => w ((m y).mpr (.inl ha))))
  · exact mem_union_right _ (C.touches d r (fun hb => w ((m y).mpr (.inr hb))))

theorem inputs_depth : ∀ i, (C.inputs i).card ≤ 2 ^ C.G.depth i := by
  refine C.descend ?_
  intro i ih
  have add {a b} (da : C.G.depth a < C.G.depth i) (db : C.G.depth b < C.G.depth i)
      (s : C.inputs i ⊆ C.inputs a ∪ C.inputs b) :
      (C.inputs i).card ≤ 2 ^ C.G.depth i :=
    (card_le_card s).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (ih _ da) (ih _ db)).trans (power_room da db)))
  cases op : C.G.node i with
  | source => exact (C.at_input op).trans (Nat.pow_pos (by decide))
  | meet a b =>
    obtain ⟨da,db,_⟩ := C.G.andGate op
    exact add da db (C.inputs_meet op)
  | join a b =>
    obtain ⟨da,db,_⟩ := C.G.orGate op
    exact add da db (C.inputs_join op)

def losses (x z : Word n) (i : C.I) :=
  univ.filter fun j => x j ≠ z j ∧ ∃ y, Along j x y ∧ ¬ C.G.val i y

theorem pin_losses {i x z} (op : C.G.node i = .source)
    (p : C.G.val i x) (q : C.G.val i z) : C.losses x z i = ∅ := by
  refine subset_empty.mp ?_
  intro j hj
  obtain ⟨_,d,y,dy,w⟩ := mem_filter.mp hj
  obtain ⟨_,⟨_|k,b⟩,v⟩ := C.signed i op
  · exact False.elim (w ((v y).mpr ((v x).mp p)))
  · simp only [v,test] at p q w
    have ne : k ≠ j := by
      rintro rfl
      exact d (p.trans q.symm)
    exact False.elim (w ((dy k ne).symm.trans p))

/-- At AND both children accept both controls. At OR it suffices to follow
one child accepting x. No assumption on the signs of the literals. -/
theorem two_true (x z : Word n) :
    ∀ i, C.G.val i x → C.G.val i z → 2 * (C.losses x z i).card ≤ 2 ^ C.G.depth i := by
  refine C.descend ?_
  intro i ih p q
  cases op : C.G.node i with
  | source => simp [C.pin_losses op p q]
  | meet a b =>
    obtain ⟨da,db,e⟩ := C.G.andGate op
    obtain ⟨pa,pb⟩ := (e x).mp p
    obtain ⟨qa,qb⟩ := (e z).mp q
    have sub : C.losses x z i ⊆ C.losses x z a ∪ C.losses x z b := by
      intro j hj
      obtain ⟨h,d,y,dy,w⟩ := mem_filter.mp hj
      by_cases t : C.G.val a y
      · exact mem_union_right _ (mem_filter.mpr ⟨h,d,y,dy,fun u => w ((e y).mpr ⟨t,u⟩)⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h,d,y,dy,t⟩)
    have c := (card_le_card sub).trans (card_union_le _ _)
    have u := ih _ da pa qa
    have v := ih _ db pb qb
    have s := power_room da db
    omega
  | join a b =>
    obtain ⟨da,db,e⟩ := C.G.orGate op
    have step {k} (dk : C.G.depth k < C.G.depth i) (tk : C.G.val k x)
        (part : ∀ y, C.G.val k y → C.G.val i y) :
        2 * (C.losses x z i).card ≤ 2 ^ C.G.depth i := by
      have sub : C.losses x z i ⊆ C.inputs k := by
        intro j hj
        obtain ⟨_,_,y,dy,w⟩ := mem_filter.mp hj
        exact C.touches dy tk (fun h => w (part y h))
      have d := (card_le_card sub).trans (C.inputs_depth _)
      have t := power_room dk dk
      omega
    rcases (e x).mp p with l|r
    · exact step da l fun y t => (e y).mpr (.inl t)
    · exact step db r fun y t => (e y).mpr (.inr t)

#print axioms inputs_depth
#print axioms two_true

end
end CompactFusion.Budget.Net
