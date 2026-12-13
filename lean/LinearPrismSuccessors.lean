import Std

/-! A linear arrangement of nine exact-one clauses and its unique global tag completion. -/
namespace LinearPrismSuccessors

abbrev Triple := Bool × Bool × Bool

def E (a b c : Bool) := a.toNat + b.toNat + c.toNat == 1
def one (x : Triple) := E x.1 x.2.1 x.2.2
def cycle (x : Triple) : Triple := (x.2.2,x.1,x.2.1)
def cross (x u v : Triple) :=
  E x.1 u.1 v.1 && E x.2.1 u.2.1 v.2.1 && E x.2.2 u.2.2 v.2.2

def block (x u v y : Triple) :=
  one x && one u && one v && cross x u v && cross y (cycle (cycle v)) (cycle u)

theorem forces (a b c z : Bool) (h : E a b c = true) (g : E z b c = true) :
    z = a := by
  revert h g
  cases a <;> cases b <;> cases c <;> cases z <;> decide

theorem disjoint (a b c : Bool) (h : E a b c = true) : (b && c) = false := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

def t0 : Triple := (true,false,false)
def t1 : Triple := (false,true,false)
def t2 : Triple := (false,false,true)

theorem trit (x : Triple) (h : one x = true) : x = t0 ∨ x = t1 ∨ x = t2 := by
  obtain ⟨a,b,c⟩ := x
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem orient (x u v : Triple) (hx : one x = true) (hu : one u = true)
    (hv : one v = true) (h : cross x u v = true)
    (p : (v.2.1 && u.2.2) = false)
    (q : (v.2.2 && u.1) = false)
    (r : (v.1 && u.2.1) = false) :
    u = cycle x ∧ v = cycle (cycle x) := by
  have a := trit x hx
  have b := trit u hu
  have c := trit v hv
  revert h p q r
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    rcases c with rfl|rfl|rfl <;> decide

theorem canonical (x : Triple) (hx : one x = true) :
    block x (cycle x) (cycle (cycle x)) x = true := by
  rcases trit x hx with rfl|rfl|rfl <;> decide

theorem relation (x u v y : Triple) :
    block x u v y = true ↔
      one x = true ∧ y = x ∧ u = cycle x ∧ v = cycle (cycle x) := by
  constructor
  · intro h
    simp only [block, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hx,hu⟩,hv⟩,base⟩,output⟩ := h
    simp only [cross, Bool.and_eq_true] at output
    obtain ⟨⟨p,q⟩,r⟩ := output
    obtain ⟨rfl,rfl⟩ := orient x u v hx hu hv base (disjoint _ _ _ p)
      (disjoint _ _ _ q) (disjoint _ _ _ r)
    have h := canonical x hx
    simp only [block, cross, Bool.and_eq_true] at h
    obtain ⟨_,⟨⟨p',q'⟩,r'⟩⟩ := h
    exact ⟨hx,Prod.ext (forces _ _ _ _ p' p)
      (Prod.ext (forces _ _ _ _ q' q) (forces _ _ _ _ r' r)),rfl,rfl⟩
  · rintro ⟨hx,rfl,rfl,rfl⟩
    exact canonical _ hx

theorem global_lift {ι : Type} (next : (ι → Triple) → (ι → Triple))
    (x u v : ι → Triple) :
    (∀ i, block (x i) (u i) (v i) (next x i) = true) ↔
    (∀ i, one (x i) = true) ∧ next x = x ∧ u = cycle ∘ x ∧ v = cycle ∘ cycle ∘ x := by
  constructor
  · intro h
    have k (i : ι) := (relation ..).mp (h i)
    exact ⟨fun i => (k i).1, funext (fun i => (k i).2.1),
      funext (fun i => (k i).2.2.1),funext (fun i => (k i).2.2.2)⟩
  · rintro ⟨hx,hy,rfl,rfl⟩ i
    rw [hy]
    exact canonical (x i) (hx i)

#print axioms orient
#print axioms canonical
#print axioms relation
#print axioms global_lift

end LinearPrismSuccessors
