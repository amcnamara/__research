import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Partial words over a three-symbol alphabet. A cube fixes all coordinates
outside its free set. Revealing any subset of free coordinates partitions the
cube into equally sized children indexed by the revealed values. -/
namespace PhysicalPnp.GroundReadoutTernaryCube

abbrev TernaryWord (b : ℕ) := Fin b→Fin 3

structure Cube (b : ℕ) where
  base : TernaryWord b
  free : Finset (Fin b)
  deriving DecidableEq

def Contains (c : Cube b) (w : TernaryWord b) := ∀i,i∉c.free → w i=c.base i

instance (c : Cube b) (w : TernaryWord b) : Decidable (Contains c w) := by
  unfold Contains
  infer_instance

def members (c : Cube b) := Finset.univ.filter (Contains c)

@[simp] theorem mem_members (c : Cube b) (w : TernaryWord b) : w∈members c ↔ Contains c w := by simp [members]

def full (b : ℕ) : Cube b := ⟨fun _=>0,Finset.univ⟩

@[simp] theorem contains_full (w : TernaryWord b) : Contains (full b) w := by simp [Contains,full]
theorem contains_base (c : Cube b) : Contains c c.base := fun _ _=>rfl

def digits (A : Finset (Fin b)) (w : TernaryWord b) (j : ↥A) := w j.val

def fix (c : Cube b) (A : Finset (Fin b)) (q : ↥A→Fin 3) : Cube b :=
  ⟨fun i=>if h : i∈A then q ⟨i,h⟩ else c.base i,c.free \ A⟩

def split (c : Cube b) (i : Fin b) (a : Fin 3) : Cube b :=
  ⟨Function.update c.base i a,c.free.erase i⟩

def fill (c : Cube b) (q : ↥c.free→Fin 3) (i : Fin b) :=
  if h : i∈c.free then q ⟨i,h⟩ else c.base i

theorem fill_contains (c : Cube b) (q : ↥c.free→Fin 3) : Contains c (fill c q) :=
  fun _ h=>dif_neg h

theorem fill_digits (c : Cube b) (w : TernaryWord b) (h : Contains c w) : fill c (digits c.free w)=w := by
  funext i
  by_cases free : i∈c.free
  · simp [fill,digits,free]
  · simpa only [fill,dif_neg free] using (h i free).symm

def coordinates (c : Cube b) : ↥(members c) ≃ (↥c.free→Fin 3) where
  toFun w := digits c.free w.val
  invFun q := ⟨fill c q,(mem_members ..).mpr (fill_contains c q)⟩
  left_inv w := Subtype.ext (fill_digits c w.val ((mem_members ..).mp w.property))
  right_inv _ := funext (fun j=>dif_pos j.property)

theorem size (c : Cube b) : (members c).card=3^c.free.card := by
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr (coordinates c)

theorem mem_fix (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (q : ↥A→Fin 3) (w : TernaryWord b) :
    Contains (fix c A q) w ↔ Contains c w ∧ ∀j : ↥A,w j.val=q j := by
  constructor
  · intro h
    constructor
    · intro i old
      have outside : i∉A := fun mem=>old (sub mem)
      have at_i := h i (by simp [fix,old])
      simpa only [fix,dif_neg outside] using at_i
    · intro j
      have at_j := h j.val (by simp [fix,j.property])
      simpa only [fix,dif_pos j.property] using at_j
  · rintro ⟨hp,hq⟩ i hf
    by_cases a : i∈A
    · simpa only [fix,dif_pos a] using hq ⟨i,a⟩
    · have old : i∉c.free := fun f=>hf (Finset.mem_sdiff.mpr ⟨f,a⟩)
      simpa only [fix,dif_neg a] using hp i old

theorem fix_digits (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (w : TernaryWord b) (h : Contains c w) :
    Contains (fix c A (digits A w)) w := (mem_fix c A sub (digits A w) w).mpr ⟨h,fun _=>rfl⟩

theorem fix_size (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (q : ↥A→Fin 3) :
    (members (fix c A q)).card=3^(c.free.card-A.card) := by
  rw [size]
  exact congrArg (3^·) (Finset.card_sdiff sub)

theorem fix_lt (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (nonempty : A.Nonempty)
    (q : ↥A→Fin 3) : (fix c A q).free.card<c.free.card :=
  Finset.card_lt_card (Finset.sdiff_ssubset sub nonempty)

theorem fix_disjoint (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free)
    {p q : ↥A→Fin 3} (ne : p≠q) : Disjoint (members (fix c A p)) (members (fix c A q)) := by
  apply Finset.disjoint_left.mpr
  intro w l r
  have lhs := ((mem_fix c A sub p w).mp ((mem_members ..).mp l)).2
  have rhs := ((mem_fix c A sub q w).mp ((mem_members ..).mp r)).2
  exact ne (funext (fun j=>(lhs j).symm.trans (rhs j)))

theorem fix_partition (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) :
    (Finset.univ.biUnion (fun q : ↥A→Fin 3=>members (fix c A q)))=members c := by
  ext w
  constructor
  · intro hit
    obtain ⟨q,_,mem⟩ := Finset.mem_biUnion.mp hit
    exact (mem_members c w).mpr (((mem_fix c A sub q w).mp ((mem_members ..).mp mem)).1)
  · intro hit
    exact Finset.mem_biUnion.mpr ⟨digits A w,Finset.mem_univ _,
      (mem_members ..).mpr (fix_digits c A sub w ((mem_members ..).mp hit))⟩

theorem sum_fix {M : Type*} [AddCommMonoid M] (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free)
    (f : TernaryWord b→M) :
    (∑q : ↥A→Fin 3,∑w∈members (fix c A q),f w)=∑w∈members c,f w := by
  rw [←fix_partition c A sub]
  exact (Finset.sum_biUnion (fun _ _ _ _ diff=>fix_disjoint c A sub diff)).symm

/-- Number of children times the size of any one child equals its parent size. -/
theorem child_mass (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (q : ↥A→Fin 3) :
    (members (fix c A q)).card*3^A.card=(members c).card := by
  rw [fix_size c A sub,size,Nat.pow_sub_mul_pow 3 (Finset.card_le_card sub)]

theorem size_pos (c : Cube b) : 0<(members c).card := Finset.card_pos.mpr
  ⟨c.base,(mem_members ..).mpr (contains_base c)⟩

/-- With at most two revelations a prescribed child has at least one ninth
of the parent population, including empty and singleton sets of coordinates. -/
theorem one_ninth (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (small : A.card≤2) (q : ↥A→Fin 3) :
    (members c).card≤9*(members (fix c A q)).card := by
  rw [←child_mass c A sub q,Nat.mul_comm 9]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) small)

theorem mem_split (c : Cube b) (i : Fin b) (hi : i∈c.free) (a : Fin 3) (w : TernaryWord b) :
    Contains (split c i a) w ↔ Contains c w ∧ w i=a := by
  constructor
  · intro h
    refine ⟨fun j old=>?_,?_⟩
    · have ne : j≠i := fun eq=>old (eq ▸ hi)
      simpa only [split,Function.update_of_ne ne] using h j (by simp [split,old])
    · simpa only [split,Function.update_self] using h i (by simp [split])
  · rintro ⟨parent,at_i⟩ j missing
    by_cases same : j=i
    · subst j
      simpa only [split,Function.update_self] using at_i
    · have old : j∉c.free := fun f=>missing (Finset.mem_erase.mpr ⟨same,f⟩)
      simpa only [split,Function.update_of_ne same] using parent j old

theorem split_disjoint (c : Cube b) (i : Fin b) (hi : i∈c.free) {a d : Fin 3} (ne : a≠d) :
    Disjoint (members (split c i a)) (members (split c i d)) := by
  apply Finset.disjoint_left.mpr
  intro w x y
  exact ne (((mem_split c i hi a w).mp ((mem_members ..).mp x)).2.symm.trans
    (((mem_split c i hi d w).mp ((mem_members ..).mp y)).2))

theorem split_partition (c : Cube b) (i : Fin b) (hi : i∈c.free) :
    (Finset.univ.biUnion (fun a : Fin 3=>members (split c i a)))=members c := by
  ext w
  constructor
  · intro h
    obtain ⟨a,_,h⟩ := Finset.mem_biUnion.mp h
    exact (mem_members ..).mpr (((mem_split c i hi a w).mp ((mem_members ..).mp h)).1)
  · intro h
    exact Finset.mem_biUnion.mpr ⟨w i,Finset.mem_univ _,
      (mem_members ..).mpr ((mem_split c i hi _ w).mpr ⟨(mem_members ..).mp h,rfl⟩)⟩

theorem sum_split {M : Type*} [AddCommMonoid M] (c : Cube b) (i : Fin b) (hi : i∈c.free) (f : TernaryWord b→M) :
    (∑a : Fin 3,∑w∈members (split c i a),f w)=∑w∈members c,f w := by
  rw [←split_partition c i hi]
  exact (Finset.sum_biUnion (fun _ _ _ _ ne=>split_disjoint c i hi ne)).symm

theorem split_size (c : Cube b) (i : Fin b) (hi : i∈c.free) (a : Fin 3) :
    (members (split c i a)).card=3^(c.free.card-1) := by
  rw [size]
  exact congrArg (3^·) (Finset.card_erase_of_mem hi)

end PhysicalPnp.GroundReadoutTernaryCube
