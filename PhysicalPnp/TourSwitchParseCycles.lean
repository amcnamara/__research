import PhysicalPnp.TourSwitchParse
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! Enumerate source orbits with bounded successor walks. Their least labels
are cached once. A factor subsequently uses one class lookup to decide whether
to rotate the addressed source. -/
namespace PhysicalPnp.TourSwitchParse

def Board.walk (B : Board n) (i : Fin n) : List (Fin n) := List.iterate B.switch i n

theorem Board.mem_walk (B : Board n) (i j : Fin n) :
    j∈B.walk i ↔ B.switch.SameCycle i j := by
  simp only [Board.walk,List.mem_iterate,Equiv.Perm.iterate_eq_pow]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  · intro same
    obtain ⟨k,hk,eq⟩ := same.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr (B.moves i))
    have bound := (B.switch.cycleOf i).support.card_le_univ
    exact ⟨k,hk.trans_le (by simpa using bound),eq.symm⟩

def Board.least (B : Board n) (i : Fin n) := (B.walk i).min?.getD i

theorem Board.least_spec (B : Board n) (i : Fin n) :
    B.switch.SameCycle i (B.least i) ∧ ∀j,B.switch.SameCycle i j → B.least i≤j := by
  have self := (B.mem_walk i i).mpr Equiv.Perm.SameCycle.rfl
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem self)
  have info := (List.min?_eq_some_iff (fun i : Fin n=>le_refl i) min_choice
    (fun _ _ _=>le_min_iff) (fun _ _ _ _=>le_antisymm)).mp hr
  simp only [Board.least,hr,Option.getD_some]
  exact ⟨(B.mem_walk ..).mp info.1,fun j hj=>info.2 j ((B.mem_walk ..).mpr hj)⟩

theorem Board.same_iff (B : Board n) (i j : Fin n) :
    B.switch.SameCycle i j ↔ B.least i=B.least j := by
  have hi := B.least_spec i
  have hj := B.least_spec j
  constructor
  · intro h
    exact le_antisymm (hi.2 _ (h.trans hj.1)) (hj.2 _ (h.symm.trans hi.1))
  · intro eq
    exact hi.1.trans (eq ▸ hj.1.symm)

structure Directory (B : Board n) where
  data : Vector (Fin n) n
  correct : ∀i,data[i.val]=B.least i

def Board.directory (B : Board n) : Directory B :=
  ⟨Vector.ofFn B.least,fun _=>by simp⟩

variable {n : ℕ} {B : Board n}

def Directory.root (D : Directory B) (i : Fin n) := D.data[i.val]

theorem Directory.same (D : Directory B) (i j : Fin n) :
    B.switch.SameCycle i j ↔ D.root i=D.root j := by
  simp only [Directory.root,D.correct,B.same_iff]

@[simp] theorem Directory.root_next (D : Directory B) (i : Fin n) : D.root (B.switch i)=D.root i :=
  (D.same ..).mp (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)

@[simp] theorem Directory.root_prev (D : Directory B) (i : Fin n) : D.root (B.switch.symm i)=D.root i := by
  simpa only [Equiv.apply_symm_apply] using (D.root_next (B.switch.symm i)).symm

@[simp] theorem Directory.root_root (D : Directory B) (i : Fin n) : D.root (D.root i)=D.root i := by
  apply (D.same ..).mp
  simpa only [Directory.root,D.correct] using (B.least_spec i).1.symm

def Directory.roots (D : Directory B) := (List.finRange n).filter fun i=>D.root i==i

@[simp] theorem Directory.mem_roots (D : Directory B) (i : Fin n) : i∈D.roots ↔ D.root i=i := by
  simp [Directory.roots]

theorem Directory.roots_nodup (D : Directory B) : D.roots.Nodup := (List.nodup_finRange n).filter _

def Directory.factor (D : Directory B) (r : Fin n) : Perm n where
  toFun i := if D.root i=r then B.switch i else i
  invFun i := if D.root i=r then B.switch.symm i else i
  left_inv i := by by_cases h : D.root i=r <;> simp [h]
  right_inv i := by by_cases h : D.root i=r <;> simp [h]

theorem Directory.factor_eq (D : Directory B) {r : Fin n} (hr : r∈D.roots) :
    D.factor r=B.switch.cycleOf r := by
  have root := (D.mem_roots _).mp hr
  ext i
  by_cases h : B.switch.SameCycle r i
  · have eq : D.root i=r := ((D.same ..).mp h).symm.trans root
    simp [Directory.factor,eq,h.cycleOf_apply]
  · have ne : D.root i≠r := fun eq=>h ((D.same ..).mpr (root.trans eq.symm))
    simp [Directory.factor,ne,Equiv.Perm.cycleOf_apply_of_not_sameCycle h]

theorem Directory.factor_cycle (D : Directory B) {r : Fin n} (hr : r∈D.roots) : (D.factor r).IsCycle := by
  rw [D.factor_eq hr]
  exact B.switch.isCycle_cycleOf (B.moves r)

/-- The ordered sites of an orbit. Its successor at each member is the switch. -/
def Board.ordered (B : Board n) (r : Fin n) := B.switch.toList r

theorem Board.ordered_spec (B : Board n) (r : Fin n) :
    (B.ordered r).Nodup ∧ 2≤(B.ordered r).length ∧ (B.ordered r).length≤n ∧
    ∀i,i∈B.ordered r ↔ B.switch.SameCycle r i := by
  exact ⟨Equiv.Perm.nodup_toList ..,Equiv.Perm.two_le_length_toList_iff_mem_support.mpr
    (Equiv.Perm.mem_support.mpr (B.moves r)),
    by simpa [Board.ordered] using (B.switch.cycleOf r).support.card_le_univ,
    fun i=>by simp [Board.ordered,Equiv.Perm.mem_toList_iff,Equiv.Perm.mem_support.mpr (B.moves r)]⟩

theorem Board.ordered_next (B : Board n) (r i : Fin n) (mem : i∈B.ordered r) :
    (B.ordered r).next i mem=B.switch i := Equiv.Perm.next_toList_eq_apply B.switch r i mem

theorem Directory.orbits_disjoint (D : Directory B) {r s : Fin n} (hr : r∈D.roots) (hs : s∈D.roots)
    (ne : r≠s) : List.Disjoint (B.ordered r) (B.ordered s) := by
  intro i hi hj
  have same := ((B.ordered_spec r).2.2.2 i).mp hi
  have other := ((B.ordered_spec s).2.2.2 i).mp hj
  exact ne (((D.mem_roots _).mp hr).symm.trans (((D.same ..).mp (same.trans other.symm)).trans
    ((D.mem_roots _).mp hs)))

def short (B : Board n) (i : Fin n) := decide (B.switch (B.switch i)=i)

def Directory.shortSites (D : Directory B) := D.roots.filter (short B)
def Directory.longSites (D : Directory B) := D.roots.filter (fun i=> !short B i)

def pair (B : Board n) (r : Fin n) := (r,B.switch r)
def swapPair (p : Fin n×Fin n) := Equiv.swap p.1 p.2

def Directory.small (D : Directory B) := D.shortSites.map (pair B)
def Directory.large (D : Directory B) := D.longSites.map D.factor

def Board.small (B : Board n) := B.directory.small
def Board.large (B : Board n) := B.directory.large

theorem Directory.short_factor (D : Directory B) {r : Fin n} (hr : r∈D.shortSites) :
    D.factor r=swapPair (pair B r) := by
  obtain ⟨inroots,small⟩ := List.mem_filter.mp hr
  have root := (D.mem_roots _).mp inroots
  have step : B.switch (B.switch r)=r := of_decide_eq_true small
  have cycle := D.factor_cycle inroots
  have first : D.factor r r = B.switch r := by simp [Directory.factor,root]
  have second : D.factor r (B.switch r)=r := by simp [Directory.factor,root,step]
  simpa [first,swapPair,pair] using
    cycle.eq_swap_of_apply_apply_eq_self (x:=r) (by simpa [first] using B.moves r)
      (by simpa [first] using second)

end PhysicalPnp.TourSwitchParse
