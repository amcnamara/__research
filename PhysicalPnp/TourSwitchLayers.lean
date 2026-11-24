import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Following a cover of a directed ring of layers for one lap gives a
permutation of its lanes. A Hamiltonian tour is exactly a single cycle of
that return permutation. All local matchings may differ. -/
namespace PhysicalPnp.TourSwitchLayers

open Equiv Equiv.Perm

variable {α : Type*} {m : ℕ}

/-- One step along a ring of `m+1` layers, using the given local bijection. -/
def lift (g : Fin (m+1) → Perm α) : Perm (Fin (m+1) × α) where
  toFun v := (finRotate (m+1) v.1, g v.1 v.2)
  invFun v := let i := (finRotate (m+1)).symm v.1; (i, (g i).symm v.2)
  left_inv := by rintro ⟨i,a⟩; simp
  right_inv := by rintro ⟨i,a⟩; simp

/-- Product in the order the traveler encounters the local matchings. -/
def runList : List (Perm α) → Perm α
  | [] => 1
  | g :: tail => runList tail * g

theorem runList_append (u v : List (Perm α)) : runList (u++v) = runList v * runList u := by
  induction u with
  | nil => simp [runList]
  | cons g u ih => simp [runList, ih, mul_assoc]

def transport (g : Fin (m+1) → Perm α) (t : ℕ) : Perm α :=
  runList ((List.range t).map fun j : ℕ => g (j : Fin (m+1)))

theorem transport_succ (g : Fin (m+1) → Perm α) (t : ℕ) :
    transport g (t+1) = g (t : Fin (m+1)) * transport g t := by
  simp [transport, List.range_succ, runList_append, runList]

def lap (g : Fin (m+1) → Perm α) := transport g (m+1)

theorem lap_list (g : Fin (m+1) → Perm α) : lap g = runList (List.ofFn g) := by
  unfold lap transport
  rw [← List.map_coe_finRange, List.map_map]
  congr 1
  rw [List.ofFn_eq_map]
  simp only [Function.comp_def, Fin.cast_val_eq_self]

theorem from_origin (g : Fin (m+1) → Perm α) (a : α) (t : ℕ) :
    (lift g ^ t) (0,a) = ((t : Fin (m+1)), transport g t a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply, ih, transport_succ]
    change (finRotate (m+1) (t : Fin (m+1)), _) = _
    simp only [finRotate_succ_apply, Nat.cast_succ, mul_apply]

theorem full_lap (g : Fin (m+1) → Perm α) (a : α) :
    (lift g ^ (m+1)) (0,a) = (0,lap g a) := by
  rw [from_origin]
  have h : ((m+1 : ℕ) : Fin (m+1)) = 0 := Fin.ext (by simp)
  rw [h]; rfl

theorem laps (g : Fin (m+1) → Perm α) (a : α) (k : ℕ) :
    (lift g ^ ((m+1)*k)) (0,a) = (0,(lap g ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (m+1)*(k+1) = (m+1)+(m+1)*k by ring, pow_add, mul_apply, ih, full_lap, pow_succ', mul_apply]

private theorem to_site (g : Fin (m+1) → Perm α) (v : Fin (m+1) × α) :
    ∃ a : α, (lift g).SameCycle (0,a) v := by
  rcases v with ⟨i,b⟩
  refine ⟨(transport g i.val).symm b, (i.val:ℤ), ?_⟩
  rw [zpow_natCast, from_origin, Equiv.apply_symm_apply, Fin.cast_val_eq_self]

theorem tour_iff [Fintype α] (g : Fin (m+1) → Perm α) :
    (lift g).IsCycleOn Set.univ ↔ (lap g).IsCycleOn Set.univ := by
  constructor
  · intro tour
    refine ⟨(lap g).bijective.bijOn_univ, fun a _ b _ => ?_⟩
    obtain ⟨t, _, visit⟩ := (tour.2 (Set.mem_univ (0,a)) (Set.mem_univ (0,b))).exists_pow_eq'
    have layer := congrArg Prod.fst ((from_origin g a t).symm.trans visit)
    have zero : t % (m+1) = 0 := congrArg Fin.val layer
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero zero
    exact ⟨(k:ℤ), by rw [zpow_natCast]; exact congrArg Prod.snd ((laps g a k).symm.trans visit)⟩
  · intro connected
    refine ⟨(lift g).bijective.bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨a, hx⟩ := to_site g x
    obtain ⟨b, hy⟩ := to_site g y
    obtain ⟨k, _, reach⟩ := (connected.2 (Set.mem_univ a) (Set.mem_univ b)).exists_pow_eq'
    have home : (lift g).SameCycle (0,a) (0,b) :=
      ⟨(((m+1)*k:ℕ):ℤ), by rw [zpow_natCast, laps, reach]⟩
    exact (hx.symm.trans home).trans hy

end PhysicalPnp.TourSwitchLayers
