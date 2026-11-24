import PhysicalPnp.DetectorPlacementQuenchPairs
import PhysicalPnp.DetectorPlacementVacancies
import PhysicalPnp.DetectorPlacementReversible

/-! The hot gate trades the undesired sign for a vacancy while leaving an
installed desired sign alone. The cold gate samples the desired sign's
occupancy conditional on the other sites. Both act on the original board. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open Std.Sat Cooling Neighborhood
open DetectorPlacementMetropolis (toggle toggle_twice toggle_ne)
open GibbsBarrier (Kernel average)

noncomputable section

def hotMove (i : Fin n) (b : Bool) (S : Pattern n) : Pattern n :=
  if signal (i,b)∈S then S else toggle S (signal (i,!b))

private theorem other_mem (i : Fin n) (b : Bool) (S : Pattern n) :
    signal (i,b)∈toggle S (signal (i,!b)) ↔ signal (i,b)∈S := by
  have ne : signal (i,b)≠signal (i,!b) := by cases b <;> simp [signal]
  by_cases present : signal (i,!b)∈S <;> simp [toggle,present,ne]

theorem hot_twice (i : Fin n) (b : Bool) : Function.Involutive (hotMove i b) := by
  intro S
  by_cases h : signal (i,b)∈S <;> simp [hotMove,h,other_mem]

def hot (F : CNF (Fin n)) (w : Fin n → Bool) (i : Fin n) :=
  metropolis (Locality.weight F 0) (Locality.nonnegative_weight F 0) (hotMove i (w i))

def cold (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (i : Fin n) :=
  bath (Locality.weight F β) (Locality.nonnegative_weight F β) (fun S=>toggle S (signal (i,w i)))

def finish (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) :=
  metropolis (Locality.weight F β) (Locality.nonnegative_weight F β) (Equiv.swap (spare w) (layout w))

theorem hot_stable (F : CNF (Fin n)) (w : Fin n → Bool) (i : Fin n) :
    Locality.stable F 0 (hot F w i) := metropolis_stable _ _ _ (hot_twice i (w i))

theorem cold_stable (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (i : Fin n) :
    Locality.stable F β (cold F β w i) := bath_stable _ _ _ (fun S=>toggle_twice S _)

theorem finish_stable (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) :
    Locality.stable F β (finish F β w) := metropolis_stable _ _ _ (Equiv.swap_apply_self _ _)

theorem hot_bounded (F : CNF (Fin n)) (w : Fin n → Bool) (i : Fin n) :
    Locality.bounded (hot F w i) 1 := by
  intro S T pos
  rcases exchange_support _ _ (fun s=>(acceptance_mem _ (Locality.nonnegative_weight F 0) _ s).1)
    (fun s=>(acceptance_mem _ (Locality.nonnegative_weight F 0) _ s).2) S T pos with rfl|rfl
  · simp
  · unfold hotMove
    split
    · simp
    · rw [distance_comm,toggle_distance]

theorem cold_bounded (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (i : Fin n) :
    Locality.bounded (cold F β w i) 1 := by
  intro S T pos
  rcases exchange_support _ _ (fun s=>(bath_mem _ (Locality.nonnegative_weight F β) _ s).1)
    (fun s=>(bath_mem _ (Locality.nonnegative_weight F β) _ s).2) S T pos with rfl|rfl
  · simp
  · rw [distance_comm,toggle_distance]

theorem finish_bounded (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) :
    Locality.bounded (finish F β w) 2 := by
  intro S T pos
  rcases exchange_support _ _ (fun s=>(acceptance_mem _ (Locality.nonnegative_weight F β) _ s).1)
    (fun s=>(acceptance_mem _ (Locality.nonnegative_weight F β) _ s).2) S T pos with rfl|rfl
  · simp
  · have dist : distance (spare w) (layout w)=2 := Reversible.control_distance false w
    by_cases a : S=spare w
    · subst S; simp [dist]
    by_cases b : S=layout w
    · subst S; simp [distance_comm (layout w),dist]
    · simp [Equiv.swap_apply_of_ne_of_ne a b]

def kept (w x : Fin n → Bool) (i : Fin n) (A : Finset (Fin n)) :=
  if x i=w i then A else A.erase i

theorem hot_on_mount (w x : Fin n → Bool) (i : Fin n) (A : Finset (Fin n)) (present : i∈A) :
    hotMove i (w i) (mount x A)=mount x (kept w x i A) := by
  by_cases eq : x i=w i
  · simp [hotMove,kept,present,eq]
  · have opp : (!(w i))=x i := by cases b : w i <;> cases c : x i <;> simp_all
    simp [hotMove,kept,present,eq,opp,toggle,erase_sign]

theorem hot_draw (F : CNF (Fin n)) (w x : Fin n → Bool) (i : Fin n) (A : Finset (Fin n))
    (present : i∈A) (g : Pattern n → ℝ) :
    average (hot F w i) g (mount x A)=g (mount x (kept w x i A)) := by
  rw [hot,metropolis,exchange_average]
  simp [acceptance,hot_on_mount w x i A present,mount_weight,factor]

def occupancy (F : CNF (Fin n)) (β : ℝ) := 1/(1+factor F β)

private theorem draw_pair {X : Type*} [Fintype X] [DecidableEq X] (v : X → ℝ) (hv : ∀s,0≤v s)
    (f : X → X) (inv : Function.Involutive f) (u d : X) (edge : f u=d)
    (q : ℝ) (hq : 0<q) (ratio : v u=q*v d) (pos : 0<v d) (g : X → ℝ) :
    let p := 1/(1+q)
    average (bath v hv f) g u=p*g d+(1-p)*g u ∧
    average (bath v hv f) g d=p*g d+(1-p)*g u := by
  have back : f d=u := edge ▸ inv u
  have a : bathChance v f u=1/(1+q) := by
    rw [bathChance,edge,ratio,div_eq_div_iff (by positivity) (by positivity)]
    ring
  have b : bathChance v f d=1-1/(1+q) := by
    rw [bathChance,back,ratio]
    field_simp
    ring
  simp only [bath,exchange_average,a,b,edge,back]
  constructor <;> ring

theorem cold_draw (F : CNF (Fin n)) (β : ℝ) (w : Fin n → Bool) (i : Fin n)
    (A : Finset (Fin n)) (g : Pattern n → ℝ) :
    average (cold F β w i) g (mount w A)=
      occupancy F β*g (mount w (insert i A)) + (1-occupancy F β)*g (mount w (A.erase i)) := by
  let B := A.erase i
  have absent : i∉B := Finset.not_mem_erase i A
  have edge : toggle (mount w B) (signal (i,w i))=mount w (insert i B) := by
    rw [toggle_sign]; simp [toggle,absent]
  have pair := draw_pair (Locality.weight F β) (Locality.nonnegative_weight F β)
    (fun S=>toggle S (signal (i,w i))) (fun S=>toggle_twice S _) _ _ edge
    (factor F β) (Real.exp_pos _) (hole_ratio F β w B i absent)
    (by rw [mount_weight]; exact pow_pos (Real.exp_pos _) _) g
  by_cases present : i∈A
  · simpa [cold,occupancy,B,Finset.insert_erase present,present] using pair.2
  · simpa [cold,occupancy,B,Finset.erase_eq_of_not_mem present] using pair.1

end
end PhysicalPnp.DetectorPlacement.Quench
