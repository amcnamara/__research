import PhysicalPnp.TourSwitchTargetTest
import PhysicalPnp.TourSwitchFlagClock

/-! Reduce exact target membership for ordered optional permutations to a
single cycle of a fixed permutation times a product of optional permutations.
Each original flag selects exactly one target table. The clock gives it the
same value at both the forward and the inverse instruction.

Lohrey, Rosowski and Zetzsche, *Membership problems in finite groups*,
Theorem 1.6, Journal of Algebra 675 (2025), 23–58,
https://doi.org/10.1016/j.jalgebra.2025.03.011. Their input uses unary
degree and explicit permutations, and their multiplication follows encounter
order. The construction below uses the same encounter order. -/
namespace PhysicalPnp.TourSwitchTarget

open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchFlagClock (Instruction selected)

private theorem run_map {α β : Type*} (hom : Perm α →* Perm β) (xs : List (Perm α)) :
    runList (xs.map hom)=hom (runList xs) := by
  induction xs with
  | nil => simp [runList]
  | cons x xs ih => simp [runList,ih]

private theorem run_inverse {α : Type*} (xs : List (Perm α)) :
    runList (xs.reverse.map (·⁻¹))=(runList xs)⁻¹ := by
  induction xs with
  | nil => simp [runList]
  | cons x xs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,runList_append,runList,
      one_mul,ih,mul_inv_rev]

def inverse {α : Type*} : Instruction k α → Instruction k α
  | .fixed p => .fixed p⁻¹
  | .offer i p => .offer i p⁻¹

private theorem inverse_eval {α : Type*} (f : Fin k → Bool) (st : Instruction k α) :
    (inverse st).eval f=(st.eval f)⁻¹ := by
  cases st with
  | fixed => rfl
  | offer i p => cases h : f i <;> simp [inverse,Instruction.eval,h]

def forward (gs : Fin k → Perm (Fin n)) : List (Instruction k (Site n)) :=
  List.ofFn (fun i => .offer i (carry (gs i)))

theorem forward_run (gs : Fin k → Perm (Fin n)) (f : Fin k → Bool) :
    runList ((forward gs).map (Instruction.eval f))=carry (selected gs f) := by
  change _ = action n (runList (List.ofFn _))
  rw [←run_map]
  apply congrArg runList
  simp only [forward,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have id_ : carry (1 : Perm (Fin n)) = 1 := (action n).map_one
  cases h : f i <;> simp [Instruction.eval,h,action,id_]

def code (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) : List (Instruction k (Site n)) :=
  [.fixed (carry goal)] ++ (forward gs).reverse.map inverse ++ [.fixed (mark n)] ++
    forward gs ++ [.fixed (carry goal⁻¹),.fixed (mark n),.fixed (rotor n)]

theorem code_length (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    (code gs goal).length=2*k+4+1 := by simp [code,forward]; omega

theorem code_run (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) (f : Fin k → Bool) :
    runList ((code gs goal).map (Instruction.eval f))=test (goal⁻¹ * selected gs f) := by
  have backward :
      runList (((forward gs).reverse.map inverse).map (Instruction.eval f)) =
        (carry (selected gs f))⁻¹ := by
    rw [←forward_run gs f,←run_inverse]
    congr 1
    simp only [List.map_reverse,List.map_map,Function.comp_def,inverse_eval]
  simp only [code,List.map_append,runList_append,forward_run,backward,List.map_cons,List.map_nil,
    Instruction.eval,runList,one_mul]
  change _ = rotor n * mark n * action n (goal⁻¹ * selected gs f) * mark n *
    action n ((goal⁻¹ * selected gs f)⁻¹)
  simp only [map_mul,map_inv,mul_inv_rev,inv_inv]
  change _ = rotor n * mark n * ((carry goal)⁻¹ * carry (selected gs f)) * mark n *
    ((carry (selected gs f))⁻¹ * carry goal)
  have invGoal : carry goal⁻¹=(carry goal)⁻¹ := map_inv (action n) goal
  rw [invGoal]
  group

def program (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    Fin (2*k+4+1) → Instruction k (Site n) :=
  let data : Vector _ (2*k+4+1) := ⟨(code gs goal).toArray,by simp [code_length]⟩
  data.get

theorem program_list (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    List.ofFn (program gs goal)=code gs goal := by
  apply List.ext_getElem
  · simp [code_length]
  · intro i h _; rw [List.getElem_ofFn h]; rfl

abbrev ClockSite (n k : ℕ) := Fin (2*k+4+1) × Site n

/-- The output contains k optional commuting tables, followed by a single
fixed clock table. Each table is a permutation of these numbered-size lanes. -/
theorem product_iff (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) (f : Fin k → Bool) :
    (TourSwitchFlagClock.clock (program gs goal) *
      selected (TourSwitchFlagClock.item (program gs goal)) f).IsCycleOn Set.univ ↔ selected gs f=goal := by
  have vals : List.ofFn (fun j => (program gs goal j).eval f) = (code gs goal).map (Instruction.eval f) := by
    rw [← program_list gs goal,List.map_ofFn]; rfl
  rw [TourSwitchFlagClock.tour_iff,vals,code_run,target_iff]

theorem product_exists (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    (∃ f, (TourSwitchFlagClock.clock (program gs goal) *
      selected (TourSwitchFlagClock.item (program gs goal)) f).IsCycleOn Set.univ) ↔
      ∃ f,selected gs f=goal := exists_congr (product_iff gs goal)

theorem clock_size (n k : ℕ) : Fintype.card (ClockSite n k)=(2*k+5)*(2*n^2) := by
  simp [ClockSite,Site,Cell,pow_two]

end PhysicalPnp.TourSwitchTarget
