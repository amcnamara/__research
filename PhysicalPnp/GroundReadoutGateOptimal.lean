import PhysicalPnp.GroundReadoutGateAdaptiveExact
import PhysicalPnp.GroundReadoutGateManyUpper

/-! The explicit bank of free-spin instruments as an optimal adaptive
query tree. Its successful path reads every instrument once. An early
failure returns a rejecting leaf without duplicating the remaining tree. -/

namespace PhysicalPnp.GroundReadoutGateOptimal

open GroundReadoutGateAdaptiveExact (Tree)
open GroundReadoutGateManyUpper (Tests observe bank answers decode anyFlag)
open GroundReadoutGateSoundLower (Row Closed Valid)

def instrument (cs : Tests b) (x : Row b) : Prop := observe cs x=true

theorem instrument_closed (cs : Tests b) : Closed (instrument cs) := by
  intro x y z hx hy hz
  simp only [instrument,observe,List.all_eq_true] at hx hy hz ⊢
  exact fun p hp => p.preserved x y z (hx p hp) (hy p hp) (hz p hp)

theorem instrument_answer (cs : Tests b) (x : Row b) : Tree.answer (instrument cs) x=observe cs x :=
  Bool.eq_iff_iff.mpr (Tree.answer_true _ _)

/-- Queries have the literal free-spin realization proved for each
member of the published bank. The two coordinate probes may overlap. -/
theorem instrument_physical (cs : Tests b) (x : Row b) : instrument cs x ↔
    ∃ s, GroundReadoutMajority.Ground (GroundReadoutGateManyUpper.free b)
        (fun _=>0) (fun _ _=>0) 0 (fun j : Fin cs.length => cs.get j) s ∧
      GroundReadoutMajority.read id (fun _=>false) s=x := GroundReadoutGateManyUpper.physical cs x

def flags : List (Tests b) → Tree b
  | [] => .leaf true
  | cs::tail => .query (instrument cs) (instrument_closed cs) (.leaf false) (flags tail)

def compile : List (Tests b) → Tree b
  | [] => .leaf true
  | cs::tail => .query (instrument cs) (instrument_closed cs) (flags tail) (.leaf false)

theorem flags_run (xs : List (Tests b)) (x : Row b) :
    (flags xs).run x=(!(anyFlag (xs.map (fun cs=>observe cs x))).1) := by
  induction xs with
  | nil => rfl
  | cons cs tail ih =>
    cases h : observe cs x <;> simp [flags,Tree.run,instrument_answer,h,anyFlag,ih]

theorem compile_run (xs : List (Tests b)) (x : Row b) :
    (compile xs).run x=(decode (xs.map (fun cs=>observe cs x))).1 := by
  cases xs with
  | nil => rfl
  | cons cs tail =>
    cases h : observe cs x <;> simp [compile,Tree.run,instrument_answer,h,decode,flags_run]

theorem flags_depth (xs : List (Tests b)) : (flags xs).depth=xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [flags,Tree.depth,ih]

theorem compile_depth (xs : List (Tests b)) : (compile xs).depth=xs.length := by
  cases xs <;> simp [compile,Tree.depth,flags_depth]

/-- Count the actual internal nodes in the materialized tree. -/
def nodes {b : ℕ} : GroundReadoutGateAdaptiveExact.Tree b→ℕ
  | .leaf _ => 0
  | .query _ _ y n => nodes y+nodes n+1

private theorem flags_nodes (xs : List (Tests b)) : nodes (flags xs)=xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [flags,nodes,ih]

theorem compile_nodes (xs : List (Tests b)) : nodes (compile xs)=xs.length := by
  cases xs <;> simp [compile,nodes,flags_nodes]

private theorem flags_full (xs : List (Tests b)) (x : Row b) (yes : (flags xs).run x=true) :
    (flags xs).transcript x=xs.map (fun cs=>observe cs x) := by
  induction xs with
  | nil => rfl
  | cons cs tail ih =>
    cases h : observe cs x
    · simp only [flags,Tree.run,instrument_answer,h,Bool.false_eq_true,ite_false] at yes
      simp [flags,Tree.transcript,instrument_answer,h,ih yes]
    · simp [flags,Tree.run,instrument_answer,h] at yes

theorem compile_full (xs : List (Tests b)) (x : Row b) (yes : (compile xs).run x=true) :
    (compile xs).transcript x=xs.map (fun cs=>observe cs x) := by
  cases xs with
  | nil => rfl
  | cons cs tail =>
    cases h : observe cs x
    · simp [compile,Tree.run,instrument_answer,h] at yes
    · simp [compile,Tree.run,instrument_answer,h] at yes
      simp [compile,Tree.transcript,instrument_answer,h,flags_full tail x yes]

def tree (sign : Fin b→Bool) : Tree b := compile (bank sign)
def budget (b : ℕ) := if b=0 then 0 else 1+(b+1)/2

theorem correct (sign : Fin b→Bool) (x : Row b) : (tree sign).run x=true ↔ Valid sign x := by
  rw [tree,compile_run]
  exact GroundReadoutGateManyUpper.decode_exact sign x

theorem tree_depth (sign : Fin b→Bool) : (tree sign).depth=budget b :=
  (compile_depth _).trans (GroundReadoutGateManyUpper.reading_count sign)

theorem tree_nodes (sign : Fin b→Bool) : nodes (tree sign)=budget b :=
  (compile_nodes _).trans (GroundReadoutGateManyUpper.reading_count sign)

theorem valid_transcript (sign : Fin b→Bool) (x : Row b) (good : Valid sign x) :
    (tree sign).transcript x=answers sign x := compile_full _ x ((correct sign x).mpr good)

theorem valid_time (sign : Fin b→Bool) (x : Row b) (good : Valid sign x) :
    ((tree sign).transcript x).length=budget b := by
  rw [valid_transcript sign x good,answers,List.length_map]
  exact GroundReadoutGateManyUpper.reading_count sign

theorem optimal (sign : Fin b→Bool) :
    (∀ x,(tree sign).run x=true ↔ Valid sign x) ∧ (tree sign).depth=budget b ∧
      ∀ t : Tree b, (∀ x,t.run x=true ↔ Valid sign x) → budget b≤t.depth := by
  refine ⟨correct sign,tree_depth sign,?_⟩
  intro t works
  by_cases zero : b=0
  · simp [budget,zero]
  · simpa [budget,zero] using GroundReadoutGateAdaptiveExact.sharp_depth sign t (Nat.pos_of_ne_zero zero) works

theorem zero_depth (sign : Fin 0→Bool) : (tree sign).depth=0 := by rw [tree_depth]; decide
theorem five_depth (sign : Fin 5→Bool) : (tree sign).depth=4 := by rw [tree_depth]; decide
theorem hundred_depth (sign : Fin 100→Bool) : (tree sign).depth=51 := by rw [tree_depth]; decide

end PhysicalPnp.GroundReadoutGateOptimal
