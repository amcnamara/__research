import PhysicalPnp.TourSwitchBasisWork
import PhysicalPnp.TourSwitchWeightPairedRaw
import PhysicalPnp.TourSwitchPairedRank

/-! A two-coordinate binary-field program for the paired three-lane graphs.
It reads the two switches of each block consecutively. The first matrix
records which switch value was read. The second sends the surviving value
back to the first coordinate, discarding the forbidden joint choice.
All four matrices are fixed across the family. -/
namespace PhysicalPnp.TourSwitchPairedLinear

open TourSwitchBasis (K Vec Operator Layer follow dot)
open TourSwitchLaneIndex (Block)
open TourSwitchPaired (Vertex)
open TourSwitchParse (Board Directory Represents)
open TourSwitchWeights.Paired (Key Allowed pattern setting naming)
open private ofPairs from PhysicalPnp.TourSwitchLaneChannel

def left : Layer 2
  | false => #v[#v[1,0], #v[0,0]]
  | true  => #v[#v[0,0], #v[1,0]]

def right : Layer 2
  | false => #v[#v[1,1], #v[0,0]]
  | true  => #v[#v[1,0], #v[0,0]]

def state (alive : Bool) : Vec 2 := if alive then #v[1,0] else #v[0,0]

def seed : Vec 2 := state true

theorem pair_step (alive x y : Bool) :
    TourSwitchBasis.apply (right y) (TourSwitchBasis.apply (left x) (state alive)) =
      state (alive && !(x && y)) := by
  revert alive x y
  decide +kernel

theorem read_state (alive : Bool) : dot seed (state alive) = if alive then 1 else 0 := by
  revert alive
  decide +kernel

/-- Choose the order of the two public matrices according to the orientation
of this switch in the initial cover. -/
def orient (A : Layer 2) (flipped : Bool) : Layer 2 :=
  if flipped then fun b => A (!b) else A

@[simp] theorem orient_apply (A : Layer 2) (flipped b : Bool) :
    orient A flipped b = A (b ^^ flipped) := by cases flipped <;> cases b <;> rfl

/-- Chronological position indexes the block first and the switch within it second. -/
def order (m : ℕ) : Fin ((m+1)*2) ≃ Key m :=
  finProdFinEquiv.symm.trans (Equiv.prodComm (Block m) (Fin 2))

def ordered (f : Key m → α) : List α := List.ofFn (fun j => f (order m j))

private theorem ordered_rows (f : Key m → α) :
    ordered f = (List.finRange (m+1)).flatMap (fun i => [f (0,i),f (1,i)]) := by
  unfold ordered order
  change List.ofFn (fun t : Fin ((m+1)*2) => (fun k : Block m × Fin 2 => f (k.2,k.1))
    (finProdFinEquiv.symm t)) = _
  rw [ofPairs (fun k : Block m × Fin 2 => f (k.2,k.1))]
  have row (i : Block m) : List.ofFn (fun j : Fin 2 => f (j,i))=[f (0,i),f (1,i)] := by
    simp [List.ofFn_succ]
  simp only [row]
  rw [List.ofFn_eq_map, List.flatMap_def]

def layers (base : Key m → Bool) : List (Layer 2) :=
  ordered (fun k => orient (if k.1=0 then left else right) (base k))

def bits (use : Key m → Bool) : List Bool := ordered use

@[simp] theorem layers_length (base : Key m → Bool) : (layers base).length=(m+1)*2 := by
  simp only [layers,ordered,List.length_ofFn]

@[simp] theorem bits_length (use : Key m → Bool) : (bits use).length=(m+1)*2 := by
  simp only [bits,ordered,List.length_ofFn]

private def permitted (base use : Key m → Bool) (i : Block m) : Bool :=
  !((use (0,i) ^^ base (0,i)) && (use (1,i) ^^ base (1,i)))

private theorem block_run (base use : Key m → Bool) (is : List (Block m)) (alive : Bool) :
    follow (state alive)
      (is.flatMap (fun i => [orient left (base (0,i)),orient right (base (1,i))]))
      (is.flatMap (fun i => [use (0,i),use (1,i)])) =
      some (state (alive && is.all (permitted base use))) := by
  induction is generalizing alive with
  | nil => simp [follow]
  | cons i is ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, follow, orient_apply,
      pair_step, ih, List.all_cons, Bool.and_assoc, permitted]

private theorem all_iff (base use : Key m → Bool) :
    (List.finRange (m+1)).all (permitted base use)=true ↔ Allowed base use := by
  have pair_iff (a b : Bool) : (!(a && b))=true ↔ (a=true → b=false) := by
    cases a <;> cases b <;> decide
  simp only [List.all_eq_true,List.mem_finRange,forall_const,permitted,pair_iff,Allowed]

theorem run (base use : Key m → Bool) :
    follow seed (layers base) (bits use) = some (state (decide (Allowed base use))) := by
  have ok : (List.finRange (m+1)).all (permitted base use) = decide (Allowed base use) :=
    Bool.eq_iff_iff.mpr (by simpa using all_iff base use)
  simpa only [layers,bits,ordered_rows,ite_true,ite_false,
    (by decide : (1 : Fin 2)≠0),if_neg,if_pos,eq_self,Bool.true_and,ok,seed] using
    block_run base use (List.finRange (m+1)) true

theorem accepts_iff (base use : Key m → Bool) :
    (follow seed (layers base) (bits use)).map (dot seed) = some 1 ↔ Allowed base use := by
  rw [run]
  simp [read_state]

/-- The output tests the actual successor for any numbering of the raw adjacency matrix. -/
theorem exact_numbered (e : Fin n ≃ Vertex m) (use : Key m → Bool) :
    (follow seed (layers (fun _ : Key m => false)) (bits use)).map (dot seed)=some 1 ↔
      (TourSwitchPaired.successor e (pattern use)).IsCycleOn Set.univ := by
  rw [accepts_iff,TourSwitchPaired.successor_cycle]
  simp [Allowed,TourSwitchLaneDialogue.apart,pattern]

/-- The directory can start at any one of the graph's legal covers. -/
theorem exact_relative {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) (use : Key m → Bool) :
    (follow seed (layers (setting e B.base)) (bits use)).map (dot seed)=some 1 ↔
      (TourSwitchWeights.successor D (use ∘ naming D e spec)).IsCycleOn Set.univ := by
  rw [accepts_iff, TourSwitchWeights.Paired.relative_tour]

end PhysicalPnp.TourSwitchPairedLinear
