import PhysicalPnp.SignedGroundMedian

/-! A triangle with three repulsive unit bonds and a unit charge at each true
port has exactly three minima. Switching the first spin in each triangle leaves
only the bond between its other two ports repulsive. -/
namespace PhysicalPnp.SignedGroundTriangle

open SignedCut (Network)
open SignedGroundMedian (energy switched Covers)
open IsingSignedPatch (edgeCost)

abbrev Site (b : ℕ) := Fin b × Fin 3
abbrev Bond (b : ℕ) := Fin b × Fin 3
abbrev State (b : ℕ) := Site b → Bool

def network (b : ℕ) : Network (Site b) (Bond b) where
  left e := e
  right e := (e.1,e.2+1)
  negative _ := true

def strength (_ : Bond b) : ℝ := 1
def field (_ : Site b) (v : Bool) : ℝ := v.toNat
def cost (x : State b) := energy (network b) strength field x

def row (x : State b) (i : Fin b) (j : Fin 3) := x (i,j)
def weight (r : Fin 3→Bool) := ∑j,(r j).toNat
def blockCost (r : Fin 3→Bool) := (∑j,edgeCost true (r j) (r (j+1)))+weight r

/-- Actual integer energies at Hamming weights zero through three. -/
theorem block_table : ∀r : Fin 3→Bool,
    blockCost r=if weight r=0 then 3 else if weight r=1 then 2 else if weight r=2 then 3 else 6 := by decide

theorem block_square : ∀r : Fin 3→Bool,
    (blockCost r:ℤ)=2+((weight r:ℤ)-1)^2 := by decide

def invalid (x : State b) := Finset.univ.filter (fun i=>weight (row x i)≠1)

def choice (s : Fin b→Fin 3) (v : Site b) : Bool := decide (v.2=s v.1)

private def selected (r : Fin 3→Bool) : Fin 3 := if r 0 then 0 else if r 1 then 1 else 2

private theorem decode_row : ∀r : Fin 3→Bool,weight r=1 → ∀j,r j=decide (j=selected r) := by decide
private theorem chosen_select : ∀j : Fin 3,selected (fun k=>decide (k=j))=j := by decide
private theorem chosen_cost : ∀j : Fin 3,blockCost (fun k=>decide (k=j))=2 := by decide

theorem sum_cost (x : State b) : cost x=∑i : Fin b,(blockCost (row x i) : ℝ) := by
  simp [cost,energy,network,strength,field,SignedCut.cost,blockCost,weight,row,
    Fintype.sum_prod_type,Finset.sum_add_distrib]

/-- Each invalid block costs at least one unit above the independent ground floor. -/
theorem gap (x : State b) : 2*(b:ℝ)+((invalid x).card:ℝ)≤cost x := by
  have block : ∀r : Fin 3→Bool,2+(if weight r≠1 then 1 else 0)≤blockCost r := by decide
  have counted : 2*b+(invalid x).card≤∑i : Fin b,blockCost (row x i) := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,Nat.mul_comm b 2,invalid,Finset.card_filter] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _=>block (row x i))
  rw [sum_cost]
  exact_mod_cast counted

theorem floor (x : State b) : 2*(b:ℝ)≤cost x := by
  have n : 0≤((invalid x).card:ℝ) := Nat.cast_nonneg _
  linarith only [gap x,n]

theorem choice_cost (s : Fin b→Fin 3) : cost (choice s)=2*(b:ℝ) := by
  have atBlock (i : Fin b) : blockCost (row (choice s) i)=2 := chosen_cost (s i)
  simp [sum_cost,atBlock,mul_comm]

theorem ground_iff (x : State b) : cost x=2*(b:ℝ) ↔ ∃s : Fin b→Fin 3,x=choice s := by
  constructor
  · intro eq
    have hot (i : Fin b) : weight (row x i)=1 := by
      by_contra bad
      have occurs : i∈invalid x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
      have positive : 0<((invalid x).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,occurs⟩)
      linarith only [gap x,eq,positive]
    exact ⟨fun i=>selected (row x i),funext (fun v=>decode_row (row x v.1) (hot v.1) v.2)⟩
  · rintro ⟨s,rfl⟩
    exact choice_cost s

theorem minimizes_iff (x : State b) :
    (∀ y : State b,cost x≤cost y) ↔ ∃s : Fin b→Fin 3,x=choice s := by
  rw [←ground_iff]
  constructor
  · intro least
    exact le_antisymm ((least (choice (fun _=>0))).trans_eq (choice_cost _)) (floor x)
  · intro eq y
    rw [eq]
    exact floor y

def groundEquiv (b : ℕ) : (Fin b→Fin 3) ≃ {x : State b // cost x=2*(b:ℝ)} where
  toFun s := ⟨choice s,choice_cost s⟩
  invFun x i := selected (row x.val i)
  left_inv s := funext (fun i=>chosen_select (s i))
  right_inv x := by
    obtain ⟨s,hs⟩ := (ground_iff x.val).mp x.property
    apply Subtype.ext
    change choice (fun i=>selected (row x.val i))=x.val
    rw [hs]
    exact congrArg choice (funext (fun i=>chosen_select (s i)))

theorem ground_count (b : ℕ) : Fintype.card {x : State b // cost x=2*(b:ℝ)}=3^b := by
  rw [←Fintype.card_congr (groundEquiv b),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def frame (v : Site b) := decide (v.2=0)
def framedNetwork (b : ℕ) := switched (network b) frame
def pin (i : Fin b) : Site b := (i,1)

theorem repulsive (e : Bond b) : (framedNetwork b).negative e=true ↔ e.2=1 := by
  have per : ∀j : Fin 3,(true ^^ decide (j=0) ^^ decide (j+1=0))=true ↔ j=1 := by decide
  exact per e.2

theorem covers (b : ℕ) : Covers (framedNetwork b) pin := by
  intro e bad
  exact ⟨e.1,Or.inl (Prod.ext rfl ((repulsive e).mp bad).symm)⟩

theorem pin_injective (b : ℕ) : Function.Injective (@pin b) := fun _ _ eq=>congrArg Prod.fst eq

def framedCost (x : State b) := energy (framedNetwork b) strength (fun v q=>field v (frame v ^^ q)) x

/-- The visible literals in the new coordinates are frame(v) XOR x(v). -/
theorem read_cost (x : State b) : framedCost x=cost (SignedCut.flip frame x) := by
  have cancel : SignedCut.flip frame (SignedCut.flip frame x)=x := funext (fun v=>by simp [SignedCut.flip])
  simpa only [framedCost,cost,framedNetwork,cancel] using
    SignedGroundMedian.switched_energy (network b) strength field frame (SignedCut.flip frame x)

theorem framed_ground (x : State b) :
    framedCost x=2*(b:ℝ) ↔ ∃s : Fin b→Fin 3,SignedCut.flip frame x=choice s := by
  rw [read_cost,ground_iff]

theorem framed_gap (x : State b) : 2*(b:ℝ)+((invalid (SignedCut.flip frame x)).card:ℝ)≤framedCost x := by
  rw [read_cost]
  exact gap _

def negativeIndex (b : ℕ) : {e : Bond b // (framedNetwork b).negative e=true} ≃ Fin b where
  toFun e := e.1.1
  invFun i := ⟨(i,1),(repulsive _).mpr rfl⟩
  left_inv e := Subtype.ext (Prod.ext rfl ((repulsive _).mp e.property).symm)
  right_inv _ := rfl

/-- Three visible spins, three unit bonds, three unary fields, and exactly one
repulsive bond in the displayed frame per block. -/
theorem counts (b : ℕ) : Fintype.card (Site b)=3*b ∧ Fintype.card (Bond b)=3*b ∧
    Fintype.card {e : Bond b // (framedNetwork b).negative e=true}=b := by
  have n := Fintype.card_congr (negativeIndex b)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm b 3,true_and] using
    (show b*3=b*3 ∧ b*3=b*3 ∧ _ from ⟨rfl,rfl,n⟩)

theorem empty (x : State 0) : cost x=0 := by simp [sum_cost]

end PhysicalPnp.SignedGroundTriangle
