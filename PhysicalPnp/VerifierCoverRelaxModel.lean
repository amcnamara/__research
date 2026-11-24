import PhysicalPnp.VerifierCoverTypes
import PhysicalPnp.SignedCutFlowBranch

/-! The two copies of a vertex contribute zero, one, or two to the doubled
cover weight. This is the bipartite-cover formulation of half-integral
vertex cover. See Nemhauser and Trotter, *Vertex packings*, 1975,
https://doi.org/10.1007/BF01580444. The input here may contain loops,
parallel edges and prescribed endpoint values. -/
namespace PhysicalPnp.VerifierCoverRelax

open SignedCutFlow (Side cross)

def amount (l r : Bool) : Fin 3 :=
  ⟨l.toNat+r.toNat,by cases l <;> cases r <;> decide⟩

def labels (l r : Side n) : Half n := fun i=>amount (l i) (r i)

def lowerBit (u : Fin 3) : Bool := decide (0<u.val)
def upperBit (u : Fin 3) : Bool := decide (2≤u.val)

theorem amount_bits (u : Fin 3) : amount (lowerBit u) (upperBit u)=u := by
  fin_cases u <;> rfl

theorem cost_ceiling (u : Half n) : cost u≤2*n := calc
  _ ≤ ∑ _ : Fin n, (2 : ℕ) := Finset.sum_le_sum fun i _=>Nat.le_of_lt_succ (u i).isLt
  _ = _ := by simp [Nat.mul_comm]

/-- The two oriented edge copies are counted independently, including the
two copies of a loop. -/
def missed (l r : Side n) (e : Fin n × Fin n) : ℕ :=
  cross (!(l e.1)) (r e.2) + cross (!(l e.2)) (r e.1)

def misses (E : Edges n) (l r : Side n) := (E.map (missed l r)).sum

theorem misses_zero (E : Edges n) (l r : Side n) :
    misses E l r=0 ↔ ∀e∈E,missed l r e=0 := by
  induction E with
  | nil => simp [misses]
  | cons e es ih =>
    change missed l r e+misses es l r=0 ↔ _
    rw [Nat.add_eq_zero_iff,ih]
    simp

private theorem cover_two : ∀a b c d : Bool,
    cross (!a) d+cross (!c) b=0 → 2≤(amount a b).val+(amount c d).val := by decide

private theorem cover_bits : ∀u v : Fin 3, 2≤u.val+v.val →
    cross (!(lowerBit u)) (upperBit v)+cross (!(lowerBit v)) (upperBit u)=0 := by decide

theorem feasible_labels (E : Edges n) (p : Pins n) (l r : Side n) (zero : misses E l r=0)
    (pins : ∀i b,p i=some b → l i=b ∧ r i=b) : Feasible E p (labels l r) := by
  constructor
  · intro e mem
    exact cover_two _ _ _ _ ((misses_zero E l r).mp zero e mem)
  · intro i b eq
    obtain ⟨left,right⟩:=pins i b eq
    change (amount (l i) (r i)).val=_
    rw [left,right]
    cases b <;> rfl

theorem misses_bits (E : Edges n) (p : Pins n) (u : Half n) (ok : Feasible E p u) :
    misses E (lowerBit ∘ u) (upperBit ∘ u)=0 :=
  (misses_zero ..).mpr (fun e mem=>cover_bits _ _ (ok.1 e mem))

theorem pin_bits (u : Fin 3) (b : Bool) (eq : u.val=if b then 2 else 0) :
    lowerBit u=b ∧ upperBit u=b := by
  fin_cases u <;> cases b <;> simp_all [lowerBit,upperBit]

end PhysicalPnp.VerifierCoverRelax
