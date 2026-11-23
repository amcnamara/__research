import PhysicalPnp.ClauseEnergyPolynomial
import PhysicalPnp.GroundReadoutFlowIsing

/-! Integer quadratic terms with attractive pair coefficients compile to
ordinary unit cut records. The public offset accounts for terminal fields and
constant terms, including negative constants. This is the pairwise
submodular graph-cut construction of Kolmogorov and Zabih (2004). -/
namespace PhysicalPnp.ClauseQuadraticFlow

open SignedCutFlow (Side free sink source extend)
open ClauseEnergyPolynomial (bit)

inductive Item (n : ℕ) where
  | constant (c : ℤ)
  | unary (i : Fin n) (c : ℤ)
  | pair (i j : Fin n) (weight : ℕ)
  deriving DecidableEq

def term (x : Side n) : Item n → ℤ
  | .constant c => c
  | .unary i c => c * bit (x i)
  | .pair i j w => -(w : ℤ) * bit (x i) * bit (x j)

def value (xs : List (Item n)) (x : Side n) := (xs.map (term x)).sum

abbrev Edge (n : ℕ) := Fin (n+2) × Fin (n+2)

def edges : Item n → List (Edge n)
  | .constant _ => []
  | .unary i c =>
    List.replicate (2*c.natAbs) (free i, if c<0 then source n else sink n)
  | .pair i j w =>
    List.replicate w (free i,free j) ++ List.replicate w (free i,source n) ++
      List.replicate w (free j,source n)

def shift : Item n → ℤ
  | .constant c => -2*c
  | .unary _ c => if c<0 then -2*c else 0
  | .pair _ _ w => 2*(w : ℤ)

def records (xs : List (Item n)) := xs.flatMap edges
def offset (xs : List (Item n)) := (xs.map shift).sum

def cost (q : Side (n+2)) (e : Edge n) := HotChain.mismatch (q e.1) (q e.2)

private theorem item_cost (t : Item n) (x : Side n) :
    (((edges t).map (cost (extend x))).sum : ℤ) = 2*term x t+shift t := by
  cases t with
  | constant c => simp [edges,term,shift]
  | unary i c =>
    cases c <;> cases hx : x i <;>
      simp [edges,cost,term,shift,bit,hx,HotChain.mismatch,Int.ofNat_nonneg,
        not_lt_of_ge (Int.ofNat_nonneg _)]
    omega
  | pair i j w =>
    cases hi : x i <;> cases hj : x j <;>
      simp [edges,cost,term,shift,bit,hi,hj,HotChain.mismatch] <;> ring

private theorem list_cost (xs : List (Item n)) (x : Side n) :
    (((records xs).map (cost (extend x))).sum : ℤ) = 2*value xs x+offset xs := by
  induction xs with
  | nil => simp [value,offset,records]
  | cons t xs ih =>
    change ((((edges t ++ records xs).map (cost (extend x))).sum : ℕ) : ℤ) = _
    rw [List.map_append,List.sum_append,Nat.cast_add,item_cost,ih]
    simp only [value,offset,List.map_cons,List.sum_cons] at *
    ring

def endpoints (es : List (Edge n)) (i : Fin es.length) : Edge n :=
  es.toArray[i.val]'(by simp)

/-- Build the endpoint array once before passing its indexed reads to the flow. -/
def graph (xs : List (Item n)) :=
  let es := records xs
  let table := es.toArray
  SignedCutFlow.double (fun i : Fin es.length => table[i.val]'(by simp [table]))

theorem cap_eq (xs : List (Item n)) (x : Side n) :
    (SignedCutFlow.cap (graph xs) (extend x) : ℤ) = 2*value xs x+offset xs := by
  change (SignedCutFlow.cap (SignedCutFlow.double (endpoints (records xs))) (extend x) : ℤ) = _
  rw [SignedCutFlow.double_cap]
  have lookup (es : List (Edge n)) (q : Side (n+2)) :
      (∑ i : Fin es.length, cost q (endpoints es i)) = (es.map (cost q)).sum := by
    rw [←List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp [endpoints]
  change ((∑ i, cost (extend x) (endpoints (records xs) i) : ℕ) : ℤ) = _
  rw [lookup,list_cost]

def minimum (xs : List (Item n)) : Side n :=
  GroundReadoutFlow.restrict ((SignedCutFlow.solve (graph xs) (source n) (sink n)).side)

theorem optimal (xs : List (Item n)) (x : Side n) : value xs (minimum xs) ≤ value xs x := by
  let G := graph xs
  let q := (SignedCutFlow.solve G (source n) (sink n)).side
  have cert := (SignedCutFlow.solve_spec G _ _ (SignedCutFlow.terminals_ne n)).1
  have he : extend (minimum xs) = q := GroundReadoutFlow.extend_restrict q cert.source cert.sink
  have cmp := SignedCutFlow.minimum_cut G _ _ (SignedCutFlow.terminals_ne n) (extend x)
    (SignedCutFlow.extend_source x) (SignedCutFlow.extend_sink x)
  change SignedCutFlow.cap (graph xs) q ≤ SignedCutFlow.cap (graph xs) (extend x) at cmp
  rw [←he] at cmp
  have ci := Int.ofNat_le.mpr cmp
  rw [cap_eq,cap_eq] at ci
  omega

def units : Item n → ℕ
  | .constant _ => 0
  | .unary _ c => 2*c.natAbs
  | .pair _ _ w => 3*w

theorem record_count (xs : List (Item n)) : (records xs).length=(xs.map units).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (edges x ++ records xs).length = _
    cases x <;> simp [edges,units,ih]
    omega

theorem flow_budget (xs : List (Item n)) :
    let m := (records xs).length*2
    let out := SignedCutFlow.solve (graph xs) (source n) (sink n)
    out.edgeProbes+out.pathProbes ≤ (m+1)*((n+2)*m)+m*(m*m) :=
  SignedCutFlow.probe_bound (graph xs) _ _ (SignedCutFlow.terminals_ne n)

end PhysicalPnp.ClauseQuadraticFlow
