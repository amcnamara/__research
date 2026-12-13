import Std

/-! Charge D_W+2W edge by edge. Endpoints of the list of weighted edges
    are regrouped into three vertices per demand. All weights have been
    multiplied by a common positive denominator. -/
namespace WeightedExclusionTriples

abbrev Stub := Bool × Int

def centered (b : Bool) : Int := if b then 2 else -1

def price (s : Stub) := -3 * centered s.1 * s.2

def total (s : List Stub) := (s.map price).sum

theorem reorder {xs ys : List Stub} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, List.map_cons, List.sum_cons] at *; omega
  | swap => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem append (xs ys : List Stub) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.cons_append, List.map_cons, List.sum_cons] at *
    omega

structure Vertex where
  occupied : Bool
  weights : List Int

def Vertex.tags (v : Vertex) : List Stub := v.weights.map (fun w => (v.occupied,w))

theorem vertexPrice (v : Vertex) :
    total v.tags = -3 * centered v.occupied * v.weights.sum := by
  obtain ⟨b,ws⟩ := v
  induction ws with
  | nil => simp [total, Vertex.tags]
  | cons w ws ih =>
    simp only [Vertex.tags, total, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]
    rfl

structure Demand where
  a : Vertex
  b : Vertex
  c : Vertex

def Demand.tags (t : Demand) := t.a.tags ++ t.b.tags ++ t.c.tags

def Balanced (t : Demand) :=
  t.a.weights.sum = t.b.weights.sum ∧ t.b.weights.sum = t.c.weights.sum ∧
  t.a.occupied.toNat + t.b.occupied.toNat + t.c.occupied.toNat = 1

theorem zeroDemand (t : Demand) (h : Balanced t) : total t.tags = 0 := by
  obtain ⟨e,f,n⟩ := h
  rw [Demand.tags, append, append, vertexPrice, vertexPrice, vertexPrice, e,f]
  cases a : t.a.occupied <;> cases b : t.b.occupied <;> cases c : t.c.occupied <;>
    simp [centered,a,b,c] at n ⊢ <;> omega

structure Edge where
  left : Bool
  right : Bool
  weight : Int

def Edge.tags (e : Edge) : List Stub := [(e.left,e.weight),(e.right,e.weight)]

def independent (e : Edge) := (e.left && e.right) = false

def form (e : Edge) : Int :=
  let x := centered e.left
  let y := centered e.right
  (x*x + y*y + 4*x*y)*e.weight

theorem edgePrice (e : Edge) (h : independent e) : total e.tags = form e := by
  cases a : e.left <;> cases b : e.right <;>
    simp [independent,a,b,total,Edge.tags,price,centered,form] at h ⊢ <;> omega

theorem energy (es : List Edge) (ts : List Demand)
    (regroup : (es.flatMap Edge.tags).Perm (ts.flatMap Demand.tags))
    (edges : ∀ e ∈ es, independent e) (triples : ∀ t ∈ ts, Balanced t) :
    (es.map form).sum = 0 := by
  have left (xs : List Edge) (ok : ∀ e ∈ xs, independent e) :
      (xs.map form).sum = total (xs.flatMap Edge.tags) := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, append,
          edgePrice e (ok e (by simp)), ih (fun x hx => ok x (by simp [hx]))]
  have right (ys : List Demand) (ok : ∀ t ∈ ys, Balanced t) :
      total (ys.flatMap Demand.tags) = 0 := by
    induction ys with
    | nil => rfl
    | cons t ys ih =>
      rw [List.flatMap_cons, append, zeroDemand t (ok t (by simp)),
          ih (fun y hy => ok y (by simp [hy])), Int.add_zero]
  rw [left es edges, reorder regroup, right ts triples]

theorem strict (es : List Edge) (ts : List Demand)
    (regroup : (es.flatMap Edge.tags).Perm (ts.flatMap Demand.tags))
    (edges : ∀ e ∈ es, independent e) (triples : ∀ t ∈ ts, Balanced t)
    (positive : 0 < (es.map form).sum) : False := by
  rw [energy es ts regroup edges triples] at positive
  omega

theorem nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- At equality, any supplied factor with the other squares as a
    nonnegative remainder must vanish. -/
theorem kernel (es : List Edge) (ts : List Demand)
    (regroup : (es.flatMap Edge.tags).Perm (ts.flatMap Demand.tags))
    (edges : ∀ e ∈ es, independent e) (triples : ∀ t ∈ ts, Balanced t)
    (factor scale residue : Int) (rest : 0 ≤ residue)
    (split : scale * (es.map form).sum = factor * factor + residue) : factor = 0 := by
  rw [energy es ts regroup edges triples, Int.mul_zero] at split
  have pos := nonnegative factor
  have eq : factor*factor = 0 := by omega
  exact (Int.mul_eq_zero.mp eq).elim id id

#print axioms energy
#print axioms strict
#print axioms kernel

end WeightedExclusionTriples
