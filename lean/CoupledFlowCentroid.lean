import Std

/-!
In a nondegenerate coupled coloring instance the polar centroid can only
kill every input or retain every input. The determinant and parity equations
below are literal two-bit operations. Only propagation connectivity, flow
conservation and surjectivity of edge evaluation are needed from the graph.
-/
namespace CoupledFlowCentroid

abbrev Color := Bool × Bool

def black : Color := (false, false)
def red : Color := (true, false)
def green : Color := (false, true)

def det (u v : Color) : Bool := (u.1 && v.2) ^^ (u.2 && v.1)

def parity (u v w : Color) : Prop :=
  (u.1 ^^ v.1, u.2 ^^ v.2) = w

private theorem axes (u v : Color) (a : det u red = false)
    (b : det v green = false) (c : det u green = det red v) :
    (u = black ∧ v = black) ∨ (u = red ∧ v = green) := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp_all [black, red, green, det]

private theorem test (u v : Color) (a : det u red = det v red)
    (b : det u green = det v green) : u = v := by
  exact Prod.ext (by simpa [det, green] using b) (by simpa [det, red] using a)

private theorem middle (u v w : Color) (a : parity u v w) (b : parity u black w) :
    v = black := by
  have eq := a.trans b.symm
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all [black]

variable {X E : Type}

theorem oneEdge (p f : X → Color) (onto : ∀ a, ∃ x, p x = a)
    (diag : ∀ x, det (f x) (p x) = false)
    (move : ∀ x y, det (f x) (p y) = det (p x) (f y)) :
    (∀ x, f x = black) ∨ (∀ x, f x = p x) := by
  obtain ⟨r,hr⟩ := onto red
  obtain ⟨g,hg⟩ := onto green
  have a := diag r
  have b := diag g
  have c := move r g
  rw [hr] at a c
  rw [hg] at b c
  rcases axes _ _ a b c with ⟨h,k⟩ | ⟨h,k⟩
  · left
    intro x
    apply test
    · rw [← hr, move, h]
      simp [black, det]
    · rw [← hg, move, k]
      simp [black, det]
  · right
    intro x
    apply test
    · simpa only [hr,h] using move x r
    · simpa only [hg,k] using move x g

/-- Mark every incident triple in all orders. The graph premise is propagation
along adjacent edges from any nonempty set closed under that operation. -/
def Connected (atVertex : E → E → E → Prop) : Prop :=
  ∀ P : E → Prop, (∀ i j k, atVertex i j k → P i → P j) →
    (∃ i, P i) → ∀ j, P j

theorem zeroOrIdentity (atVertex : E → E → E → Prop)
    (connected : Connected atVertex) (p f : E → X → Color)
    (onto : ∀ i a, ∃ x, p i x = a)
    (flow : ∀ i j k, atVertex i j k → ∀ x, parity (p i x) (p j x) (p k x))
    (image : ∀ i j k, atVertex i j k → ∀ x, parity (f i x) (f j x) (f k x))
    (diag : ∀ i x, det (f i x) (p i x) = false)
    (move : ∀ i x y, det (f i x) (p i y) = det (p i x) (f i y)) :
    (∀ i x, f i x = black) ∨ (∀ i x, f i x = p i x) := by
  have split := fun i => oneEdge (p i) (f i) (onto i) (diag i) (move i)
  by_cases present : ∃ i, ∀ x, f i x = p i x
  · right
    refine connected (fun i => ∀ x, f i x = p i x) ?_ present
    intro i j k inc hi
    rcases split j with hj | hj
    · exfalso
      rcases split k with hk | hk
      · obtain ⟨x,hx⟩ := onto i red
        have eq := image i j k inc x
        rw [hi, hj, hk, hx] at eq
        simp [parity, red, black] at eq
      · obtain ⟨x,hx⟩ := onto j red
        have eq := image i j k inc x
        rw [hi, hj, hk] at eq
        have h := middle _ _ _ (flow i j k inc x) eq
        rw [hx] at h
        contradiction
    · exact hj
  · left
    intro i
    exact (split i).resolve_right (fun hi => present ⟨i,hi⟩)

#print axioms zeroOrIdentity

end CoupledFlowCentroid
