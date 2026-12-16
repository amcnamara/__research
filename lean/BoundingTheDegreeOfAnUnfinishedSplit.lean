import PricingAnUnfinishedClauseSplit

/-!
Use the span of products of generators as the degree filtration.
For the application, generators are zero, one and both literals of
each unassigned variable, in the function algebra of the Boolean cube.
-/

namespace Unfinished.Ceiling
noncomputable section
variable {k A I J R : Type} [Field k] [CommRing A] [Algebra k A]

inductive Factors (X : Set A) : ℕ → A → Prop
  | empty {n : ℕ} : Factors X n 1
  | bump {n : ℕ} {y : A} : Factors X n y → Factors X (n+1) y
  | cons {n : ℕ} {y z : A} : z ∈ X → Factors X n y → Factors X (n+1) (z*y)

def deg (k : Type) [Field k] [Algebra k A] (X : Set A) (n : ℕ) : Subspace k A :=
  Submodule.span k {x | Factors X n x}

variable {X H : Set A} {E : Subspace k A} {B m n : ℕ} {x y : A}

theorem deg_up (h : y ∈ deg k X n) : y ∈ deg k X (n+1) := by
  have le : deg k X n ≤ deg k X (n+1) :=
    Submodule.span_le.mpr (fun _ hy => Submodule.subset_span (Factors.bump hy))
  exact le h

theorem deg_mul (a : x ∈ X) (h : y ∈ deg k X n) : x*y ∈ deg k X (n+1) := by
  have le : deg k X n ≤ (deg k X (n+1)).comap (LinearMap.mul k A x) :=
    Submodule.span_le.mpr (fun _ hy => Submodule.subset_span (Factors.cons a hy))
  exact le h

/-- A space including the axioms and closed under all the degree-limited
    proof rules. When H lies in degree B, use the span of derivable lines. -/
structure Closed (X H : Set A) (B : ℕ) (E : Subspace k A) : Prop where
  ax : ∀ z ∈ H, z ∈ E
  mul : ∀ {d z w}, d < B → w ∈ X → z ∈ E → z ∈ deg k X d → w*z ∈ E

theorem block (pc : Closed X H B E) (h : Factors X m x) (le : n+m ≤ B)
    (line : y ∈ E) (size : y ∈ deg k X n) : x*y ∈ E ∧ x*y ∈ deg k X (n+m) := by
  induction h with
  | empty =>
    rw [one_mul]
    refine ⟨line, ?_⟩
    rename_i t
    clear le
    induction t with
    | zero => exact size
    | succ _ ih => exact deg_up ih
  | bump h ih =>
    have low := ih (by omega)
    exact ⟨low.1,deg_up low.2⟩
  | cons z h ih =>
    have low := ih (by omega)
    rw [mul_assoc]
    exact ⟨pc.mul (by omega) z low.1 low.2, deg_mul z low.2⟩

/-- No claim about the proof space occurs in these coordinate conditions.
    An expired product consists of a single axiom and the other factors.
    W is the row width and r is the number of extra factors allowed. -/
structure Products (a : Scheme I J R) (s : Split k A I J) (X H : Set A)
    (W r : ℕ) (p q : I → A) : Prop where
  sum : s.lit false + s.lit true = 1
  literal : ∀ b, s.lit b ∈ X
  width : ∀ j, Factors X W (s.bit j)
  current : ∀ i, Factors X (W*(r+1)) (p i)
  future : ∀ i, Factors X (W*(r+1)) (q i)
  lower : ∀ l, Factors X (W*r) (p (a.lower l))
  insert : ∀ j l, p (a.next j l) = s.bit j * p (a.lower l)
  tick : ∀ b i, s.lit b * q i = s.keep b i • (s.lit b * p i)
  expires : ∀ b i, i ∈ s.check b →
    ∃ u ∈ H, ∃ v, Factors X (W*r) v ∧ s.lit b * p i = v*u

variable {a : Scheme I J R} {s : Split k A I J} {W r : ℕ} {p q : I → A}

theorem within (g : Products a s X H W r p q)
    (small : ∀ u ∈ H, Factors X W u)
    (pc : Closed X H (W*(r+1)+1) E) :
    Valid a s E (deg k X (W*(r+1))) (deg k X (W*r+1)) p q := by
  refine ⟨g.sum, fun i => Submodule.subset_span (g.current i),
    fun i => Submodule.subset_span (g.future i), ?_, g.insert, g.tick, ?_, ?_, ?_⟩
  · exact fun b l => deg_mul (g.literal b) (Submodule.subset_span (g.lower l))
  · intro b i hi
    obtain ⟨u,hu,v,hv,e⟩ := g.expires b i hi
    rw [e]
    exact (block pc hv (n:=W) (by rw [Nat.mul_succ]; omega) (pc.ax u hu)
      (Submodule.subset_span (small u hu))).1
  · exact fun b _ hx hy => pc.mul (Nat.lt_succ_self _) (g.literal b) hx hy
  · exact fun j _ hx hy => (block pc (g.width j) (n:=W*r+1)
      (by rw [Nat.mul_succ]; omega) hx hy).1

inductive ListProducts (a : Scheme I J R) (X H : Set A)
    (W r : ℕ) : (I → A) → List (Split k A I J) → Prop
  | nil (p) : ListProducts a X H W r p []
  | cons {p q s t} : Products a s X H W r p q → ListProducts a X H W r q t →
      ListProducts a X H W r p (s::t)

inductive Proof (k : Type) [Field k] [Algebra k A] (X H : Set A) (B : ℕ) : A → Prop
  | ax {z} : z ∈ H → Proof k X H B z
  | zero : Proof k X H B 0
  | smul {z} : ∀ c : k, Proof k X H B z → Proof k X H B (c • z)
  | add {u v} : Proof k X H B u → Proof k X H B v → Proof k X H B (u+v)
  | mul {d z w} : d < B → w ∈ X → Proof k X H B z → z ∈ deg k X d → Proof k X H B (w*z)

def lines (k : Type) [Field k] [Algebra k A] (X H : Set A) (B : ℕ) : Subspace k A where
  carrier := {z | Proof k X H B z}
  add_mem' := Proof.add
  zero_mem' := Proof.zero
  smul_mem' := fun c _ => Proof.smul c

variable {t : List (Split k A I J)}

theorem record (path : ListProducts a X H W r p t) (small : ∀ u ∈ H, Factors X W u)
    (pc : Closed X H (W*(r+1)+1) E) :
    Recorded a E (deg k X (W*(r+1))) (deg k X (W*r+1)) p t := by
  induction path with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (within h small pc) ih

/-- The last line is a proof of one. The number n of saturation rounds
    contributes nothing to the degree. -/
theorem price (n : ℕ) (small : ∀ u ∈ H, Factors X W u)
    (path : ListProducts a X H W r (fun _ => 1) t)
    {w : List Bool} (fix : pinned t w)
    (reject : ¬accepts a n t (start k I) (fun _ => 1) w) :
    Proof k X H (W*(r+1)+1) 1 := by
  have pc : Closed X H (W*(r+1)+1) (lines k X H (W*(r+1)+1)) :=
    by
      constructor
      · exact fun _ hz => Proof.ax hz
      · intro d z w hd hw hz hs
        exact Proof.mul hd hw hz hs
  exact ceiling n (record path small pc) fix reject

end
end Unfinished.Ceiling

#print axioms Unfinished.Ceiling.block
#print axioms Unfinished.Ceiling.within
#print axioms Unfinished.Ceiling.price
