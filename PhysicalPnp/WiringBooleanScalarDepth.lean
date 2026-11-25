import PhysicalPnp.WiringBooleanScalar

/-! A layered arithmetic circuit over the field with five elements. A layer
reads stored wires, forms a vector of binary products, and writes a vector of
sums and differences of old wires and products. Repeated indices implement
fanout. Depth counts only the successive layers of products. -/

namespace PhysicalPnp.WiringBooleanScalar.Depth

open MvPolynomial

attribute [local instance] prime_five

private theorem mapped (v : Vector α n) (f : α → β) :
    (v.map f).get = fun i => f (v.get i) := by
  funext i
  change (v.map f)[i.val] = f v[i.val]
  rw [Vector.getElem_map]

inductive Expr (I : Type) where
  | constant (c : Field5)
  | wire (i : I)
  | add (p q : Expr I)
  | sub (p q : Expr I)

namespace Expr

def run {R : Type} [Ring R] (literal : Field5 → R) (x : I → R) : Expr I → R
  | .constant c => literal c
  | .wire i => x i
  | .add p q => p.run literal x + q.run literal x
  | .sub p q => p.run literal x - q.run literal x

def additions : Expr I → ℕ
  | .constant _ | .wire _ => 0
  | .add p q | .sub p q => p.additions+q.additions+1

theorem transfer [Ring R] [Ring S] (h : R →+* S) (a : Field5 → R) (b : Field5 → S)
    (x : I → R) (y : I → S) (constants : ∀ c, h (a c)=b c) (wires : ∀ i,h (x i)=y i)
    (p : Expr I) : h (p.run a x) = p.run b y := by
  induction p <;> simp_all only [run, map_add, map_sub]

theorem degree (p : Expr I) (x : I → Polynomial J) (d : ℕ) (bound : ∀ i,(x i).totalDegree ≤ d) :
    (p.run C x).totalDegree ≤ d := by
  induction p with
  | constant c => simp [run]
  | wire i => exact bound i
  | add p q hp hq => exact (totalDegree_add _ _).trans (max_le hp hq)
  | sub p q hp hq => exact (totalDegree_sub _ _).trans (max_le hp hq)

end Expr

structure Layer (n q : ℕ) where
  count : ℕ
  factors : Vector (Expr (Fin n) × Expr (Fin n)) count
  outputs : Vector (Expr (Fin n ⊕ Fin count)) q

namespace Layer

def run [Ring R] (g : Layer n q) (literal : Field5 → R) (v : Vector R n) : Vector R q :=
  let products := g.factors.map (fun pair => pair.1.run literal v.get * pair.2.run literal v.get)
  g.outputs.map (fun p => p.run literal (Sum.elim v.get products.get))

def additions (g : Layer n q) : ℕ :=
  (∑ i, ((g.factors.get i).1.additions + (g.factors.get i).2.additions)) +
    ∑ j, (g.outputs.get j).additions

theorem get [Ring R] (g : Layer n q) (literal : Field5 → R) (v : Vector R n) (j : Fin q) :
    (g.run literal v).get j = (g.outputs.get j).run literal (Sum.elim v.get (fun i =>
      (g.factors.get i).1.run literal v.get * (g.factors.get i).2.run literal v.get)) := by
  simp only [run, mapped]

theorem transfer [Ring R] [Ring S] (g : Layer n q) (h : R →+* S) (a : Field5 → R) (b : Field5 → S)
    (v : Vector R n) (w : Vector S n) (constants : ∀ c,h (a c)=b c)
    (wires : ∀ i,h (v.get i)=w.get i) (j : Fin q) : h ((g.run a v).get j) = (g.run b w).get j := by
  rw [g.get, g.get]
  apply Expr.transfer _ _ _ _ _ constants
  intro i
  cases i with
  | inl i => exact wires i
  | inr i =>
    change h (_ * _) = _ * _
    rw [map_mul, Expr.transfer h a b _ _ constants wires, Expr.transfer h a b _ _ constants wires]

theorem degree (g : Layer n q) (v : Vector (Polynomial I) n) (d : ℕ)
    (bound : ∀ i,(v.get i).totalDegree ≤ d) (j : Fin q) :
    ((g.run C v).get j).totalDegree ≤ 2*d := by
  rw [g.get]
  apply Expr.degree
  intro i
  cases i with
  | inl u => exact (bound u).trans (by omega)
  | inr u =>
    exact (totalDegree_mul _ _).trans (by
      have left := ((g.factors.get u).1).degree v.get d bound
      have right := ((g.factors.get u).2).degree v.get d bound
      omega)

end Layer

/-- The first vector is computed with free affine operations. Each later
vector is stored before the next layer can use it. -/
inductive Circuit (I : Type) : ℕ → ℕ → Type where
  | initial {n : ℕ} (outputs : Vector (Expr I) n) : Circuit I 0 n
  | step {k n q : ℕ} (prev : Circuit I k n) (g : Layer n q) : Circuit I (k+1) q

namespace Circuit

def run [Ring R] (literal : Field5 → R) (x : I → R) : Circuit I k n → Vector R n
  | .initial out => out.map (fun p => p.run literal x)
  | .step prev g => g.run literal (prev.run literal x)

def multiplications : Circuit I k n → ℕ
  | .initial _ => 0
  | .step prev g => prev.multiplications + g.count

def additions : Circuit I k n → ℕ
  | .initial out => ∑ i,(out.get i).additions
  | .step prev g => prev.additions + g.additions

theorem transfer [Ring R] [Ring S] (p : Circuit I k n) (h : R →+* S) (a : Field5 → R)
    (b : Field5 → S) (x : I → R) (y : I → S) (constants : ∀ c,h (a c)=b c)
    (wires : ∀ i,h (x i)=y i) (j : Fin n) : h ((p.run a x).get j) = (p.run b y).get j := by
  induction p with
  | initial out =>
    simpa only [run, mapped] using
      (out.get j).transfer h a b x y constants wires
  | step prev g ih => exact g.transfer h a b _ _ constants ih j

/-- The polynomial computed by an output wire for unrestricted field inputs. -/
noncomputable def polynomial (p : Circuit I k n) (j : Fin n) : Polynomial I := (p.run C X).get j

theorem evaluates (p : Circuit I k n) (j : Fin n) (x : I → Field5) :
    eval x (p.polynomial j) = (p.run id x).get j :=
  p.transfer (eval x) C id X x (fun _ => eval_C ..) (fun _ => eval_X ..) j

theorem degree (p : Circuit I k n) (j : Fin n) : (p.polynomial j).totalDegree ≤ 2^k := by
  induction p with
  | initial out =>
    simpa only [polynomial, run, mapped, pow_zero] using
      (out.get j).degree (X : I → Polynomial I) 1 (fun i => (totalDegree_X i).le)
  | step prev g ih =>
    simpa only [pow_succ', polynomial, run] using g.degree (prev.run C X) _ ih j

/-- All wire reuse is allowed. The output is calibrated only on the Boolean inputs. -/
theorem lower [Fintype I] (p : Circuit I k n) (j : Fin n)
    (calibrated : ∀ s : I → Bool, (p.run id (fun i => bit (s i))).get j = 0 ↔ ∀ i,s i = false) :
    Fintype.card I ≤ 4*2^k := by
  have correct : Isolates (p.polynomial j) := fun s => (p.evaluates j _).symm ▸ calibrated s
  exact (degree_lower _ correct).trans (Nat.mul_le_mul_left 4 (p.degree j))

end Circuit

end PhysicalPnp.WiringBooleanScalar.Depth
