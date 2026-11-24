import PhysicalPnp.OraclePhysicalMachine
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Logic.Encodable.Pi
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Effective descriptions of finite addressed tape machines and their clocks.
The running evaluator takes finite tables and lists of natural monomials.
The semantic polynomial is needed only to prove that the catalog is exhaustive. -/
namespace PhysicalPnp.OraclePhysical.Catalog

open Native (Code Op Buffer)

deriving instance Encodable for Mark, Direction, Control, Buffer, Op

private abbrev Table := Σ q : ℕ, Σ a : ℕ,
  Fin (q+1) → Option Bool → Option Bool → Symbol a → Op q a

private instance : Encodable Code := Encodable.ofLeftInverse
  (fun M : Code => (⟨M.extraStates,M.workSymbols,M.transition⟩ : Table))
  (fun t => ⟨t.1,t.2.1,t.2.2⟩) (fun _ => rfl)

abbrev Terms := List (ℕ × ℕ)

def ticks (terms : Terms) (n : ℕ) : ℕ :=
  (terms.map (fun term => term.2 * n^term.1)).sum

noncomputable def poly : Terms → Polynomial ℕ
  | [] => 0
  | term::rest => Polynomial.monomial term.1 term.2 + poly rest

theorem eval_poly (terms : Terms) (n : ℕ) : (poly terms).eval n = ticks terms n := by
  induction terms with
  | nil => simp [poly,ticks]
  | cons a as ih => simp [poly,ticks,ih]

private theorem poly_append (s t : Terms) : poly (s++t) = poly s + poly t := by
  induction s with
  | nil => simp [poly]
  | cons a as ih => simp [poly,ih,add_assoc]

theorem poly_onto : Function.Surjective poly := by
  intro p
  induction p using Polynomial.induction_on' with
  | monomial k c => exact ⟨[(k,c)],by simp [poly]⟩
  | add p q hp hq =>
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨t,rfl⟩ := hq
    exact ⟨s++t,poly_append s t⟩

abbrev Entry := Code × Terms × Terms

private def constant (b : Bool) : Code := ⟨0,0,fun _ _ _ _ => .done b⟩

/-- Two short, executable test entries precede all packed tables. Invalid
codes represent a machine that simply returns false. -/
def entry : ℕ → Entry
  | 0 => (constant true,[],[(0,1)])
  | 1 => (constant false,[],[(0,1)])
  | i+2 => (Encodable.decode i).getD (constant false,[],[])

theorem entry_onto : Function.Surjective entry := by
  intro t
  exact ⟨Encodable.encode t + 2,by simp [entry]⟩

noncomputable def semantic (i : ℕ) : Code × Polynomial ℕ × Polynomial ℕ :=
  let t := entry i
  (t.1,poly t.2.1,poly t.2.2)

theorem semantic_onto : Function.Surjective semantic := by
  rintro ⟨M,s,p⟩
  obtain ⟨w,rfl⟩ := poly_onto s
  obtain ⟨c,rfl⟩ := poly_onto p
  obtain ⟨i,hi⟩ := entry_onto (M,w,c)
  exact ⟨i,by simp [semantic,hi]⟩

end PhysicalPnp.OraclePhysical.Catalog
