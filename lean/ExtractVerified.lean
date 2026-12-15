import ExtractPrint
import ExtractCircuitSearch
import ExtractScans

/-! Consuming theorem. Both the clock and soundness precede the semantic
assumption. Only completeness needs a bias hypothesis. The printed version
uses the compact ordered source vector and the two actual trial strings.
The raw version uses the separately addressable ports. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}

namespace Circuit
variable {v m : ℕ}

open Serial

def serialCost (T : SearchCode) (D : Diagram v m) (w : Bits (T.coins (spanSize v m))) :=
  T.serial D.encode (Layout.extend w) + (2*spanSize v m + 1)*sweep (spanSize v m)

def Uniform (T : SearchCode) (d : ℕ) : Prop :=
  Unary.smallProgram T ∧ ∀ v m (D : Diagram v m),
    T.coins (spanSize v m) ≤ (v+m+2)^d ∧
    ∀ w, charge T D w ≤ (v+m+2)^d ∧ serialCost T D w ≤ (v+m+2)^d ∧
      T.stores ((v+m+2)^d) D.encode (Layout.extend w)

def Safe (T : SearchCode) : Prop :=
  ∀ v m (D : Diagram v m) w x, solve T D w = some x → D.accept x

def Complete (T : SearchCode) : Prop :=
  ∀ v m (D : Diagram v m), (∃ x, D.accept x) → 1/2 ≤ 𝔼 w, found (solve T D w)

theorem uniform_of_small {T : SearchCode} (hT : Unary.smallProgram T) :
    ∃ d, Uniform T d := by
  have h₁ := ((Poly.const 2).mul Poly.size).add (Poly.const 1)
  have h₂ := (Poly.const 256).mul ((Poly.size.add (Poly.const 2)).pow 4)
  obtain ⟨d,hd⟩ := (T.poly.add h₁).add (T.poly_serial.add (h₁.mul h₂))
  refine ⟨2*d,hT,?_⟩
  intro v m D
  let n := spanSize v m
  have h := (hd n).trans (Schedule.Fits.raise (length_bound v m) d)
  change T.bound n + (2*n+1) + (T.bound n * sweep (T.bound n) + (2*n+1)*sweep n) ≤
    (v+m+2)^(2*d) at h
  have hs : T.bound n ≤ (v+m+2)^(2*d) := by omega
  refine ⟨(T.coins_le _).trans hs,fun w => ?_⟩
  have hr := T.clock D.encode (Layout.extend w)
  refine ⟨?_,?_, T.registers _ _ hs⟩
  · change T.work _ _ + 2*n + 1 ≤ _
    change _ ≤ T.bound n at hr
    omega
  · exact le_trans (Nat.add_le_add_right (T.serial_bound _ _ le_rfl) _)
      ((Nat.le_add_left _ _).trans h)

theorem compile (A : Capped) (c e : ℕ) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧
      ∀ E : Tag, Bias A.reader E c e → Complete T := by
  obtain ⟨S,hS,rS⟩ := build A c e
  obtain ⟨U,hU,rU⟩ := adapt local_clauses S
  let T := Unary.compileCode U
  obtain ⟨hb,hT,rT⟩ := Unary.reduce U
  obtain ⟨d,hd⟩ := uniform_of_small hb
  have hlen (n : ℕ) : T.coins n = randomLength c e n := (hT n).trans ((hU n).trans (hS n))
  have hs {n} (M : CNF n) (s : Stream) :
      T.read M s = search A.reader c e (clauses _ M) s :=
    (rT n M s).trans ((rU _ M s).trans (rS _ _))
  refine ⟨T,d,hd,?_,?_⟩
  · intro v m D w x hw
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hw
    unfold SearchCode.run at hy
    rw [hs] at hy
    exact D.project (safe_stream _ _ _ _ _ _ hy)
  · intro E premise v m D hx
    obtain ⟨x,hx⟩ := hx
    have hy := yes_stream premise (clauses _ D.encode) ⟨D.output x,D.extend hx⟩
    have hf (o : Option (Bits (spanSize v m))) : found (o.map Diagram.inputs) = found o := by
      cases o <;> simp [found]
    unfold solve SearchCode.run
    simp_rw [hf,hs]
    rw [hlen]
    exact hy

/-- One fixed program. The tag, including all the higher powers, occurs
only in the bias premise. No law of the off-promise answers is needed. -/
theorem printedSearch (C : Machine.Code) (c e : ℕ) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧
      ∀ E : Tag, Bias (Print.reader C) E c e → Complete T :=
  compile (Print.caller C) c e

theorem rawSearch (C : Machine.Code) (c e : ℕ) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧
      ∀ E : Tag, Bias C.reader E c e → Complete T :=
  compile (rawCaller C) c e

theorem never_false {T : SearchCode} (h : Safe T) (D : Diagram v m)
    (hn : ¬∃ x, D.accept x) (w : Bits (T.coins (spanSize v m))) :
    solve T D w = none := by
  cases he : solve T D w with
  | some y => exact (hn ⟨y,h v m D w y he⟩).elim
  | none => rfl

#print axioms printedSearch
#print axioms rawSearch
#print axioms never_false

end Circuit
end Loop
end
end PublicExtraction
