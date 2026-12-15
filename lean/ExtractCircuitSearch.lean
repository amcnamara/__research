import ExtractVerifier

/-! Every Boolean circuit has one raw incidence encoding. The algorithm
reads that encoding, writes a verified padded certificate and returns just
its input prefix. Nothing depends on the tag beyond the proved hypothesis. -/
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

def solve (T : SearchCode) (D : Diagram v m) (w : Bits (T.coins (spanSize v m))) :
    Option (Bits v) :=
  (T.run D.encode w).map Diagram.inputs

/-- Scan the first pointer field and copy the designated prefix. -/
def charge (T : SearchCode) (D : Diagram v m) (w : Bits (T.coins (spanSize v m))) : ℕ :=
  T.work D.encode (Layout.extend w) + 2*spanSize v m + 1

theorem parse_length (D : Diagram v m) :
    ∀ i : Fin (spanSize v m), D.encode ⟨0,by unfold spanSize; omega⟩ i 0 = true ↔ i.val = v := by
  intro i
  change D.raw 0 i.val 0 = true ↔ i.val = v
  simp [Diagram.raw]

theorem length_bound (v m : ℕ) : spanSize v m + 2 ≤ (v+m+2)^2 := by
  unfold spanSize
  nlinarith

def Solves (T : SearchCode) (d : ℕ) : Prop :=
  ∀ v m (D : Diagram v m),
    T.coins (spanSize v m) ≤ (v+m+2)^d ∧
    (∀ w : Bits (T.coins (spanSize v m)), charge T D w ≤ (v+m+2)^d ∧
      ∀ x, solve T D w = some x → D.accept x) ∧
    ((∃ x, D.accept x) → 1/2 ≤ 𝔼 w, found (solve T D w))

theorem charge_poly (T : SearchCode) :
    ∃ d, ∀ v m (D : Diagram v m),
      T.coins (spanSize v m) ≤ (v+m+2)^d ∧ ∀ w, charge T D w ≤ (v+m+2)^d := by
  obtain ⟨k,h⟩ := (T.poly.add ((Poly.const 2).mul Poly.size)).add (Poly.const 1)
  refine ⟨2*k,fun v m D => ?_⟩
  have hl := (h (spanSize v m)).trans (Schedule.Fits.raise (length_bound v m) k)
  dsimp only at hl
  constructor
  · exact (T.coins_le _).trans ((show T.bound (spanSize v m) ≤ _ from
      le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans hl)
  · intro w
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (T.clock _ _) _) _) hl

theorem correct {S T : SearchCode} {d : ℕ}
    (hS : Verified S d) (hl : ∀ n, T.coins n = S.coins n)
    (hs : ∀ n (M : CNF n) (r : Stream), T.read M r = S.read (clauses _ M) r)
    (D : Diagram v m) :
    (∀ w x, solve T D w = some x → D.accept x) ∧
    ((∃ x, D.accept x) → 1/2 ≤ 𝔼 w, found (solve T D w)) := by
  have hc := (hS _ (clauses _ D.encode)).2
  unfold solve SearchCode.run
  rw [hl]
  simp_rw [hs]
  constructor
  · intro w x hw
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hw
    exact D.project ((hc.1 w).2 _ hy)
  · rintro ⟨x,hx⟩
    have h := hc.2 ⟨D.output x,D.extend hx⟩
    have e (o : Option (Bits (spanSize v m))) : found (o.map Diagram.inputs) = found o := by
      cases o <;> simp [found]
    simp_rw [e]
    exact h

theorem circuitSearch (C : Machine.Code) (c e : ℕ) :
    ∃ T : SearchCode, ∃ d : ℕ, ∀ E : Tag, Bias C.reader E c e → Solves T d := by
  obtain ⟨S,d,hS⟩ := compiled C c e
  obtain ⟨T,hl,hs⟩ := adapt local_clauses S
  obtain ⟨k,hk⟩ := charge_poly T
  refine ⟨T,k,?_⟩
  intro E premise v m D
  obtain ⟨hw,hx⟩ := correct (hS E premise) hl hs D
  exact ⟨(hk v m D).1, fun w => ⟨(hk v m D).2 w,hw w⟩,hx⟩

#print axioms parse_length
#print axioms circuitSearch

end Circuit
end Loop
end
end PublicExtraction
