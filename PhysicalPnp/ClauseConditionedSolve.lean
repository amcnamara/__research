import PhysicalPnp.ClauseConditioned

/-! A polynomial number of one-coordinate conditional queries can force portions of
a SAT witness. A Gaussian solve completes all forced coordinates at once. -/
namespace PhysicalPnp.ClauseConditioned

open Std.Sat (CNF)
open ClauseLocalAffine (Bits Equation Satisfies)
open ClauseFrontierAffine (Data gaussian constraints residual)
open ClauseFrontierFlatCount (Lit pinned pin affineCount failureCount contrary pinned_iff)

def signed (n : ℕ) : List (Lit n) :=
  (List.finRange n).flatMap (fun i=>[(i,false),(i,true)])

@[simp] theorem mem_signed (l : Lit n) : l∈signed n := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [signed]

@[simp] theorem signed_length (n : ℕ) : (signed n).length=2*n := by simp [signed,Nat.mul_comm]

/-- Test whether some residual clause fails on every affine candidate with the
opposite coordinate value. The total for each conditioned region is shared. -/
def blocked (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) :=
  let side := pinned es [contrary l]
  let cap := affineCount side
  cs.any (fun c => failureCount side [c]==cap)

theorem blocked_iff (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) :
    blocked es cs l=true ↔ ∃ c∈cs, ∀ x : Bits n, Satisfies es x →
      x l.1 = !l.2 → c.eval x=false := by
  let side := pinned es [contrary l]
  have cap : failureCount side []=affineCount side := by
    simp [failureCount,pinned,ClauseFrontierFlatCount.failedPins]
  change cs.any (fun c=>failureCount side [c]==affineCount side)=true ↔ _
  rw [List.any_eq_true]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  rw [←cap]
  change ClauseFrontierFlatCount.forcesFailure side [] c=true ↔ _
  rw [ClauseFrontierFlatCount.forcesFailure_iff,ClauseFrontierFlatCount.failures_nil]
  simp [side,pinned_iff,contrary,and_imp]

def forced (es : List (Equation n)) (cs : CNF (Fin n)) : List (Lit n) :=
  (signed n).filter (blocked es cs)

@[simp] theorem mem_forced (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) :
    l∈forced es cs ↔ blocked es cs l=true := by simp [forced]

theorem safe (es : List (Equation n)) (cs : CNF (Fin n)) (x : Bits n)
    (base : Satisfies es x) (sat : cs.eval x=true) :
    Satisfies (pinned es (forced es cs)) x := by
  apply (pinned_iff ..).mpr ⟨base,?_⟩
  intro l hl
  by_contra wrong
  obtain ⟨c,hc,dead⟩ := (blocked_iff ..).mp ((mem_forced ..).mp hl)
  have no := dead x base (Bool.eq_not_of_ne wrong)
  have yes := List.all_eq_true.mp sat c hc
  simp_all

/-- Each residual row is constant, or coincides on the affine candidates with
the truth value of a single signed literal. The algorithm needs no such literal
or per-row classification in its input. -/
def UnaryRows (es : List (Equation n)) (cs : CNF (Fin n)) : Prop :=
  ∀ c∈cs, (∃ b : Bool, ∀ x : Bits n, Satisfies es x → c.eval x=b) ∨
    ∃ l : Lit n, ∀ x : Bits n, Satisfies es x → c.eval x=(x l.1==l.2)

theorem unary_completion (es : List (Equation n)) (cs : CNF (Fin n)) (unary : UnaryRows es cs)
    (x : Bits n) (base : Satisfies es x) (model : cs.eval x=true) (y : Bits n)
    (fit : Satisfies (pinned es (forced es cs)) y) : cs.eval y=true := by
  obtain ⟨candidate,all_⟩ := (pinned_iff ..).mp fit
  apply List.all_eq_true.mpr
  intro c hc
  rcases unary c hc with ⟨b,fixed⟩|⟨l,equiv⟩
  · rw [fixed y candidate,←fixed x base]
    exact List.all_eq_true.mp model c hc
  · have mem : l∈forced es cs := (mem_forced ..).mpr ((blocked_iff ..).mpr
      ⟨c,hc,fun v hv neq=>by rw [equiv v hv,neq]; cases l.2 <;> decide⟩)
    rw [equiv y candidate,all_ l mem,beq_self_eq_true]

def check (F : CNF (Fin n)) (es : List (Equation n)) (cs : CNF (Fin n)) : Option (Data n) :=
  (gaussian (pinned es (forced es cs))).filter (fun v=>F.eval v.get)

def solve (F : CNF (Fin n)) := check F (constraints F) (residual F)

theorem sound (F : CNF (Fin n)) (v : Data n) (found : solve F=some v) : F.eval v.get=true := by
  exact (Option.filter_eq_some.mp found).2

theorem complete (F : CNF (Fin n)) (unary : UnaryRows (constraints F) (residual F)) :
    (solve F).isSome=true ↔ ∃ x : Bits n,F.eval x=true := by
  constructor
  · intro yes
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨v.get,sound F v found⟩
  · rintro ⟨x,model⟩
    have base := ClauseFrontierAffine.needed F x model
    have residualSat := (ClauseFrontierAffine.substitution F x base).symm.trans model
    obtain ⟨v,found⟩ := ClauseFrontierAffine.gaussian_complete (safe _ _ x base residualSat)
    have fit := ClauseFrontierAffine.gaussian_sound found
    have hit := unary_completion _ _ unary x base residualSat v.get fit
    have final := (ClauseFrontierAffine.substitution F v.get ((pinned_iff ..).mp fit).1).trans hit
    exact Option.isSome_iff_exists.mpr ⟨v,Option.filter_eq_some.mpr ⟨found,final⟩⟩

end PhysicalPnp.ClauseConditioned
