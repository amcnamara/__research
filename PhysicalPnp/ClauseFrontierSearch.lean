import PhysicalPnp.ClauseFrontierMerge
import PhysicalPnp.TourSwitchClauseRaw

/-! A constructive reader for arbitrary public CNFs. Each step represents the
existential projection over one more input variable. The reverse pass lifts
one surviving suffix back through the same pre-projection states, producing
a witness even when the forward pass combined incomparable branches. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat
open ClausePairBlindRestriction (restrict eval_restrict)
variable [DecidableEq α]

abbrev Frontier (α : Type u) := List (CNF α)

def accepts (fs : Frontier α) (a : α → Bool) : Bool := fs.any (CNF.eval a)

def alternatives (budget : Option ℕ) (A B : CNF α) : Frontier α :=
  if coversRows A B then [A]
  else if coversRows B A then [B]
  else match budget.bind (fun cap => merge? cap A B) with
    | some joined => [joined]
    | none => [A,B]

theorem alternatives_exact (budget : Option ℕ) (A B : CNF α) (a : α → Bool) :
    accepts (alternatives budget A B) a = (A.eval a || B.eval a) := by
  unfold alternatives
  split
  next cover =>
    simp only [accepts,List.any_cons,List.any_nil,Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true]
    exact ⟨Or.inl,fun h => h.elim id (coversRows_eval _ _ a cover)⟩
  next =>
    split
    next cover =>
      simp only [accepts,List.any_cons,List.any_nil,Bool.or_false]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true]
      exact ⟨Or.inr,fun h => h.elim (coversRows_eval _ _ a cover) id⟩
    next =>
      cases h : budget.bind (fun cap => merge? cap A B) with
      | none => simp [accepts]
      | some C =>
        obtain ⟨cap,_,ok⟩ := Option.bind_eq_some.mp h
        simpa [accepts] using merge_exact cap A B C ok a

def children (budget : Option ℕ) (v : α) (F : CNF α) : Frontier α :=
  alternatives budget (restrict F v false) (restrict F v true)

def step (budget : Option ℕ) (v : α) (fs : Frontier α) : Frontier α :=
  let live := (fs.flatMap (children budget v)).filter fun F => !F.contains []
  pruneBy coversRows live

theorem step_exact (budget : Option ℕ) (v : α) (fs : Frontier α) (a : α → Bool) :
    accepts (step budget v fs) a =
      (accepts fs (Function.update a v false) || accepts fs (Function.update a v true)) := by
  have sound (A B : CNF α) := coversRows_eval A B a
  have noEmpty (F : CNF α) (h : F.eval a = true) : [] ∉ F := by
    intro mem
    exact Bool.noConfusion (List.all_eq_true.mp h [] mem)
  have keep (F : CNF α) (h : F.eval a = true) : F.contains [] = false := by
    simpa using noEmpty F h
  have valid (F : CNF α) :
      (children budget v F).any (CNF.eval a) =
      (F.eval (Function.update a v false) || F.eval (Function.update a v true)) := by
    rw [←accepts,children,alternatives_exact,eval_restrict,eval_restrict]
  simp only [step,accepts,pruneBy_any _ _ sound,List.any_filter]
  have skip (F : CNF α) : ((!F.contains []) && F.eval a) = F.eval a := by
    cases h : F.eval a with
    | false => simp
    | true => rw [keep F h]; rfl
  simp only [Bool.and_comm (CNF.eval a _),skip,List.any_flatMap,valid]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.or_eq_true]
  exact ⟨fun ⟨F,mem,h⟩ => h.elim (fun x => Or.inl ⟨F,mem,x⟩) (fun x => Or.inr ⟨F,mem,x⟩),
    fun h => h.elim (fun ⟨F,m,x⟩ => ⟨F,m,Or.inl x⟩) (fun ⟨F,m,x⟩ => ⟨F,m,Or.inr x⟩)⟩

/-- The original frontier is available on the return path. Testing the first
of the two bit values then suffices to recover a witness for its parent. -/
def search (budget : Option ℕ) (base : α → Bool) : List α → Frontier α → Option (α → Bool)
  | [],fs => if accepts fs base then some base else none
  | v::vs,fs => do
    let a ← search budget base vs (step budget v fs)
    let left := Function.update a v false
    return if accepts fs left then left else Function.update a v true

theorem search_sound (budget : Option ℕ) (base : α → Bool) (keys : List α) (fs : Frontier α)
    (a : α → Bool) (found : search budget base keys fs = some a) : accepts fs a = true := by
  induction keys generalizing fs a with
  | nil =>
    simp only [search] at found
    split at found <;> simp_all
  | cons v vs ih =>
    obtain ⟨u,hit,chosen⟩ := Option.bind_eq_some.mp found
    have both := ih _ u hit
    rw [step_exact,Bool.or_eq_true] at both
    by_cases left : accepts fs (Function.update u v false) = true
    · have eq : Function.update u v false = a := by simpa [left] using chosen
      exact eq ▸ left
    · have eq : Function.update u v true = a := by simpa [left] using chosen
      exact eq ▸ both.resolve_left left

def overlay (keys : List α) (values base : α → Bool) (v : α) : Bool :=
  if v ∈ keys then values v else base v

theorem overlay_cons (v : α) (vs : List α) (values base : α → Bool) :
    overlay (v::vs) values base = Function.update (overlay vs values base) v (values v) := by
  funext x
  by_cases same : x=v <;> simp [overlay,same,Function.update]

theorem search_complete (budget : Option ℕ) (base : α → Bool) (keys : List α) (fs : Frontier α)
    (values : α → Bool) (hit : accepts fs (overlay keys values base) = true) :
    (search budget base keys fs).isSome = true := by
  induction keys generalizing fs with
  | nil =>
    have eq : overlay [] values base = base := funext (by simp [overlay])
    simp [search,eq ▸ hit]
  | cons v vs ih =>
    rw [overlay_cons] at hit
    have next : accepts (step budget v fs) (overlay vs values base) = true := by
      rw [step_exact,Bool.or_eq_true]
      cases b : values v with
      | false => exact Or.inl (b ▸ hit)
      | true => exact Or.inr (b ▸ hit)
    obtain ⟨u,found⟩ := Option.isSome_iff_exists.mp (ih _ next)
    simp [search,found]

def solve (budget : Option ℕ) (F : CNF (Fin n)) : Option (Fin n → Bool) :=
  search budget (fun _ => false) (List.finRange n) [F]

theorem solve_sound (budget : Option ℕ) (F : CNF (Fin n)) (a : Fin n → Bool)
    (found : solve budget F = some a) : F.eval a = true := by
  simpa [accepts] using search_sound _ _ _ _ _ found

theorem solve_iff (budget : Option ℕ) (F : CNF (Fin n)) :
    (solve budget F).isSome = true ↔ ∃ a, F.eval a = true := by
  constructor
  · intro yes
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨a,solve_sound _ _ _ hit⟩
  · rintro ⟨a,hit⟩
    apply search_complete (values := a)
    have allKeys : overlay (List.finRange n) a (fun _ => false) = a := funext (by simp [overlay])
    simp [allKeys,accepts,hit]

/-- Return the project's actual occurrence mask on the original binary file. -/
def recover (budget : Option ℕ) (w : Word) : Option Word := do
  let p ← SpectralRawFormula.parse w
  let a ← solve budget p.formula
  return TourSwitchClauseRouter.nativeMask w p a

theorem recover_iff (budget : Option ℕ) (w : Word) :
    (recover budget w).isSome = HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases parsed : SpectralRawFormula.parse w with
  | none => simp [recover,parsed]
  | some p =>
    simp only [Option.some.injEq,exists_eq_left']
    rw [←solve_iff budget p.formula]
    cases h : solve budget p.formula <;> simp [recover,parsed,h]

theorem recover_checked (budget : Option ℕ) (w out : Word) (found : recover budget w = some out) :
    BinarySATVerifier.accepts w out = true := by
  obtain ⟨p,parsed,next⟩ := Option.bind_eq_some.mp found
  obtain ⟨a,hit,last⟩ := Option.bind_eq_some.mp next
  have eq : TourSwitchClauseRouter.nativeMask w p a = out := Option.some.inj last
  rw [←eq]
  exact TourSwitchClauseRouter.checked_mask w p parsed a
    ((TourSwitchClauseRouter.inspect_iff _ _).2 (solve_sound _ _ _ hit))

theorem inP_iff (budget : Option ℕ) :
    InP (fun w => (recover budget w).isSome) ↔ PEqualsNP := by
  rw [show (fun w => (recover budget w).isSome) = HistoryCNF.binarySATLanguage from funext (recover_iff _)]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ClauseFrontier
