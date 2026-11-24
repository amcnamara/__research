import PhysicalPnp.ClauseFrontierForestCounts
import PhysicalPnp.ClauseFrontierSearch
import PhysicalPnp.ClauseFrontierAffineProjection

/-! An overlap plan is constructed just once. Counts under extra pins steer
the witness search one bit at a time. A conservative plan can already prove
a positive instance. Certified coverage supplies exact model counts and can
also prove a negative instance. Other files retain the complete affine solver. -/
namespace PhysicalPnp.ClauseFrontierForest

open Std.Sat
open ClauseLocalAffine (Bits Equation)
open ClauseFrontierFlatCount (space failureCount)
open ClauseFrontierAffine (Data gaussian constraints residual projected)

def models (F : CNF (Fin n)) : Finset (Bits n) := Finset.univ.filter fun x => F.eval x = true

theorem original_models (F : CNF (Fin n)) : solutions (constraints F) (residual F) = models F := by
  ext x
  simp only [solutions,models,Finset.mem_filter,Finset.mem_univ,true_and,ClauseFrontierFlatCount.mem_space]
  constructor
  · rintro ⟨sol,hit⟩
    exact (ClauseFrontierAffine.substitution F x sol).trans hit
  · intro hit
    have sol := ClauseFrontierAffine.needed F x hit
    exact ⟨sol,(ClauseFrontierAffine.substitution F x sol).symm.trans hit⟩

def plan (F : CNF (Fin n)) := prepare (failureCount (constraints F)) (residual F)

def minimum (F : CNF (Fin n)) := lower (plan F) (constraints F)

theorem minimum_spec (F : CNF (Fin n)) :
    minimum F ≤ (models F).card ∧ ((plan F).certified = true → minimum F = (models F).card) := by
  simpa only [minimum,plan,←original_models] using
    lower_spec (constraints F) (constraints F) (fun _ h => h) (residual F)

def walk (P : Plan (CNF.Clause (Fin n))) : List (Fin n) → List (Equation n) → Option (Data n)
  | [],es => gaussian es
  | i::rest,es =>
    let left := fit es i false
    if 0 < lower P left then walk P rest left else walk P rest (fit es i true)

/-- The unread coordinates distinguish every pair still in the affine space. -/
def Determines (keys : List (Fin n)) (es : List (Equation n)) : Prop :=
  ∀ x ∈ space es, ∀ y ∈ space es, (∀ i ∈ keys, x i = y i) → x=y

theorem determines_fit (keys : List (Fin n)) (es : List (Equation n)) (i : Fin n) (b : Bool)
    (old : Determines (i::keys) es) : Determines keys (fit es i b) := by
  intro x hx y hy agree
  apply old x (fit_subset es i b hx) y (fit_subset es i b hy)
  intro j mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact (fit_pins es j b hx).trans (fit_pins es j b hy).symm
  · exact agree j tail

theorem walk_complete (root : List (Equation n)) (ids : CNF (Fin n)) (keys : List (Fin n))
    (es : List (Equation n)) (sub : space es ⊆ space root) (ident : Determines keys es)
    (yes : 0 < lower (prepare (failureCount root) ids) es) :
    ∃ v, walk (prepare (failureCount root) ids) keys es = some v ∧
      v.get ∈ space es ∧ ids.eval v.get = true := by
  induction keys generalizing es with
  | nil =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (yes.trans_le (lower_spec root es sub ids).1)
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,ok⟩ := ClauseFrontierAffine.gaussian_complete ((ClauseFrontierFlatCount.mem_space ..).mp mem)
    have vmem := (ClauseFrontierFlatCount.mem_space ..).mpr (ClauseFrontierAffine.gaussian_sound ok)
    have same := ident v.get vmem x mem (fun _ h => by simp at h)
    exact ⟨v,ok,vmem,same ▸ hit⟩
  | cons i rest ih =>
    let P := prepare (failureCount root) ids
    have go (b : Bool) (pos : 0 < lower P (fit es i b)) :
        ∃ v, walk P rest (fit es i b) = some v ∧ v.get ∈ space es ∧ ids.eval v.get = true := by
      obtain ⟨v,ok,mem,hit⟩ := ih (fit es i b) (fun _ h => sub (fit_subset es i b h))
        (determines_fit rest es i b ident) pos
      exact ⟨v,ok,fit_subset es i b mem,hit⟩
    change ∃ v, walk P (i::rest) es = some v ∧ v.get ∈ space es ∧ ids.eval v.get = true
    by_cases left : 0 < lower P (fit es i false)
    · simpa only [walk,if_pos left] using go false left
    · simpa only [walk,if_neg left] using go true ((positive_child P es i yes).resolve_left left)

theorem recover_positive (F : CNF (Fin n)) (yes : 0 < minimum F) :
    ∃ v, walk (plan F) (List.finRange n) (constraints F) = some v ∧ F.eval v.get = true := by
  have ident : Determines (List.finRange n) (constraints F) := by
    intro x _ y _ same
    exact funext (fun i => same i (List.mem_finRange i))
  obtain ⟨v,ok,mem,hit⟩ := walk_complete (constraints F) (residual F) (List.finRange n) (constraints F)
    (fun _ h => h) ident yes
  exact ⟨v,ok,(ClauseFrontierAffine.substitution F v.get ((ClauseFrontierFlatCount.mem_space ..).mp mem)).trans hit⟩

def solve (F : CNF (Fin n)) : Option (Data n) :=
  let P := plan F
  if 0 < lower P (constraints F) then walk P (List.finRange n) (constraints F)
  else if P.certified then none else (projected F).result

theorem solve_sound (F : CNF (Fin n)) (v : Data n) (found : solve F = some v) : F.eval v.get = true := by
  unfold solve at found
  dsimp only at found
  split at found
  next yes =>
    obtain ⟨u,got,hit⟩ := recover_positive F yes
    exact Option.some.inj (got.symm.trans found) ▸ hit
  next =>
    split at found
    · contradiction
    · exact ClauseFrontierAffine.projected_sound F v found

theorem solve_iff (F : CNF (Fin n)) : (solve F).isSome = true ↔ ∃ x, F.eval x = true := by
  constructor
  · intro got
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp got
    exact ⟨v.get,solve_sound F v found⟩
  · rintro ⟨x,hit⟩
    by_cases pos : 0 < minimum F
    · obtain ⟨v,found,_⟩ := recover_positive F pos
      change 0 < lower (plan F) (constraints F) at pos
      simp [solve,pos,found]
    · have no : (plan F).certified = false := by
        apply Bool.eq_false_iff.mpr
        intro cert
        have mem : x ∈ models F := by simp [models,hit]
        exact pos ((minimum_spec F).2 cert ▸ Finset.card_pos.mpr ⟨x,mem⟩)
      change ¬0 < lower (plan F) (constraints F) at pos
      simpa only [solve,if_neg pos,no,Bool.false_eq_true,if_false] using
        (ClauseFrontierAffine.projected_verdict F).mpr ⟨x,hit⟩

def raw (w : Word) : Option Word := do
  let p ← SpectralRawFormula.parse w
  let v ← solve p.formula
  return TourSwitchClauseRouter.nativeMask w p v.get

theorem raw_verdict (w : Word) : (raw w).isSome = HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases parsed : SpectralRawFormula.parse w with
  | none => simp [raw,parsed]
  | some p =>
    simp only [Option.some.injEq,exists_eq_left']
    rw [←solve_iff p.formula]
    cases hit : solve p.formula <;> simp [raw,parsed,hit]

theorem raw_checked (w out : Word) (found : raw w = some out) : BinarySATVerifier.accepts w out = true := by
  obtain ⟨p,parsed,next⟩ := Option.bind_eq_some.mp found
  obtain ⟨v,hit,endEq⟩ := Option.bind_eq_some.mp next
  have eq : TourSwitchClauseRouter.nativeMask w p v.get = out := Option.some.inj endEq
  exact eq ▸ TourSwitchClauseRouter.checked_mask w p parsed v.get
    ((TourSwitchClauseRouter.inspect_iff _ _).2 (solve_sound _ _ hit))

end PhysicalPnp.ClauseFrontierForest
