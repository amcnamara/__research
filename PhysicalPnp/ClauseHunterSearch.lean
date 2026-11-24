import PhysicalPnp.ClauseHunterTree
import PhysicalPnp.ClauseFrontierForestSearch
import Mathlib.Data.List.FinRange

/-! A fixed public tree supplies a union bound for clause failures in every
affine slice. Its signed mass splits over complementary pins. A positive
initial bound therefore gives an actual satisfying assignment and private mask.
See D. Hunter, *An upper bound for the probability of a union* (1976),
<https://doi.org/10.2307/3212481>. -/
namespace PhysicalPnp.ClauseHunter

open Std.Sat
open ClauseFrontierForest (Query Plan covered actual volume fragment lower solutions
  fails fit Determines walk)
open ClauseLocalAffine (Equation)
open ClauseFrontierFlatCount (space failureCount)
open ClauseFrontierAffine (Data constraints residual)

theorem legal_volume [DecidableEq Ω] (S : Finset Ω) (sets : V → Finset Ω)
    (ls : List (Link V)) (valid : Legal ls) :
    (covered S sets (ls.map Prod.fst)).card ≤ volume (actual S sets) ls := by
  induction ls with
  | nil => simp [covered,volume]
  | cons e ls ih =>
    rcases e with ⟨a,p⟩
    let tail := covered S sets (ls.map Prod.fst)
    have prior : tail.card ≤ volume (actual S sets) ls := ih valid.2
    have incl : (sets a ∩ S) ∪ tail ⊆ (fragment sets a p ∩ S) ∪ tail := by
      intro x hx
      rcases Finset.mem_union.mp hx with first|last
      · obtain ⟨xa,xs⟩ := Finset.mem_inter.mp first
        cases p with
        | none => exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨xa,xs⟩)
        | some j =>
          by_cases xj : x∈sets j
          · exact Finset.mem_union_right _ ((ClauseFrontierForest.mem_covered ..).mpr
              ⟨xs,j,valid.1 j rfl,xj⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,xj⟩,xs⟩)
      · exact Finset.mem_union_right _ last
    change ((sets a ∩ S) ∪ tail).card ≤ _
    rw [volume,ClauseFrontierForest.charge]
    exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (by omega))

/-- All numerical pair weights reside in one array of arrays. -/
def pairTable (q : Query V) (rows : List V) : Vector (Vector ℕ rows.length) rows.length :=
  let rs := rows.toArray
  Vector.ofFn fun i => Vector.ofFn fun j =>
    q [rs[i.val]'(by simp [rs]),rs[j.val]'(by simp [rs])]

def planRows (q : Query V) (rows : List V) : Plan V :=
  let weights := pairTable q rows
  let ls := tree (fun i j => (weights.get i).get j) (List.finRange rows.length)
  ⟨ls.map (relink rows.get),false⟩

theorem planRows_spec (q : Query V) (rows : List V) :
    Legal (planRows q rows).links ∧ ((planRows q rows).links.map Prod.fst).Perm rows := by
  let w := fun i j => ((pairTable q rows).get i).get j
  obtain ⟨valid,perm⟩ := tree_spec w (List.finRange rows.length)
  refine ⟨legal_map rows.get _ valid,?_⟩
  have result := perm.map rows.get
  rw [List.finRange_map_get] at result
  simpa only [planRows,w,List.map_map,relink,Function.comp_def] using result

theorem legal_lower (P : Plan (CNF.Clause (Fin n))) (F : CNF (Fin n))
    (legal : Legal P.links) (names : (P.links.map Prod.fst).Perm F) (es : List (Equation n)) :
    lower P es ≤ (solutions es F).card := by
  have count := legal_volume (space es) fails P.links legal
  have same : covered (space es) fails (P.links.map Prod.fst) = covered (space es) fails F := by
    ext x
    simp only [ClauseFrontierForest.mem_covered]
    simp_rw [names.mem_iff]
  rw [same] at count
  have sub : covered (space es) fails F ⊆ space es := fun _ h => ((ClauseFrontierForest.mem_covered ..).mp h).1
  rw [lower,ClauseFrontierFlatCount.affineCount_eq,ClauseFrontierForest.remaining,Finset.card_sdiff sub]
  rw [show failureCount es = actual (space es) fails from funext (ClauseFrontierForest.query_exact es)]
  exact Nat.sub_le_sub_left count _

def plan (F : CNF (Fin n)) := planRows (failureCount (constraints F)) (residual F)

def estimate (F : CNF (Fin n)) := lower (plan F) (constraints F)

theorem estimate_le (F : CNF (Fin n)) : estimate F ≤ (ClauseFrontierForest.models F).card := by
  obtain ⟨legal,names⟩ := planRows_spec (failureCount (constraints F)) (residual F)
  exact ClauseFrontierForest.original_models F ▸ legal_lower (plan F) _ legal names _

theorem walk_positive (P : Plan (CNF.Clause (Fin n))) (F : CNF (Fin n))
    (legal : Legal P.links) (names : (P.links.map Prod.fst).Perm F) (keys : List (Fin n))
    (es : List (Equation n)) (ident : Determines keys es) (pos : 0 < lower P es) :
    ∃ v, walk P keys es = some v ∧ v.get ∈ space es ∧ F.eval v.get=true := by
  induction keys generalizing es with
  | nil =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (pos.trans_le (legal_lower P F legal names es))
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,ok⟩ := ClauseFrontierAffine.gaussian_complete ((ClauseFrontierFlatCount.mem_space ..).mp mem)
    have vmem := (ClauseFrontierFlatCount.mem_space ..).mpr (ClauseFrontierAffine.gaussian_sound ok)
    have same := ident v.get vmem x mem (fun _ h => by simp at h)
    exact ⟨v,ok,vmem,same ▸ hit⟩
  | cons i rest ih =>
    have go (b : Bool) (h : 0 < lower P (fit es i b)) :
        ∃ v, walk P rest (fit es i b)=some v ∧ v.get∈space es ∧ F.eval v.get=true := by
      obtain ⟨v,ok,mem,hit⟩ := ih (fit es i b) (ClauseFrontierForest.determines_fit rest es i b ident) h
      exact ⟨v,ok,ClauseFrontierForest.fit_subset es i b mem,hit⟩
    by_cases left : 0 < lower P (fit es i false)
    · simpa only [walk,if_pos left] using go false left
    · simpa only [walk,if_neg left] using go true ((ClauseFrontierForest.positive_child P es i pos).resolve_left left)

def candidate (F : CNF (Fin n)) : Option (Data n) :=
  let es := constraints F
  let P := planRows (failureCount es) (residual F)
  if 0 < lower P es then walk P (List.finRange n) es else none

theorem candidate_positive (F : CNF (Fin n)) (pos : 0 < estimate F) :
    ∃ v, candidate F=some v ∧ F.eval v.get=true := by
  obtain ⟨legal,names⟩ := planRows_spec (failureCount (constraints F)) (residual F)
  have ident : Determines (List.finRange n) (constraints F) := by
    intro x _ y _ same
    exact funext (fun i => same i (List.mem_finRange i))
  obtain ⟨v,ok,mem,hit⟩ := walk_positive (plan F) _ legal names _ _ ident pos
  change 0 < lower (plan F) (constraints F) at pos
  exact ⟨v,by change (if 0<lower (plan F) (constraints F) then _ else _)=_; simpa only [if_pos pos] using ok,
    (ClauseFrontierAffine.substitution F v.get ((ClauseFrontierFlatCount.mem_space ..).mp mem)).trans hit⟩

theorem candidate_sound (F : CNF (Fin n)) (v : Data n) (hit : candidate F=some v) : F.eval v.get=true := by
  by_cases pos : 0 < estimate F
  · obtain ⟨u,got,ok⟩ := candidate_positive F pos
    exact Option.some.inj (got.symm.trans hit) ▸ ok
  · change (if 0<estimate F then _ else none)=some v at hit
    simp [pos] at hit

theorem candidate_iff (F : CNF (Fin n)) : (candidate F).isSome=true ↔ 0<estimate F := by
  by_cases pos : 0<estimate F
  · obtain ⟨v,hit,_⟩ := candidate_positive F pos
    simp [hit,pos]
  · change ((if 0<estimate F then _ else none) : Option _).isSome=true ↔ _
    simp [pos]

def raw (w : Word) : Option Word := do
  let p ← SpectralRawFormula.parse w
  let v ← candidate p.formula
  return TourSwitchClauseRouter.nativeMask w p v.get

theorem raw_checked (w out : Word) (found : raw w = some out) : BinarySATVerifier.accepts w out=true := by
  obtain ⟨p,parsed,next⟩ := Option.bind_eq_some.mp found
  obtain ⟨v,hit,endEq⟩ := Option.bind_eq_some.mp next
  have eq : TourSwitchClauseRouter.nativeMask w p v.get = out := Option.some.inj endEq
  exact eq ▸ TourSwitchClauseRouter.checked_mask w p parsed v.get
    ((TourSwitchClauseRouter.inspect_iff _ _).2 (candidate_sound _ _ hit))

end PhysicalPnp.ClauseHunter
