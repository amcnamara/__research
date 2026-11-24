import PhysicalPnp.ClauseLinearFoldSearch
import PhysicalPnp.ClauseCoverSearchRaw

/-! Repeated folds retain the reconstruction data in outermost-first order.
A public solver can search the shorter formula and restore an assignment on
the original dense or sparse external names. -/
namespace PhysicalPnp.ClauseLinearFold

open LocalReferenceSpin (Formula)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

structure Folded (n : ℕ) where
  result : Formula n
  patterns : List (Pattern n)

def peel : ℕ → Formula n → Folded n
  | 0,F => ⟨F,[]⟩
  | fuel+1,F => match discover F with
      | none => ⟨F,[]⟩
      | some p => let inner := peel fuel (fold p F); ⟨inner.result,p::inner.patterns⟩

def recover (z : Folded n) (x : Fin n→Bool) := z.patterns.foldr restore x

theorem peeled_models (fuel : ℕ) (F : Formula n) :
    (∀x,F.eval x=true → (peel fuel F).result.eval x=true) ∧
    ∀x,(peel fuel F).result.eval x=true → F.eval (recover (peel fuel F) x)=true := by
  induction fuel generalizing F with
  | zero => exact ⟨fun _ h=>h,fun _ h=>h⟩
  | succ t ih =>
    cases hit : discover F with
    | none => simp [peel,hit,recover]
    | some p =>
      obtain ⟨down,up⟩ := ih (fold p F)
      simp only [peel,hit,recover,List.foldr_cons]
      exact ⟨fun x h=>down x (project F p (found hit) x h),fun x h=>lift F p (found hit) _ (up x h)⟩

theorem accounting (fuel : ℕ) (F : Formula n) :
    (peel fuel F).result.length+5*(peel fuel F).patterns.length=F.length := by
  induction fuel generalizing F with
  | zero => simp [peel]
  | succ t ih =>
    cases hit : discover F with
    | none => simp [peel,hit]
    | some p =>
      have short := smaller F p (found hit)
      have telescopes := ih (fold p F)
      simp only [peel,hit,List.length_cons,Nat.mul_succ]
      omega

def preprocess (F : Formula n) := peel (F.length/5) F

theorem terminal (fuel : ℕ) (F : Formula n) (enough : F.length < 5*(fuel+1)) :
    discover (peel fuel F).result=none := by
  induction fuel generalizing F with
  | zero =>
    change discover F=none
    cases h : discover F with
    | none => rfl
    | some p => have short := smaller F p (found h); omega
  | succ t ih =>
    cases hit : discover F with
    | none => simp [peel,hit]
    | some p =>
      have short := smaller F p (found hit)
      simpa only [peel,hit] using ih (fold p F) (by omega)

theorem finished (F : Formula n) : discover (preprocess F).result=none := terminal _ _ (by omega)

def solve (k : ℕ) (F : Formula n) : Option (Fin n→Bool) :=
  let z := preprocess F
  (ClauseCoverSearch.run k z.result).map (fun v=>recover z v.get)

theorem sound (k : ℕ) (F : Formula n) (x : Fin n→Bool) (h : solve k F=some x) : F.eval x=true := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (peeled_models _ F).2 _ (ClauseCoverSearch.sound _ _ _ hv)

theorem on_cover (k : ℕ) (F : Formula n) (s : Finset (Fin n)) (small : s.card≤k)
    (covered : ClauseCoverSearch.Covers s (preprocess F).result) : (solve k F).isSome=true ↔ ∃x,F.eval x=true := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x,sound _ _ _ hx⟩
  · rintro ⟨x,h⟩
    simpa [solve] using ClauseCoverSearch.complete k _ s small covered x ((peeled_models _ F).1 x h)

def search (k : ℕ) (w : Word) : Option Result := do
  let p ← SpectralRawFormula.parse w
  let x ← solve k p.formula
  pure ⟨p,x⟩

theorem certificate (k : ℕ) (w : Word) (r : Result) (hit : search k w=some r) :
    (∃F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨p,read,hr⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,ok,eq⟩ := Option.bind_eq_some_iff.mp hr
  obtain rfl := Option.some.inj eq
  exact ClauseRepairRaw.verified_result _ _ read (sound _ _ _ ok)

end PhysicalPnp.ClauseLinearFold
