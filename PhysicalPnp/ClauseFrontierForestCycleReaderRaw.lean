import PhysicalPnp.ClauseFrontierForestCycleReader
import PhysicalPnp.ClauseFrontierForestCycleRaw

/-! Apply the four-name scope test to the same parsed CNFs on which the
forest method exhausts the Boolean cube. The complete fallback receives
the original packed data whenever the precheck passes. -/
namespace PhysicalPnp.ClauseFrontierForestCycleReader

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope literals parsePacked)
open SpectralRawFormula (Packed)
open ClauseEnergyPolynomial (Meter)

theorem LocalConflict.perm {F G : Formula n} (bad : LocalConflict F) (ord : G.Perm F) : LocalConflict G := by
  obtain ⟨r,mem,small,cover⟩:=bad
  refine ⟨r,ord.mem_iff.mpr mem,small,?_⟩
  intro x; obtain ⟨c,hc,flat,off⟩:=cover x
  exact ⟨c,ord.mem_iff.mpr hc,flat,off⟩

theorem LocalConflict.rename {F : Formula n} (bad : LocalConflict F) (e : Fin n ↪ Fin k) :
    LocalConflict (F.relabel e) := by
  obtain ⟨r,mem,small,cover⟩:=bad
  refine ⟨r.relabel e,List.mem_map.mpr ⟨r,mem,rfl⟩,?_,?_⟩
  · simpa only [ClauseLocalBlocks.scope_relabel,Finset.card_map] using small
  · intro x; obtain ⟨c,hc,flat,off⟩:=cover (x∘e)
    refine ⟨c.relabel e,List.mem_map.mpr ⟨c,hc,rfl⟩,?_,CNF.Clause.eval_relabel.trans off⟩
    rw [ClauseLocalBlocks.scope_relabel,ClauseLocalBlocks.scope_relabel,flat]

open ClauseFrontierForestCycle (Label sites formula row row_mem row_false addr data)

private theorem same_scope (u v : Label n) (site : u.2.1=v.2.1) : scope (row u)=scope (row v) := by
  simp [scope,row,List.map_map,Function.comp_def,site]

/-- Fix any one data bit. Across all banks its public four-site bucket
contains a clause failing at every assignment on those sites. -/
theorem cycle_conflict (n : ℕ) (i : Fin (n+2)) : LocalConflict (formula n) := by
  let seed : Label n := (fun _=>false,i,false)
  refine ⟨row seed,row_mem seed,(ClauseFrontierForestCycle.width_four seed).le,?_⟩
  intro x
  let l : Label n:=(fun j=>x (addr n j),i,x (data i))
  exact ⟨row l,row_mem l,same_scope l seed rfl,(row_false ..).mpr ⟨fun _=>rfl,rfl⟩⟩

inductive Front where
  | malformed
  | refuted
  | pass (p : Packed)

/-- Parse and pack once. A positive result from the local contradiction
checker returns before preparing any forest or any global assignment. -/
def prepare (w : Word) : Meter Front :=
  let p := parsePacked w
  match p.value with
  | none => ⟨.malformed,p.work+1⟩
  | some packed =>
    let r := precheck packed.formula
    ⟨if r.value then .refuted else .pass packed,p.work+r.work+2⟩

theorem prepare_value (w : Word) : (prepare w).value =
    match SpectralRawFormula.parse w with
    | none => .malformed
    | some p => if (precheck p.formula).value then .refuted else .pass p := by
  cases h : SpectralRawFormula.parse w <;> simp [prepare,ClauseLocalBlocks.parsePacked_value,h]

def budget (L : ℕ) := 35*(L+1)^3+520*(L+1)^2+2

theorem prepare_work (w : Word) : (prepare w).work≤budget w.length := by
  have read:=ClauseLocalBlocks.parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none=>simp only [prepare,ClauseLocalBlocks.parsePacked_value,h,budget]; omega
  | some p=>
    have length_ := (SpectralRawFormula.parse_budget w p h).2
    change 1+2*p.formula.length+3*literals p.formula≤w.length at length_
    have check_:=precheck_work p.formula w.length (by omega) (by omega)
    simp only [prepare,ClauseLocalBlocks.parsePacked_value,h,budget]; omega

def read (w : Word) : Option Word :=
  match (prepare w).value with
  | .malformed | .refuted => none
  | .pass p => do
    let v ← ClauseFrontierForest.solve p.formula
    return TourSwitchClauseRouter.nativeMask w p v.get

theorem read_eq (w : Word) : read w=ClauseFrontierForest.raw w := by
  rw [read,prepare_value]
  cases h : SpectralRawFormula.parse w with
  | none=>simp [ClauseFrontierForest.raw,h]
  | some p=>
    cases c : (precheck p.formula).value with
    | false=>simp [ClauseFrontierForest.raw,h,c]
    | true=>
      have no : ClauseFrontierForest.solve p.formula=none := by
        cases hit : ClauseFrontierForest.solve p.formula with
        | none=>rfl
        | some v=>exact Bool.noConfusion ((refuted _ c v.get).symm.trans (ClauseFrontierForest.solve_sound _ _ hit))
      simp [ClauseFrontierForest.raw,h,c,no]

theorem verdict (w : Word) : (read w).isSome=HistoryCNF.binarySATLanguage w :=
  (congrArg Option.isSome (read_eq w)).trans (ClauseFrontierForest.raw_verdict w)

theorem checked (w out : Word) (found : read w=some out) : BinarySATVerifier.accepts w out=true :=
  ClauseFrontierForest.raw_checked _ _ ((read_eq w).symm.trans found)

/-- Different spellings and all clause orders have the same early return.
The previous reader uses the same parser and checks all original assignments. -/
theorem same_word (n : ℕ) (G : Formula (sites n)) (ord : G.Perm (formula n))
    (f : Fin (sites n) ↪ ℕ) (w : Word) (source : HistoryCNF.parse w=some (G.relabel f)) :
    (prepare w).value=.refuted ∧ (prepare w).work≤budget w.length ∧ read w=none ∧
      ∃p,SpectralRawFormula.parse w=some p ∧ ClauseFrontierForest.minimum p.formula=0 ∧
      (ClauseFrontierForest.plan p.formula).certified=false ∧
      ClauseFrontierForest.solve p.formula=(ClauseFrontierAffine.projected p.formula).result ∧
      (ClauseFrontierAffine.projected p.formula).tested=2^(n+5) := by
  let p := SpectralRawFormula.pack (G.relabel f)
  have parsed : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,p,source]
  obtain ⟨e,ren,_⟩:=ClauseOccurrenceQuotient.packing_names G
    (((ClauseFrontierForestCycle.control n).perm ord).used) f
  have packed : LocalConflict p.formula := ren ▸ ((cycle_conflict n 0).perm ord).rename e.toEmbedding
  have stop : (prepare w).value=.refuted := by
    rw [prepare_value,parsed]; simp [(precheck_iff _).mpr packed]
  obtain ⟨p',raw,zero,uncert,fallback,_,count,_,_⟩:=
    ClauseFrontierForestCycle.raw_presented n G ord f w source
  exact ⟨stop,prepare_work _,by simp [read,stop],p',raw,zero,uncert,fallback,count⟩

theorem early (n : ℕ) : (prepare (ClauseFrontierForestCycle.file n)).value=.refuted :=
  (same_word n _ (.refl _) ⟨Fin.val,Fin.val_injective⟩ _ (HistoryCNF.parse_serialize _)).1

/-- Eventually the old check count alone exceeds even the entire charged
word-operation budget of the new run on the very same binary files. -/
theorem cheaper : ∃N : ℕ,∀n≥N,let w:=ClauseFrontierForestCycle.file n
    (prepare w).value=.refuted ∧ ∃p,SpectralRawFormula.parse w=some p ∧
      (prepare w).work<(ClauseFrontierAffine.projected p.formula).tested := by
  obtain ⟨N,large⟩:=ClauseFrontierForestCycle.raw_growth 557 3
  refine ⟨N,?_⟩
  intro n hn
  let w:=ClauseFrontierForestCycle.file n
  obtain ⟨p,raw,checks⟩:=large n hn
  refine ⟨early n,p,raw,(prepare_work w).trans_lt (lt_of_le_of_lt ?_ checks)⟩
  change 35*(w.length+1)^3+520*(w.length+1)^2+2≤557*(w.length+1)^3
  nlinarith only [Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]

end PhysicalPnp.ClauseFrontierForestCycleReader
