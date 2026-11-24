import PhysicalPnp.ClauseFrontierSetup
import PhysicalPnp.ClauseFrontierAffineRaw

/-! A raw binary-word parser, numeric name packer, table extractor and
projected solver. The output retains the dense assignment and the mapping
back to names. Costs count the repository's indexed list/word operations.
-/
namespace PhysicalPnp.ClauseFrontierSetup

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open SpectralRawSearch (Result)
open ClauseFrontierAffine (exposed)
open ClauseFrontierAffine.Work (budget)

def raw (w : Word) : Meter (Option Result) :=
  let file := ClauseLocalBlocks.parsePacked w
  match file.value with
  | none => ⟨none,file.work+2⟩
  | some p =>
    let fit := evaluate p.formula
    ⟨fit.value.result.map (fun v=>⟨p,v.get⟩), file.work+fit.work+4⟩

theorem raw_value (w : Word) : (raw w).value=ClauseFrontierAffine.witness w := by
  cases h : SpectralRawFormula.parse w with
  | none => simp [raw,ClauseLocalBlocks.parsePacked_value,h,ClauseFrontierAffine.witness]
  | some p =>
    cases e : (ClauseFrontierAffine.projected p.formula).result <;>
      simp [raw,ClauseLocalBlocks.parsePacked_value,h,ClauseFrontierAffine.witness,evaluate_value,e]

theorem raw_verdict (w : Word) : (raw w).value.isSome=true ↔ HistoryCNF.BinarySAT w := by
  rw [raw_value,ClauseFrontierAffine.witness_iff]

theorem raw_sound (w : Word) (r : Result) (found : (raw w).value=some r) :
    ∃F,HistoryCNF.parse w=some F ∧ F.eval r.raw=true :=
  ClauseFrontierAffine.witness_sound w r ((raw_value w).symm.trans found)

theorem malformed (w : Word) (bad : SpectralRawFormula.parse w=none) :
    (raw w).value=none ∧ (raw w).work≤35*(w.length+1)^3+2 := by
  simp only [raw,ClauseLocalBlocks.parsePacked_value,bad,true_and]
  exact Nat.add_le_add_right (ClauseLocalBlocks.parsePacked_work w) 2

private theorem sizes (w : Word) (p : SpectralRawFormula.Packed) (h : SpectralRawFormula.parse w=some p) :
    p.names.length≤w.length ∧ LocalCNF.records p.formula≤w.length := by
  have counts := SpectralRawFormula.parse_budget w p h
  have rec {α : Type} (F : CNF α) : LocalCNF.records F=F.length+(F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons c F ih =>
      change 1+c.length+LocalCNF.records F=(F.length+1)+(c.length+(F.map List.length).sum)
      omega
  rw [rec]
  omega

theorem quartic (L : ℕ) : allowance L L≤800000*(L+1)^4 := by
  unfold allowance perGroup scopeCost
  nlinarith only [Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]

/-- Uniform public setup bound, measured in original bits and including
the numeric parser even when raw names have redundant leading zeroes. -/
def publicCost (L : ℕ) := 35*(L+1)^3+800000*(L+1)^4+6

theorem raw_components (w : Word) (p : SpectralRawFormula.Packed) (h : SpectralRawFormula.parse w=some p) :
    (raw w).work≤publicCost w.length+(ClauseFrontierAffine.Work.evaluate p.formula).searchWork := by
  obtain ⟨n,r⟩ := sizes w p h
  have setup := (prepare_work p.formula).trans ((allowance_mono n r).trans (quartic w.length))
  have parser := ClauseLocalBlocks.parsePacked_work w
  simp only [raw,ClauseLocalBlocks.parsePacked_value,h,evaluate,prepare_value]
  unfold publicCost
  change _ ≤ _+(ClauseFrontierAffine.Work.search p.formula (ClauseFrontierAffine.constraints p.formula)
    (exposed p.formula)).searchWork
  omega

private theorem budget_mono {n N t T u U r R : ℕ} (s : n≤N) (e : t≤T) (f : u≤U) (g : r≤R) :
    budget n t u r≤budget N T U R := by
  unfold ClauseFrontierAffine.Work.budget ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  gcongr
  decide

/-- The sole exponential in the file-wide bound is the number of exposed
nonlinear coordinates. The setup term is valid for every width. -/
def totalCost (L u : ℕ) := publicCost L+budget L (8*L) u L

theorem raw_work (w : Word) (p : SpectralRawFormula.Packed) (h : SpectralRawFormula.parse w=some p) :
    (raw w).work≤totalCost w.length (exposed p.formula).length := by
  obtain ⟨n,r⟩ := sizes w p h
  have t := (ClauseFrontierAffine.constraints_size p.formula).trans
    (Nat.mul_le_mul_left 8 ((LocalCNF.counts_le_records p.formula).1.trans r))
  have q := (ClauseFrontierAffine.Work.search_budget p.formula (ClauseFrontierAffine.constraints p.formula) (exposed p.formula)).2.2
  apply (raw_components w p h).trans
  exact Nat.add_le_add_left (q.trans (budget_mono n t le_rfl r)) _

theorem mixed (n : ℕ) (ans : Bool) (f : Fin (ClauseFrontierAffine.Mixed.width n) ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some ((ClauseFrontierAffine.Mixed.formula n ans).relabel f)) :
    (raw w).work≤publicCost w.length+
      budget (ClauseFrontierAffine.Mixed.width n) (8*(4*(n+2)+10)) 4 (16*(n+2)+50) := by
  obtain ⟨p,h,_,_,_,work⟩ := ClauseFrontierAffine.Mixed.raw_budget n ans f w parsed
  exact (raw_components w p h).trans (Nat.add_le_add_left work _)

end PhysicalPnp.ClauseFrontierSetup
