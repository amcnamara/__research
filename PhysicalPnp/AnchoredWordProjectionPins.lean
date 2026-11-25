import PhysicalPnp.AnchoredWordProjectionGrid
import PhysicalPnp.ClausePairBlindRestrictionRaw

/-! A front end can condition on two positive unit clauses actually present
in the original file. If the tail consists of negative clauses, one sparse
sweep leaves only explicit contradictions. Three amplitudes suffice on
both decisions. -/
namespace PhysicalPnp.AnchoredWordProjection.Pins

open Std.Sat (CNF)
open AnchoredWord (Ban Valid)
open AnchoredWordCNF (Loaded collect)
open ClausePairBlindRestriction (restrict eval_restrict)
open Set

def attach (u v : α) (F : CNF α) : CNF α := [(u,true)] :: [(v,true)] :: F

def twice [DecidableEq α] (F : CNF α) (u v : α) := restrict (restrict F u true) v true

def condition : CNF ℕ → CNF ℕ
  | [(u,true)] :: [(v,true)] :: F => twice F u v
  | F => F

theorem attach_eval (u v : α) (F : CNF α) (x : α → Bool) :
    (attach u v F).eval x=true ↔ x u=true ∧ x v=true ∧ F.eval x=true := by
  simp [attach,CNF.Clause.eval]

theorem twice_equisat [DecidableEq α] (F : CNF α) (u v : α) :
    (∃ x,(attach u v F).eval x=true) ↔ ∃ x,(twice F u v).eval x=true := by
  simp only [attach_eval,twice,eval_restrict]
  constructor
  · rintro ⟨x,hu,hv,h⟩; refine ⟨x,?_⟩
    have ev : Function.update x v true=x := Function.update_eq_self_iff.mpr hv.symm
    have eu : Function.update x u true=x := Function.update_eq_self_iff.mpr hu.symm
    rwa [ev,eu]
  · rintro ⟨x,h⟩; refine ⟨_,by simp,?_,h⟩
    by_cases eq : v=u
    · subst v; simp
    · rw [Function.update_of_ne eq,Function.update_self]

theorem condition_equisat (F : CNF ℕ) :
    (∃ x,F.eval x=true) ↔ ∃ x,(condition F).eval x=true := by
  unfold condition; split
  · exact twice_equisat ..
  · rfl

theorem negative_restrict (F : CNF ℕ) (u : ℕ) (neg : Unate (fun _=>false) F) :
    Unate (fun _=>false) (restrict F u true) := by
  intro c hc l hl
  obtain ⟨old,mem,hit⟩:=List.mem_filterMap.mp hc
  unfold ClausePairBlindRestriction.row at hit
  split at hit
  · contradiction
  · cases hit; exact neg old mem l (List.mem_filter.mp hl).1

/-- The original word supplies both requested sites through its initial
unit clauses. Other input shapes proceed directly to the ordinary sweep. -/
def load (h : ℕ) (w : Word) := (HistoryCNF.parse w).bind fun F => numeric h (condition F)

private theorem numeric_iff (h : ℕ) (F : CNF ℕ) (n : ℕ) (rs : List Ban)
    (out : numeric h F=some ⟨n,rs⟩) : (∃x,F.eval x=true) ↔ ∃z : Word,z.length=n ∧ Valid rs z := by
  let p := SpectralRawFormula.pack F
  let R := (ClauseSparseEliminate.prepare p.formula).residual
  cases cv : collect h R with
  | none=>change (collect h R).map (Sigma.mk p.names.length)=some (⟨n,rs⟩ : Loaded) at out; simp [cv] at out
  | some ys=>
    have eq : (⟨p.names.length,ys⟩ : Loaded)=⟨n,rs⟩ := by
      change (collect h R).map (Sigma.mk p.names.length)=some (⟨n,rs⟩ : Loaded) at out; simpa [cv] using out
    cases eq
    have id : AnchoredWordCNF.compile h 1 R=collect h R := by
      change collect h (R.relabel id)=_; simp
    exact (SpectralRawFormula.sat_iff F).trans ((ClauseSparseEliminate.sweep_equisat (List.finRange _)
      p.formula).trans (AnchoredWordCNF.file_model h 1 R rs (id.trans cv)))

theorem raw_iff (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (out : load h w=some ⟨n,rs⟩) :
    HistoryCNF.BinarySAT w ↔ ∃z : Word,z.length=n ∧ Valid rs z := by
  cases p:HistoryCNF.parse w with
  | none=>simp [load,p] at out
  | some F=>
    have hit : numeric h (condition F)=some ⟨n,rs⟩ := by simpa [load,p] using out
    simpa [HistoryCNF.BinarySAT,p] using (condition_equisat F).trans (numeric_iff h _ _ _ hit)

private theorem impossible (rs : List Ban) (empty : emptyBan ∈ rs) (x : Word) : ¬Valid rs x :=
  fun good=>good emptyBan empty (by simp [emptyBan,AnchoredWord.Fits])

/-- A syntactically empty ban rejects every word and has a constant positive
mesh. Otherwise use the computed suffix-state mesh. -/
def samples (rs : List Ban) (n : ℕ) : List ℤ :=
  if emptyBan∈rs then [2,2,2] else AnchoredWord.samples rs n

noncomputable def field (rs : List Ban) (n : ℕ) (x : ℝ) : ℝ :=
  if emptyBan∈rs then 2 else AnchoredWord.field rs n x

def amplitudes (h : ℕ) (w : Word) := (load h w).map fun ⟨n,rs⟩ => samples rs n

theorem mesh (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban) (out : load h w=some ⟨n,rs⟩)
    (g : ℝ → ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀ x ∈ Icc (0 : ℝ) 1, |g x-field rs n x| ≤ 1) :
    (∃ x ∈ Icc (0 : ℝ) 1, g x=0) ↔ HistoryCNF.BinarySAT w := by
  rw [raw_iff h w n rs out]
  by_cases empty : emptyBan∈rs
  · constructor
    · rintro ⟨x,hx,zero⟩; have bound:=close x hx; norm_num [field,empty,zero] at bound
    · rintro ⟨v,_,ok⟩; exact (impossible rs empty v ok).elim
  · exact AnchoredWord.robust rs n g cont (by simpa [field,empty] using close)

/-- A pair of positive pins followed by arbitrary negative clauses always
compiles. Its three-sample waveform is determined by the actual residual. -/
theorem negative_load (h : ℕ) (w : Word) (u v : ℕ) (F : CNF ℕ)
    (got : HistoryCNF.parse w=some (attach u v F)) (neg : Unate (fun _=>false) F) :
    ∃ n t, load h w=some ⟨n,List.replicate t emptyBan⟩ := by
  let R := twice F u v
  have signed : Unate (fun _=>false) R := negative_restrict _ v (negative_restrict F u neg)
  exact ⟨_,_,by simpa [load,got,condition,attach,R,twice] using numeric_unate h R _ signed⟩

theorem negative_amplitudes (h : ℕ) (w : Word) (u v : ℕ) (F : CNF ℕ)
    (got : HistoryCNF.parse w=some (attach u v F)) (neg : Unate (fun _=>false) F) :
    (HistoryCNF.BinarySAT w ∧ amplitudes h w=some [2,-2,2]) ∨
    (¬HistoryCNF.BinarySAT w ∧ amplitudes h w=some [2,2,2]) := by
  obtain ⟨n,t,out⟩:=negative_load h w u v F got neg
  cases t with
  | zero=>
    left; constructor
    · apply (raw_iff h w n _ out).mpr;exact ⟨List.replicate n false,by simp,by simp [Valid]⟩
    · simp [amplitudes,out,samples,three_samples]
  | succ t=>
    have empty : emptyBan∈List.replicate (t+1) emptyBan := List.mem_replicate.mpr ⟨by omega,rfl⟩
    right; constructor
    · rintro sat;obtain ⟨x,_,ok⟩:=(raw_iff h w n _ out).mp sat;exact impossible _ empty x ok
    · simp [amplitudes,out,samples,empty]

/-- The two eager unit substitutions cost at most this many indexed
operations on their tail, using the existing per-literal restriction meter. -/
theorem two_pin_work (F : CNF ℕ) (u v : ℕ) :
    (ClausePairBlindRestriction.report F u true).work +
    (ClausePairBlindRestriction.report (ClausePairBlindRestriction.report F u true).value v true).work
      ≤ 8*LocalCNF.records F+2 := by
  rw [ClausePairBlindRestriction.report_value]
  have one:=ClausePairBlindRestriction.report_work F u true
  have two:=ClausePairBlindRestriction.report_work (restrict F u true) v true
  have shrink:=ClausePairBlindRestriction.record_bound F u true
  omega

end PhysicalPnp.AnchoredWordProjection.Pins
