import PhysicalPnp.ClauseDecisionMassRaw
import PhysicalPnp.ClauseFrontierSemanticDecision
import PhysicalPnp.SpectralRawCount

/-! Strict majority of satisfying assignments on an always-satisfiable
public family. The raw encoder performing the reduction runs on an ordinary
single-head machine, and the count is taken on the parser's actual variables. -/

namespace PhysicalPnp.ClauseDecisionMass.Threshold

open Std.Sat (CNF)
open RobustWitness (Formula load)
open ClauseSpectralCompleteness (modelCount)
open SpectralRawFormula (pack extend restrict)
open ClauseFrontierSemantic (board output)

theorem majority (F : Formula n) (i : Fin n)
    (high : ∀ a : Fin n→Bool,a i=true → F.eval a=true) :
    2^n<2*modelCount F ↔ ∃a,a i=false ∧ F.eval a=true := by
  let on : Finset (Fin n→Bool):=Finset.univ.filter (fun a=>a i=true)
  let off : Finset (Fin n→Bool):=Finset.univ.filter (fun a=>a i=false)
  let accepted : Finset (Fin n→Bool):=Finset.univ.filter (fun a=>F.eval a=true)
  let flip (x : Fin n→Bool) := Function.update x i (!(x i))
  have twice : Function.Involutive flip := by
    intro x
    simp [flip,Function.update_idem]
  have balanced : on.card=off.card := Finset.card_bij (fun x _=>flip x)
    (by intro x h;simpa [on,off,flip] using h) (fun _ _ _ _ eq=>twice.injective eq)
    (by intro y h;exact ⟨flip y,by simpa [on,off,flip] using h,twice y⟩)
  have total : on.card+off.card=2^n := by
    simpa [on,off] using Finset.filter_card_add_filter_neg_card_eq_card
      (s:=Finset.univ) (fun x : Fin n→Bool=>x i=true)
  have incl : on⊆accepted := fun x h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,high x (Finset.mem_filter.mp h).2⟩
  change 2^n<2*accepted.card ↔ _
  constructor
  · intro surplus
    by_contra! no
    have sub : accepted⊆on := by
      intro x h
      have hit:=(Finset.mem_filter.mp h).2
      cases hb:x i with
      | true => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
      | false => exact (no x hb hit).elim
    have bound:=Finset.card_le_card sub
    omega
  · rintro ⟨x,zero,ok⟩
    have missing : x∉on := by simp [on,zero]
    have inc : insert x on⊆accepted := Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩) incl
    have extra:=Finset.card_le_card inc
    rw [Finset.card_insert_of_not_mem missing] at extra
    omega

def Above (w : Word) : Prop := 2^(load w).names < 2*modelCount (load w).source

private theorem zero_present (R : BinarySATRaw.Formula) : 0∈(pack (board R)).names :=
  SpectralRawFormula.member (board R) [(2,false),(0,true)] (0,true) (List.mem_cons_self) (by decide)

def bypass (R : BinarySATRaw.Formula) : Fin (pack (board R)).names.length :=
  ⟨_,List.idxOf_lt_length_iff.mpr (zero_present R)⟩

theorem bypass_name (R : BinarySATRaw.Formula) : (pack (board R)).names.get (bypass R)=0 :=
  List.idxOf_get _

private theorem evaluate (R : BinarySATRaw.Formula) (a : ℕ→Bool) :
    (board R).eval a=(a 0 || (!(a ClauseFrontierSemantic.tag) &&
      (BinarySATRaw.meaning R).eval (TotalWitnessBit.Guard.old a))) := by
  simpa only [ClauseFrontierSemantic.branch,Function.update_eq_self] using
    ClauseFrontierSemantic.branches R (a ClauseFrontierSemantic.tag) a

private theorem packed_bit (R : BinarySATRaw.Formula) (x : Fin (pack (board R)).names.length→Bool) :
    extend (pack (board R)) x 0=x (bypass R) := by
  have eq:=congrFun (SpectralRawFormula.restrict_extend (board R) x) (bypass R)
  simpa only [restrict,Function.comp_apply,bypass_name] using eq

theorem above_output (R : BinarySATRaw.Formula) :
    Above (output R) ↔ ∃v,(BinarySATRaw.meaning R).eval v=true := by
  let p:=pack (board R)
  have loaded : load (output R)=⟨p.names.length,p.formula⟩ := by
    simp [load,RobustWitness.boardOf,SpectralRawFormula.parse,ClauseFrontierSemantic.parse_output,p]
  unfold Above
  rw [loaded]
  change 2^p.names.length<2*modelCount p.formula ↔ _
  have top : ∀a : Fin p.names.length→Bool,a (bypass R)=true → p.formula.eval a=true := by
    intro a hit
    apply (SpectralRawCount.model_test (board R) _).mp
    simp [evaluate,packed_bit,hit]
  rw [majority p.formula (bypass R) top]
  constructor
  · rintro ⟨a,off,hit⟩
    have accepted:=(SpectralRawCount.model_test (board R) a).mpr hit
    rw [evaluate,packed_bit,off,Bool.false_or,Bool.and_eq_true] at accepted
    exact ⟨_,accepted.2⟩
  · intro sat
    obtain ⟨a,h,low⟩:=(ClauseFrontierSemantic.separating_iff R).mpr sat
    let y:=Function.update a ClauseFrontierSemantic.tag false
    refine ⟨restrict p y,?_,?_⟩
    · change y ((pack (board R)).names.get (bypass R))=false
      rw [bypass_name,show y 0=a 0 by exact Function.update_of_ne (by decide) _ _]
      simpa [ClauseFrontierSemantic.branches] using low
    · exact (CNF.eval_relabel p.names.get y p.formula).symm.trans
        ((congrArg (CNF.eval y) (SpectralRawFormula.restore (board R))).trans h)

theorem always_live (x : Word) : HistoryCNF.BinarySAT (ClauseFrontierSemantic.reduce x) := by
  obtain ⟨R,eq,_⟩:=ClauseFrontierSemantic.image x
  rw [eq]
  exact ⟨board R,ClauseFrontierSemantic.parse_output R,fun _=>true,by simp [evaluate]⟩

theorem native_reduction (x : Word) : Above (ClauseFrontierSemantic.reduce x) ↔ HistoryCNF.BinarySAT x := by
  obtain ⟨R,eq,sat⟩:=ClauseFrontierSemantic.image x
  rw [eq,above_output,sat]

/-- Only this particular always-live family is promised to the reader. -/
def Correct (Q : Language) := ∀R,Q (output R)=true ↔ Above (output R)

theorem reader_iff : (∃ Q : Language, InP Q ∧ Correct Q) ↔ PEqualsNP := by
  constructor
  · rintro ⟨Q,poly,reads⟩
    have compare : Q ∘ ClauseFrontierSemantic.reduce=HistoryCNF.binarySATLanguage := by
      funext x
      obtain ⟨R,eq,sat⟩:=ClauseFrontierSemantic.image x
      apply Bool.eq_iff_iff.mpr
      rw [Function.comp_apply,eq,reads,above_output,HistoryCNF.binarySATLanguage_correct,sat]
    exact HistoryWriter.Reduction.raw_sat_iff.mp (compare ▸
      MachineReduction.pullback ClauseFrontierSemantic.reduce ClauseFrontierSemantic.Native.writes_reduce poly)
  · intro h
    obtain ⟨Q,poly,correct⟩:=ClauseFrontierSemantic.p_iff.mpr h
    refine ⟨OptimalCertificates.complement Q,OptimalCertificates.p_complement poly,?_⟩
    intro R
    have eq:=(correct R).trans (ClauseFrontierSemantic.future_eq_iff R)
    rw [above_output]
    change (!(Q (output R)))=true ↔ _
    cases bit:Q (output R) <;> simp_all

end PhysicalPnp.ClauseDecisionMass.Threshold
