import PhysicalPnp.ClauseThermalPinSharp
import PhysicalPnp.ClauseRegularPadShape
import Mathlib.Data.Finset.Sort

/-! Hide one parity requirement on an arbitrary unordered triple of host
names. The common nine-site padding makes every physical site occur.
All programs have the same number of clauses and sites. The detector
reports a conditional mean energy and may pin auxiliary sites too. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (parityFile rates observed)
open ClauseProductMean (clause mean)
open ClauseLinearProbe (Proper)

abbrev Triple (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard 3)

theorem count (n : ℕ) : Fintype.card (Triple n)=n.choose 3 := by
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

def host (T : Triple n) : Fin 3 ↪ Fin n :=
  (T.val.orderEmbOfFin (Finset.mem_powersetCard_univ.mp T.property)).toEmbedding

def port (T : Triple n) := (host T).trans (ClauseRegularPad.data n)
def ports (T : Triple n) := T.val.map (ClauseRegularPad.data n)
def core (T : Triple n) (yes : Bool) := (parityFile yes).relabel (host T)
def form (T : Triple n) (yes : Bool) := ClauseRegularPad.formula (core T yes)
def file (T : Triple n) (yes : Bool) := HistoryCNF.serialize (form T yes)
def common (n : ℕ) : Formula (ClauseRegularPad.sites n) := (List.finRange n).flatMap ClauseRegularPad.mounted

theorem ports_card (T : Triple n) : (ports T).card=3 := (Finset.card_map _).trans (Finset.mem_powersetCard_univ.mp T.property)
theorem ports_injective : Function.Injective (ports (n:=n)) :=
  fun _ _ eq=>Subtype.ext (Finset.map_injective (ClauseRegularPad.data n) eq)

theorem port_mem (T : Triple n) (i : Fin 3) : port T i∈ports T :=
  Finset.mem_map.mpr ⟨host T i,T.val.orderEmbOfFin_mem _ i,rfl⟩

private theorem port_range (T : Triple n) {j : Fin (ClauseRegularPad.sites n)} (hj : j∈ports T) :
    ∃i,port T i=j := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hj
  let e := T.val.orderIsoOfFin (Finset.mem_powersetCard_univ.mp T.property)
  obtain ⟨i,eq⟩ := e.surjective (⟨u,hu⟩ : T.val)
  exact ⟨i,congrArg (ClauseRegularPad.data n) (congrArg Subtype.val eq)⟩

theorem exposed (T : Triple n) (yes : Bool) : form T yes=(parityFile yes).relabel (port T)++common n := by
  change ((parityFile yes).relabel (host T)).relabel (ClauseRegularPad.data n)++_=_
  rw [CNF.relabel_relabel]
  rfl

theorem file_sat (T : Triple n) (yes : Bool) : HistoryCNF.BinarySAT (file T yes) ↔ yes=true := by
  rw [file,HistoryCNF.serialize_sat_iff,form,ClauseRegularPad.model_iff,←ClauseThermalPinTomography.file_sat yes,
    HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y∘host T,(CNF.eval_relabel ..).symm.trans h⟩
  · rintro ⟨x,h⟩
    let y := Function.extend (host T) x (fun _=>false)
    have back : y∘host T=x := funext ((host T).injective.extend_apply x (fun _=>false))
    exact ⟨y,(CNF.eval_relabel ..).trans (back ▸ h)⟩

private theorem proper_map (F : Formula n) (proper : Proper F) (e : Fin n ↪ Fin d) : Proper (F.relabel e) := by
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  have names : ClauseLinearProbe.names (r.relabel e)=(ClauseLinearProbe.names r).map e := by
    simp [ClauseLinearProbe.names,CNF.Clause.relabel,List.map_map,Function.comp_def]
  exact ⟨names ▸ (proper r hr).1.map e.injective,(List.length_map ..).trans (proper r hr).2⟩

theorem shape (T : Triple n) (yes : Bool) : Proper (form T yes) :=
  ClauseRegularPad.proper _ (proper_map _ (ClauseThermalPinTomography.control_shape yes) _)

theorem resources (T : Triple n) (yes : Bool) : (form T yes).length=8+12*n := by
  rw [form,ClauseRegularPad.clause_count]
  have small : (parityFile yes).length=8 := by cases yes <;> decide +kernel
  simp [core,CNF.relabel,small]

private theorem mean_rename (F : Formula n) (proper : Proper F) (e : Fin n ↪ Fin d) (p : Fin d→ℚ) :
    mean (F.relabel e) p=mean F (p ∘ e) := by
  have sh := proper_map F proper e
  have row (c : CNF.Clause (Fin n)) (hc : c∈F) : clause (c.relabel e) p=clause c (p ∘ e) := by
    rw [ClauseProductMean.clause_distinct _ _ (sh _ (List.mem_map_of_mem (f:=CNF.Clause.relabel e) hc)).1,
      ClauseProductMean.clause_distinct _ _ (proper c hc).1]
    simp [CNF.Clause.relabel,List.map_map,Function.comp_def]
  change (((F.map (CNF.Clause.relabel e)).map _).sum)=_
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left row)

def selected (T : Triple n) (s : Finset (Fin (ClauseRegularPad.sites n))) :=
  Finset.univ.filter (fun j=>port T j∈s)

theorem response (T : Triple n) (yes : Bool) (s : Finset (Fin (ClauseRegularPad.sites n))) (a) :
    observed (form T yes) s a=observed (parityFile yes) (selected T s) (a∘port T)+observed (common n) s a := by
  rw [exposed]
  have add (F G : Formula (ClauseRegularPad.sites n)) : mean (F++G) (rates s a)=mean F (rates s a)+mean G (rates s a) := by simp [mean]
  have same : rates s a∘port T=rates (selected T s) (a∘port T) := by funext j; simp [rates,selected]
  change mean _ _=mean _ _+mean _ _
  rw [add,mean_rename _ (ClauseThermalPinTomography.control_shape yes),same]

def baseline (s : Finset (Fin (ClauseRegularPad.sites n))) (a) := 1+observed (common n) s a

theorem no_read (T : Triple n) (s : Finset (Fin (ClauseRegularPad.sites n))) (a) :
    observed (form T false) s a=baseline s a := by
  have every : ∀(t : Finset (Fin 3)) (x : Fin 3→Bool),observed (parityFile false) t x=1 := by decide +kernel
  rw [response,every]
  rfl

theorem yes_read_of_missing (T : Triple n) (s : Finset (Fin (ClauseRegularPad.sites n))) (a)
    (miss : ¬ports T⊆s) : observed (form T true) s a=baseline s a := by
  have small : (selected T s).card≤2 := by
    have ne : selected T s≠Finset.univ := by
      intro eq
      apply miss
      intro j hj
      obtain ⟨i,rfl⟩ := port_range T hj
      have hi : i∈selected T s := eq ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have cap := (Finset.card_lt_iff_ne_univ _).mpr ne
    simp only [Fintype.card_fin] at cap
    omega
  rw [response,ClauseThermalPinTomography.two_pins true _ _ small]
  rfl

theorem yes_read_at (T : Triple n) :
    observed (form T true) (ports T) (fun _=>false)=baseline (ports T) (fun _=>false)+1 := by
  have all_ : selected T (ports T)=Finset.univ := Finset.filter_true_of_mem (fun j _=>port_mem T j)
  have value : observed (parityFile true) Finset.univ (fun _=>false)=2 := by decide +kernel
  rw [response,all_]
  change observed (parityFile true) Finset.univ (fun _=>false)+_ = _
  rw [value,baseline]
  ring

end PhysicalPnp.ClauseThermalHiddenTriple
