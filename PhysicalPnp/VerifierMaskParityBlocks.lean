import PhysicalPnp.VerifierMaskRigidityUnion
import PhysicalPnp.VerifierMaskParityRepair
import PhysicalPnp.VerifierMaskPropagation

/-! Independent positive double occurrences. The public model is unique on
the occurring names, but each of its two-occurrence clauses admits three
distinct nonempty choices of sign positions on the physical witness tape. -/
namespace PhysicalPnp.VerifierMaskParityBlocks

open Std.Sat
open BinarySATRaw (meaning)
open VerifierMaskPropagation (residual)
open VerifierMaskParityRepair (OddRows)

def row (i : ℕ) : CNF.Clause ℕ := [(i,true),(i,true)]
def blocks (indices : List ℕ) : CNF ℕ := indices.map row
def formula (m : ℕ) := blocks (List.range m)
def raw (m : ℕ) : BinarySATRaw.Formula :=
  (List.range m).map (fun i=>[(i.bits,true),(i.bits,true)])
def file (m : ℕ) := BinarySATRaw.code (raw m)

private theorem numeral (i : ℕ) : i.bits.foldr Nat.bit 0=i := by
  induction i using Nat.binaryRec' with
  | z=>simp
  | f b n h ih=>simp [Nat.bits_append_bit n b h,ih]

theorem meaning_raw (m : ℕ) : meaning (raw m)=formula m := by
  simp [raw,formula,blocks,row,meaning,BinarySATRaw.value,List.map_map,Function.comp_def,numeral]

theorem parse (m : ℕ) : HistoryCNF.parse (file m)=some (formula m) :=
  (BinarySATRaw.parse_code _).trans (congrArg some (meaning_raw m))

@[simp] theorem rows (m : ℕ) : (formula m).length=m := by simp [formula,blocks]

theorem models_iff (m : ℕ) (a : ℕ→Bool) : (formula m).eval a=true ↔ ∀i<m,a i=true := by
  simp [formula,blocks,row,CNF.eval,CNF.Clause.eval,List.all_eq_true]

theorem unique_on_names (m : ℕ) (a b : ℕ→Bool) (ha : (formula m).eval a=true) (hb : (formula m).eval b=true) :
    ∀i<m,a i=b i := fun i hi=>((models_iff m a).mp ha i hi).trans ((models_iff m b).mp hb i hi).symm

theorem satisfies (m : ℕ) : (formula m).eval (fun _=>true)=true := (models_iff ..).mpr (fun _ _=>rfl)

theorem every_count (m : ℕ) (a : ℕ→Bool) (h : (formula m).eval a=true)
    (c : CNF.Clause ℕ) (member : c∈formula m) : c.countP (fun l=>a l.1 == l.2)=2 := by
  obtain ⟨i,mem,rfl⟩:=List.mem_map.mp member
  have yes:=(models_iff m a).mp h i (List.mem_range.mp mem)
  simp [row,yes]

theorem even_row (i : ℕ) (a : ℕ→Bool) : Even ((row i).countP (fun l=>a l.1 == l.2)) := by
  cases h : a i <;> simp [row,h]

theorem even_rows (m : ℕ) (a : ℕ→Bool) :
    (formula m).countP (fun c=>decide (Even (c.countP (fun l=>a l.1 == l.2))))=m := by
  have all (is : List ℕ) : (blocks is).countP (fun c=>decide (Even (c.countP (fun l=>a l.1 == l.2))))=is.length := by
    induction is with
    | nil=>rfl
    | cons i is ih=>change (row i::blocks is).countP _=_; simp [List.countP_cons,even_row,ih]
  simpa [formula] using all (List.range m)

theorem residual_true (is : List ℕ) (i : ℕ) :
    residual (blocks is) (i,true)=blocks (is.filter (· != i)) := by
  induction is with
  | nil=>rfl
  | cons j js ih=>
    change residual (row j::blocks js) (i,true)=_
    by_cases eq:j=i
    · subst j
      simpa [VerifierMaskPropagation.residual,blocks,row,List.filter_cons] using ih
    · simp [VerifierMaskPropagation.residual,blocks,row,List.filter_cons,eq,Ne.symm eq] at ih ⊢
      exact ih

theorem residual_false (is : List ℕ) (i : ℕ) :
    residual (blocks is) (i,false)=is.map (fun j=>if j=i then [] else row j) := by
  induction is with
  | nil=>rfl
  | cons j js ih=>
    change residual (row j::blocks js) (i,false)=_
    by_cases eq:j=i
    · subst j
      simpa [VerifierMaskPropagation.residual,blocks,row,List.filter_cons] using ih
    · simp [VerifierMaskPropagation.residual,blocks,row,List.filter_cons,eq,Ne.symm eq] at ih ⊢
      exact ih

/-- Retain any untouched block through arbitrarily interleaved positive and
negative pins, even if other rows become empty. -/
private theorem keep_row (F : CNF ℕ) (i : ℕ) (l : Literal ℕ) (away : l.1≠i) (mem : row i∈F) :
    row i∈residual F l := by
  rcases l with ⟨j,b⟩
  change j≠i at away
  apply List.mem_map.mpr
  refine ⟨row i,List.mem_filter.mpr ⟨mem,?_⟩,?_⟩ <;> simp [row,away,Ne.symm away]

def residuals (pins : List (Literal ℕ)) (F : CNF ℕ) := pins.foldl residual F

theorem untouched (pins : List (Literal ℕ)) (F : CNF ℕ) (i : ℕ)
    (fresh : i∉pins.map Prod.fst) (mem : row i∈F) : row i∈residuals pins F := by
  induction pins generalizing F with
  | nil=>exact mem
  | cons p ps ih=>
    have ne : p.1≠i := by intro eq; exact fresh (by simp [eq])
    exact ih (residual F p) (fun h=>fresh (by simp [h])) (keep_row F i p ne mem)

/-- A residual with all rows odd requires a decision on every original name. -/
theorem pins_needed (m : ℕ) (pins : List (Literal ℕ)) (a : ℕ→Bool)
    (odd : OddRows (residuals pins (formula m)) a) : m≤pins.length := by
  have cover : Finset.range m ⊆ (pins.map Prod.fst).toFinset := by
    intro i hi
    by_contra h
    have atRow : row i∈formula m := List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩
    have remains:=untouched pins (formula m) i (by simpa using h) atRow
    exact (Nat.not_even_iff_odd.mpr (odd _ remains)) (even_row i a)
  simpa using ((Finset.card_le_card cover).trans (List.toFinset_card_le (pins.map Prod.fst)))

theorem mem_names (m i : ℕ) : i∈SpectralRawFormula.names (formula m) ↔ i<m := by
  simp [SpectralRawFormula.names,SpectralRawFormula.occurrences,formula,blocks,row,List.mem_flatMap]

open VerifierMaskRigidity (full full_ext mem_fixed accepts_iff_fixed fixedMasks fixed_accepted fixed_count truth)

/-- Every compatible mask already belongs to the all-true model. -/
theorem candidates_fixed (m : ℕ) :
    (VerifierMaskSlots.candidates (file m)).toFinset=fixedMasks (raw m) (fun _=>true) := by
  ext w
  rw [List.mem_toFinset,VerifierMaskSlots.mem_iff]
  refine ⟨fun hit=>?_,fixed_accepted (raw m) _ w⟩
  obtain ⟨a,sat,member⟩:=(accepts_iff_fixed (raw m) w).mp hit
  obtain ⟨flags,good,marked⟩:=(mem_fixed _ _ _).mp member
  have eq : full (raw m) a=full (raw m) (fun _=>true) := by
    apply (full_ext ..).mpr
    rw [meaning_raw] at sat ⊢
    intro i hi
    exact (models_iff m a).mp sat i ((mem_names m i).mp hi)
  apply (mem_fixed ..).mpr
  exact ⟨flags,⟨good.1,fun j i sel=>by rw [←eq]; exact good.2 j i sel⟩,marked⟩

/-- Distinct full binary witness tapes, with every framing and sign position
included. Each pair allows selecting the left, the right, or both occurrences. -/
theorem fiber_card (m : ℕ) : Nat.card (VerifierProjectionLine.Fiber (file m) true)=3^m := by
  rw [VerifierMaskEntropy.card_fiber,←List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _),
    candidates_fixed,fixed_count,meaning_raw]
  have products (is : List ℕ) : ((blocks is).map (fun c=>2^c.countP (truth (fun _=>true))-1)).prod=3^is.length := by
    induction is with
    | nil=>rfl
    | cons i is ih=>
      change (2^(row i).countP (truth (fun _=>true))-1) *
        ((blocks is).map (fun c=>2^c.countP (truth (fun _=>true))-1)).prod=3^(is.length+1)
      have three : 2^(row i).countP (truth (fun _=>true))-1=3 := rfl
      rw [three,ih,pow_succ,Nat.mul_comm]
  simpa [formula] using products (List.range m)

theorem candidate_count (m : ℕ) : (VerifierMaskSlots.candidates (file m)).length=3^m :=
  (VerifierMaskEntropy.card_fiber (file m)).symm.trans (fiber_card m)

private theorem clear (is : List ℕ) (nodup : is.Nodup) :
    residuals (is.map (fun i=>(i,true))) (blocks is)=[] := by
  induction is with
  | nil=>rfl
  | cons i is ih=>
    have parts:=List.nodup_cons.mp nodup
    change residuals _ (VerifierMaskPropagation.residual (blocks (i::is)) (i,true))=[]
    rw [residual_true]
    have rest : is.filter (· != i)=is := List.filter_eq_self.mpr (fun j hj=>by
      have ne : j≠i := fun eq=>parts.1 (eq ▸ hj)
      simp [ne])
    simpa [List.filter_cons,rest] using ih parts.2

/-- The lower bound on residual decisions is attained by pinning each occurring
name once to its satisfying value. -/
theorem pins_suffice (m : ℕ) :
    ∃pins : List (Literal ℕ), pins.length=m ∧ residuals pins (formula m)=[] := by
  exact ⟨(List.range m).map (fun i=>(i,true)),by simp,clear _ List.nodup_range⟩

end PhysicalPnp.VerifierMaskParityBlocks
