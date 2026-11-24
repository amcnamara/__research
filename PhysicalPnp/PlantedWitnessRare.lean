import PhysicalPnp.PlantedWitness
import PhysicalPnp.FixedSearchDotWitnessFiles
import PhysicalPnp.FixedSearchControls

/-! An executable generator selects its raw file from a uniformly planted
assignment. One file accepts exactly the all-false assignment. The other
accepts every other assignment. Each valid file/witness pair is produced
once. The public catalogue's zero-time guess always returns the all-true
assignment when it passes the original formula. -/
namespace PhysicalPnp.PlantedWitness.Rare

open Std.Sat (CNF)
open FixedSearch (assignment)
open FixedSearch.ClockedDescription (decode code)
open QuantumRawParity (Bits)
open private directory from PhysicalPnp.FixedSearchDotWitnessFiles
open private row_coordinate from PhysicalPnp.FixedSearchPadded

def hasTrue (v : Bits d) := (List.ofFn v).any id
def body (d : ℕ) (many : Bool) : CNF (Fin d) :=
  if many then [List.ofFn (fun i : Fin d => (i,true))]
  else List.ofFn (fun i : Fin d => [(i,false)])
def formula (d : ℕ) (many : Bool) : CNF (Fin d) := body d many ++ FixedSearch.Positive.pad d
def raw (d : ℕ) (many : Bool) := HistoryCNF.serialize (formula d many)

theorem hasTrue_iff (v : Bits d) : hasTrue v=true ↔ ∃i,v i=true := by
  simp [hasTrue,List.any_eq_true,List.mem_ofFn]

theorem no_true_iff (v : Bits d) : hasTrue v=false ↔ ∀i,v i=false := by
  rw [Bool.eq_false_iff]
  change (¬hasTrue v=true) ↔ _
  rw [hasTrue_iff]; simp

theorem accepts (many : Bool) (v : Bits d) : (formula d many).eval v=true ↔ hasTrue v=many := by
  simp only [formula,CNF.eval_append,FixedSearch.Positive.pad_accepted,Bool.and_true]
  cases many
  · rw [no_true_iff]
    simp [body,CNF.eval,CNF.Clause.eval,List.all_eq_true,List.mem_ofFn]
  · simp [body,CNF.eval,CNF.Clause.eval,List.any_eq_true,List.mem_ofFn,hasTrue_iff]

theorem parsed (d : ℕ) (many : Bool) : SpectralRawFormula.parse (raw d many) =
    some ⟨List.range d,FixedSearch.Padded.dense (formula d many)⟩ := by
  rw [raw,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  apply congrArg some
  unfold SpectralRawFormula.pack
  dsimp only
  rw [show SpectralRawFormula.names ((formula d many).relabel Fin.val)=List.range d from directory _]
  apply congrArg (SpectralRawFormula.Packed.mk (List.range d))
  simp [FixedSearch.Padded.dense,CNF.relabel,List.map_map,Function.comp_def,row_coordinate]

theorem check_word (many : Bool) (v : Bits d) : check (raw d many) (List.ofFn v)=true ↔ hasTrue v=many := by
  rw [check,parsed]
  have eq : assignment (List.ofFn v) ∘ FixedSearch.Padded.coordinate = v := by
    funext i; simp [FixedSearch.Padded.coordinate,assignment,List.getElem?_ofFn,i.isLt]
  simp only [List.length_ofFn,List.length_range,decide_true,Bool.true_and,
    FixedSearch.Padded.dense,CNF.eval_relabel,eq,accepts]

def sampler (d : ℕ) : Generator (Bits d) where
  file v := raw d (hasTrue v)
  plant v := List.ofFn v
  checked v := (check_word (hasTrue v) v).mpr rfl

/-- Uniform seeds sample *all* valid public file/witness pairs exactly once.
Thus the bias in this example remains even when the producer adds no
spurious copies of a pair and omits no valid witness of either file. -/
theorem emits_iff (many : Bool) (w : Word) : check (raw d many) w=true ↔
    ∃! v : Bits d, (sampler d).file v=raw d many ∧ (sampler d).plant v=w := by
  constructor
  · intro valid
    obtain ⟨p,parse,length,_⟩ := (check_iff _ _).mp valid
    rw [parsed] at parse
    cases parse
    have len : w.length=d := by simpa using length
    let v : Bits d := assignment w
    have spelled : List.ofFn v = w := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro j _ hj
        simp [v,assignment,List.getElem?_eq_getElem hj]
    have kind := (check_word many v).mp (spelled.symm ▸ valid)
    refine ⟨v,⟨congrArg (raw d) kind,spelled⟩,?_⟩
    intro other h
    exact List.ofFn_injective (h.2.trans spelled.symm)
  · rintro ⟨v,⟨out,written⟩,_⟩
    rw [←out,←written]
    exact (sampler d).checked v

theorem spell_distinct (d : ℕ) : raw d false ≠ raw d true := by
  intro same
  let z : Bits d := fun _ => false
  have off : hasTrue z=false := by simp [hasTrue,z]
  have before := (check_word false z).mpr off
  rw [same] at before
  exact Bool.noConfusion (off.symm.trans ((check_word true z).mp before))

theorem selector_injective (d : ℕ) : Function.Injective (raw d) := by
  intro a b same
  cases a <;> cases b <;> first | rfl | exact (spell_distinct d same).elim | exact (spell_distinct d same.symm).elim

/-- A fixed, publicly specified clocked code succeeds exactly on the common
file. Both branches are positive whenever at least one variable is present. -/
theorem readout (n : ℕ) (many : Bool) :
    decode (code 0 0) (raw (n+1) many) =
      if many then some (List.replicate (n+1) true) else none := by
  rw [FixedSearch.ClockedDescription.read_code 0 0 le_rfl]
  change FixedSearch.trial (fun _ => false) (raw (n+1) many) = _
  rw [FixedSearch.trial,parsed]
  dsimp only [Option.bind]
  rw [FixedSearch.constant_choices]
  simp only [Bool.not_false, List.map_const',List.length_finRange,List.length_range]
  let all : Bits (n+1) := fun _ => true
  have atTrue : assignment (List.replicate (n+1) true) ∘ FixedSearch.Padded.coordinate = all := by
    funext i
    simp [all,assignment,FixedSearch.Padded.coordinate,List.getElem?_eq_getElem,i.isLt]
  have hs : hasTrue all=true := (hasTrue_iff all).mpr ⟨0,rfl⟩
  cases many <;> simp [FixedSearch.Padded.dense,CNF.eval_relabel,atTrue,accepts,hs]

theorem fail_iff (x : Bits (n+1)) :
    (decode (code 0 0) ((sampler (n+1)).file x)).isNone = true ↔ x=fun _ => false := by
  change (decode (code 0 0) (raw (n+1) (hasTrue x))).isNone = true ↔ _
  rw [readout]
  cases hs : hasTrue x
  · simp only [Bool.false_eq_true,if_false,Option.isNone_none,true_iff]
    funext i
    have no : ¬ ∃j,x j=true := by rw [←hasTrue_iff,hs]; decide
    exact Bool.eq_false_iff.mpr (fun hi => no ⟨i,hi⟩)
  · simp only [if_true,Option.isNone_some,Bool.false_eq_true,false_iff]
    rintro rfl
    have := (hasTrue_iff _).mp hs
    simp at this

theorem seed_counts (n : ℕ) :
    Fintype.card (Bits (n+1))=2^(n+1) ∧
    (FixedSearch.ClockedDescription.SharedTests.misses (sampler (n+1)).file (code 0 0)).card=1 := by
  refine ⟨by simp [Bits],?_⟩
  have eq : FixedSearch.ClockedDescription.SharedTests.misses (sampler (n+1)).file (code 0 0) =
      {fun _ => false} := by
    ext x
    simp only [FixedSearch.ClockedDescription.SharedTests.misses,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_singleton,fail_iff]
  rw [eq,Finset.card_singleton]

theorem public_files (n : ℕ) : files (sampler (n+1)) = {raw (n+1) false,raw (n+1) true} := by
  ext w
  simp only [files,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨v,rfl⟩
    change raw (n+1) (hasTrue v)=_ ∨ raw (n+1) (hasTrue v)=_
    cases hasTrue v <;> simp
  · rintro (rfl|rfl)
    · exact ⟨fun _ => false,by simp [sampler,hasTrue]⟩
    · exact ⟨fun _ => true,by simp [sampler,hasTrue]⟩

theorem distinct_counts (n : ℕ) :
    (files (sampler (n+1))).card=2 ∧ (failed (sampler (n+1)) (code 0 0)).card=1 := by
  constructor
  · simp [public_files,spell_distinct]
  · have eq : failed (sampler (n+1)) (code 0 0) = {raw (n+1) false} := by
      ext w
      simp only [failed,public_files,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl|rfl),h⟩
        · rfl
        · simp [readout] at h
      · rintro rfl
        exact ⟨Or.inl rfl, by simp [readout]⟩
    rw [eq,Finset.card_singleton]

/-- The generator reads the d supplied seed bits and constructs one
linear-size list of explicit clause and literal records. -/
theorem record_budget (d : ℕ) (many : Bool) : LocalCNF.records (formula d many) ≤ 5*d+1 := by
  have dir : LocalCNF.records (FixedSearch.Positive.pad d) = 3*d := by
    simp [FixedSearch.Positive.pad,FixedSearch.Positive.taut,LocalCNF.records,
      List.map_ofFn,List.sum_ofFn,Function.comp_def,Nat.mul_comm]
  rw [formula,LocalCNF.records_append,dir]
  cases many <;> simp [body,LocalCNF.records,List.map_ofFn,List.sum_ofFn,Function.comp_def] <;> omega

/-- Both raw words grow with d and share the same explicit polynomial budget. -/
theorem raw_budget (d : ℕ) (many : Bool) :
    8*d≤(raw d many).length ∧ (raw d many).length≤1+(2*d.size+3)*(5*d+1) := by
  constructor
  · rw [raw,FixedSearch.Positive.encode,formula]
    have append : FixedSearch.Positive.bytes (body d many ++ FixedSearch.Positive.pad d) =
        FixedSearch.Positive.bytes (body d many) ++ FixedSearch.Positive.bytes (FixedSearch.Positive.pad d) :=
      List.flatMap_append ..
    rw [append,List.length_append,List.length_append,FixedSearch.Positive.gap_size,FixedSearch.Positive.gapWidth]
    omega
  · exact (HistoryCNF.serialize_length (formula d many)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (record_budget d many)) _)

end PhysicalPnp.PlantedWitness.Rare
