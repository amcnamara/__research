import PhysicalPnp.TourSwitchClauseTraceRaw
import PhysicalPnp.SerializedCNFSize

/-! The first differing complex power trace on the two raw unit banks
occurs at order 2n+3. The common early interval therefore has an exact
endpoint. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat

def firstOrder (F : CNF (Fin n)) := F.length+1+slots F
def baseline (F : CNF (Fin n)) := ∑a : Fin n→Bool,slots F*EqualityChainCut.violations F a
def allFailed (F : CNF (Fin n)) := Finset.univ.filter (fun a=>EqualityChainCut.violations F a=F.length)

theorem first_sector (F : CNF (Fin n)) (a : Fin n→Bool) :
    (returnSites (program (slots F) F a) (firstOrder F)).card=slots F*EqualityChainCut.violations F a+
      (if EqualityChainCut.violations F a=F.length then firstOrder F else 0) := by
  have s : 0<slots F := by have h:=(slot_prime F).two_le; omega
  have eq:=main_size F a
  unfold D states at eq
  rw [program_eq,returns_router _ (prime_generates _ (slot_prime F))]
  have dead : Fintype.card (Dead (countRow (slots F) F a))=slots F*EqualityChainCut.violations F a := by
    simp [Dead,failed_blocks F a _ (slot_large F) (slot_prime F).two_le]
  rw [dead]
  by_cases full : EqualityChainCut.violations F a=F.length
  · rw [full] at eq
    rw [if_pos full,full]
    have boundary : (mainSites (countRow (slots F) F a)).card=firstOrder F := by unfold firstOrder; nlinarith
    rw [boundary,if_pos (dvd_refl _)]
    unfold firstOrder states
    ring
  · have low : EqualityChainCut.violations F a<F.length :=
      lt_of_le_of_ne (List.length_filter_le ..) full
    have strict := Nat.mul_lt_mul_of_pos_left low s
    have small : firstOrder F<(mainSites (countRow (slots F) F a)).card := by unfold firstOrder; nlinarith
    have pos : 0<firstOrder F := by unfold firstOrder; omega
    rw [if_neg full,if_neg (Nat.not_dvd_of_pos_of_lt pos small),add_zero]

theorem first_count (F : CNF (Fin n)) :
    (returnSites (device F) (firstOrder F)).card=baseline F+firstOrder F*(allFailed F).card := by
  rw [device,controlled_returns]
  simp_rw [first_sector]
  rw [Finset.sum_add_distrib,allFailed,Finset.card_filter,Finset.mul_sum]
  simp [baseline,mul_ite]

private theorem miss_iff (F : CNF (Fin n)) (a : Fin n→Bool) :
    EqualityChainCut.violations F a=F.length ↔ ∀c∈F,c.eval a=false := by
  simp [EqualityChainCut.violations,List.length_filter_eq_length_iff]

private theorem bank_mem (i : Fin n) (b t : Bool) (h : t=true ∨ t=b) : [(i,t)]∈unitBank n b :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by rcases h with rfl|rfl <;> simp⟩

theorem bank_misses_yes (a : Fin n→Bool) :
    EqualityChainCut.violations (unitBank n true) a=(unitBank n true).length ↔ a=(fun _=>false) := by
  rw [miss_iff]
  constructor
  · intro h
    funext i
    simpa [CNF.Clause.eval] using h [(i,true)] (bank_mem i true true (Or.inl rfl))
  · rintro rfl c hc
    obtain ⟨i,_,rows⟩:=List.mem_flatMap.mp hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at rows
    subst c
    simp [CNF.Clause.eval]

theorem bank_misses_no (a : Fin (n+1)→Bool) :
    EqualityChainCut.violations (unitBank (n+1) false) a≠(unitBank (n+1) false).length := by
  intro equal
  have all_:=(miss_iff _ _).1 equal
  have h₁:=all_ [(0,true)] (bank_mem (0 : Fin (n+1)) false true (Or.inl rfl))
  have h₂:=all_ [(0,false)] (bank_mem (0 : Fin (n+1)) false false (Or.inr rfl))
  simp [CNF.Clause.eval] at h₁ h₂
  simp [h₁] at h₂

theorem bank_two_slots (n : ℕ) (b : Bool) : slots (unitBank (n+1) b)=2 := by
  have upper (is : List (Fin (n+1))) : width (is.flatMap fun i=>[[(i,true)],[(i,b)]])≤1 := by
    induction is with
    | nil => simp [width]
    | cons i is ih => simpa [width,List.flatMap_cons] using ih
  have eq : width (unitBank (n+1) b)=1 := Nat.le_antisymm (upper _) (width_ge _ [(0,true)] (bank_mem _ b _ (Or.inl rfl)))
  rw [slots,eq]
  decide +kernel

theorem bank_order (n : ℕ) (b : Bool) : firstOrder (unitBank (n+1) b)=2*(n+1)+3 := by
  rw [firstOrder,bank_rows,bank_two_slots]

private theorem baseline_bank (n : ℕ) : baseline (unitBank n true)=baseline (unitBank n false) := by
  have score (b : Bool) : (baseline (unitBank n b):ℚ)=(slots (unitBank n true):ℚ)*2^n*n := by
    unfold baseline
    push_cast
    rw [←Finset.mul_sum,uniform_violations,bank_mean,bank_slots n b true,mul_assoc]
  exact_mod_cast ((score true).trans (score false).symm)

theorem raw_first_difference (n : ℕ) :
    let N:=n+1
    let k:=2*N+3
    rawPowerTrace (bankFile N true) k=rawPowerTrace (bankFile N false) k+(k:ℂ) := by
  dsimp only
  rw [bank_file_trace,bank_file_trace,powerTrace,powerTrace,matrix_trace_returns,matrix_trace_returns]
  have allY : (allFailed (unitBank (n+1) true)).card=1 := by simp [allFailed,bank_misses_yes,Finset.filter_eq']
  have allN : (allFailed (unitBank (n+1) false)).card=0 := by simp [allFailed,bank_misses_no]
  have number :
      (returnSites (device (unitBank (n+1) true)) (2*(n+1)+3)).card =
        (returnSites (device (unitBank (n+1) false)) (2*(n+1)+3)).card+(2*(n+1)+3) := by
    conv_lhs => rw [←bank_order n true,first_count,allY,mul_one,bank_order]
    conv_rhs => rw [←bank_order n false,first_count,allN,mul_zero,add_zero,bank_order]
    rw [baseline_bank]
  exact_mod_cast number

theorem raw_prefix_equal (n k : ℕ) (early : k<2*(n+1)+3) :
    rawPowerTrace (bankFile (n+1) true) k=rawPowerTrace (bankFile (n+1) false) k := by
  apply raw_bank_short
  rw [bank_two_slots]
  omega

theorem bank_file_size (n : ℕ) (b : Bool) :
    (bankFile n b).length=1+∑i : Fin n,2*(5+2*SerializedCNFSize.digits i.val) := by
  rw [bankFile,SerializedCNFSize.exact_size,SerializedCNFSize.length]
  congr 1
  have scan (is : List (Fin n)) :
      ((is.flatMap (fun i=>[[(i,true)],[(i,b)]] )).map (fun c=>2+SerializedCNFSize.body c)).sum =
        (is.map (fun i=>2*(5+2*SerializedCNFSize.digits i.val))).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons] at *
      rw [ih]
      simp [SerializedCNFSize.body]
      omega
  rw [unitBank,scan,←List.ofFn_eq_map,Fin.sum_ofFn]

def rawRegisterSize (w : Word) :=
  match SpectralRawFormula.parse w with
  | none => 0
  | some p => 2^p.names.length*D p.formula

noncomputable def normalizedTrace (w : Word) (k : ℕ) : ℂ := rawPowerTrace w k/(rawRegisterSize w:ℂ)

theorem bank_file_dimension (n : ℕ) (b : Bool) :
    rawRegisterSize (bankFile (n+1) b)=2^(n+1)*(3*(2*(n+1)+1)) := by
  let F:=unitBank (n+1) b
  let p:=SpectralRawFormula.pack (F.relabel Fin.valEmbedding)
  have raw : SpectralRawFormula.parse (bankFile (n+1) b)=some p := by
    simp [bankFile,SpectralRawFormula.parse,HistoryCNF.parse_serialize,p,F]
  obtain ⟨e,shape,_⟩:=ClauseOccurrenceQuotient.packing_names F (bank_supported _ _) Fin.valEmbedding
  have count : p.names.length=n+1 := by simpa [p] using (Fintype.card_congr e).symm
  rw [rawRegisterSize,raw]
  change 2^p.names.length*D p.formula=_
  change F.relabel e=p.formula at shape
  rw [←shape,D_relabel,count]
  simp [F,D,states,bank_two_slots,bank_rows]

/-- Exact contrast on the first distinguishing pulse order, divided by the
entire controlled register dimension on each raw input. -/
theorem normalized_first (n : ℕ) :
    let N:=n+1
    let k:=2*N+3
    normalizedTrace (bankFile N true) k-normalizedTrace (bankFile N false) k =
      (k:ℂ)/(2^N*(3*(2*N+1)):ℕ) := by
  dsimp only
  simp only [normalizedTrace,bank_file_dimension,raw_first_difference]
  ring

theorem normalized_prefix (n k : ℕ) (early : k<2*(n+1)+3) :
    normalizedTrace (bankFile (n+1) true) k=normalizedTrace (bankFile (n+1) false) k := by
  simp only [normalizedTrace,raw_prefix_equal n k early,bank_file_dimension]

end PhysicalPnp.TourSwitchClauseRouter
