import PhysicalPnp.FixedSearchPadded
import PhysicalPnp.VerifierMaskRigidityUnion

/-! One wide positive clause supplies every independent choice in the
physical accepting mask. Unit rows force the model, while the repeated
negative occurrences in the remaining rows constrain Horn orientations. -/
namespace PhysicalPnp.VerifierMaskHornSharp

open Std.Sat
open FixedSearch
open VerifierMaskRigidity (truth full full_ext fixedMasks fixed_count fixed_accepted mem_fixed accepts_iff_fixed)
open private names_units from PhysicalPnp.FixedSearchPadded

def sites (m : ℕ) : List (Fin (m+1)) := (List.finRange m).map Fin.succ

def wide (m : ℕ) : CNF.Clause (Fin (m+1)) := (sites m).map (fun i=>(i,true))

def guardRow (i : Fin (m+1)) : CNF.Clause (Fin (m+1)) := [(0,true),(i,false),(i,false)]

def body (m : ℕ) : CNF (Fin (m+1)) := wide m::(sites m).map guardRow

def formula (m : ℕ) := body m++Padded.units (fun _=>true)

def file (m : ℕ) := HistoryCNF.serialize (formula m)

theorem parsed (m : ℕ) : SpectralRawFormula.parse (file m) =
    some ⟨List.range (m+1),Padded.dense (formula m)⟩ := Padded.parsed_units _ _

theorem names (m : ℕ) : SpectralRawFormula.names ((formula m).relabel Fin.val)=List.range (m+1) :=
  names_units _ _

theorem sites_nodup (m : ℕ) : (sites m).Nodup := (List.nodup_finRange m).map (Fin.succ_injective m)

@[simp] theorem sites_length (m : ℕ) : (sites m).length=m := by simp [sites]

theorem forced (m : ℕ) (a : Fin (m+1)→Bool) (sat : (formula m).eval a=true) : a=fun _=>true := by
  funext i
  have row : [(i,true)]∈formula m := List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  have yes := List.all_eq_true.mp sat [(i,true)] row
  simpa [CNF.Clause.eval] using yes

theorem satisfied (m : ℕ) (hm : 0<m) : (formula m).eval (fun _=>true)=true := by
  have leaf : Fin m := ⟨0,hm⟩
  have exists_ : CNF.Clause.eval (fun _=>true) (wide m)=true := by
    apply List.any_eq_true.mpr
    exact ⟨(leaf.succ,true),List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨leaf,by simp,rfl⟩,rfl⟩,rfl⟩
  apply List.all_eq_true.mpr
  intro c mem
  have mem' : c∈body m ∨ c∈Padded.units (fun _ : Fin (m+1)=>true) := List.mem_append.mp mem
  rcases mem' with h|h
  · rcases List.mem_cons.mp h with rfl|h
    · exact exists_
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      rfl
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
    rfl

theorem raw_forced (m : ℕ) (a : ℕ→Bool) (sat : ((formula m).relabel Fin.val).eval a=true) :
    ∀i∈SpectralRawFormula.names ((formula m).relabel Fin.val),a i=true := by
  rw [names]
  have force := forced m (a ∘ Fin.val) (by simpa only [CNF.eval_relabel] using sat)
  intro i hi
  exact congrFun force ⟨i,List.mem_range.mp hi⟩

/-- The union of compatible masks reduces to one product whenever every
model agrees with a specified valuation on the occurring names. -/
theorem unique_product (x : Word) (F : CNF ℕ) (parsed_ : HistoryCNF.parse x=some F) (a : ℕ→Bool)
    (only : ∀b,F.eval b=true → ∀i∈SpectralRawFormula.names F,b i=a i) :
    Nat.card (VerifierProjectionLine.Fiber x true) =
      (F.map (fun c=>2^c.countP (truth a)-1)).prod := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed_
  have all : (VerifierMaskSlots.candidates (BinarySATRaw.code R)).toFinset=fixedMasks R a := by
    ext w
    rw [List.mem_toFinset,VerifierMaskSlots.mem_iff]
    refine ⟨fun hit=>?_,fixed_accepted R a w⟩
    obtain ⟨b,sat,member⟩:=(accepts_iff_fixed R w).mp hit
    obtain ⟨flags,good,word⟩:=(mem_fixed _ _ _).mp member
    have eq : full R b=full R a := (full_ext ..).mpr (only b sat)
    exact (mem_fixed ..).mpr ⟨flags,⟨good.1,fun j i sel=>by rw [←eq]; exact good.2 j i sel⟩,word⟩
  rw [VerifierMaskEntropy.card_fiber,←List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _),
    all,fixed_count]

def positives {α : Type} (c : CNF.Clause α) := c.countP Prod.snd

@[simp] theorem wide_count (m : ℕ) : positives (wide m)=m := by
  simp [positives,wide,List.countP_map,Function.comp_def]

@[simp] theorem guard_count (i : Fin (m+1)) : positives (guardRow i)=1 := rfl

private theorem true_relabel (c : CNF.Clause (Fin n)) :
    (c.relabel Fin.val).countP (truth (fun _=>true))=positives c := by
  rw [CNF.Clause.relabel,List.countP_map]
  apply List.countP_congr
  rintro ⟨i,b⟩ _
  cases b <;> rfl

theorem counts (m : ℕ) : (formula m).map positives = [m]++List.replicate (m+(m+1)) 1 := by
  simp [formula,body,Padded.units,List.map_map,Function.comp_def,show ∀i : Fin (m+1), positives [(i,true)]=1 from fun _=>rfl,
    List.replicate_add]

/-- For m>0 the unique semantic model has exactly 2^m−1 accepting physical
masks. The same expression gives zero for the empty wide clause at m=0. -/
theorem fiber_card (m : ℕ) : Nat.card (VerifierProjectionLine.Fiber (file m) true)=2^m-1 := by
  rw [file,unique_product _ _ (HistoryCNF.parse_serialize _) (fun _=>true) (raw_forced m)]
  have lift : (((formula m).relabel Fin.val).map (fun c=>2^c.countP (truth (fun _=>true))-1)) =
      ((formula m).map positives).map (fun t=>2^t-1) := by
    simp [CNF.relabel,List.map_map,Function.comp_def,true_relabel]
  rw [lift,counts]
  simp

end PhysicalPnp.VerifierMaskHornSharp
