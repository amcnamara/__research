import PhysicalPnp.AnchoredPhaseGridReadout
import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.FixedSearchLast
import PhysicalPnp.VerifierMaskHornSharp

/-! A matched proper three-variable control for the one-variable phase
reader. Changing one sign restores the missing clause of the complete cube.
The positive file has one valuation on its named sites and multiple
accepting occurrence masks on its original binary spelling. -/

namespace PhysicalPnp.AnchoredPhaseReader.Limit

open Std.Sat (CNF)
open ClauseOverlapCube (clause)

def formula (spare : Bool) : CNF (Fin 3) :=
  (List.range 8).map (fun j=>clause (if spare && (j==0) then 1 else j))

def file (spare : Bool) : Word := HistoryCNF.serialize (formula spare)

theorem parsed (spare : Bool) :
    HistoryCNF.parse (file spare)=some ((formula spare).relabel Fin.val) :=
  HistoryCNF.parse_serialize _

theorem shape (spare : Bool) :
    (formula spare).map (List.map Prod.fst)=List.replicate 8 [0,1,2] := by cases spare <;> decide

theorem proper (spare : Bool) : ∀c∈formula spare,(c.map Prod.fst).Nodup ∧ c.length=3 := by
  cases spare <;> decide

/-- The positive file's only assignment on its three names is 000. -/
theorem unique_model (spare : Bool) (x : Fin 3→Bool) :
    (formula spare).eval x=true ↔ spare=true ∧ x=fun _=>false := by
  revert spare x
  decide

theorem numeric_model (spare : Bool) (a : ℕ→Bool) :
    ((formula spare).relabel Fin.val).eval a=true ↔ spare=true ∧ ∀i : Fin 3,a i.val=false := by
  rw [CNF.eval_relabel,unique_model]
  simp only [funext_iff,Function.comp_apply]

theorem sat (spare : Bool) : HistoryCNF.BinarySAT (file spare) ↔ spare=true := by
  rw [file,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨a,hit⟩=>((unique_model spare a).mp hit).1,
    fun yes=>⟨_,(unique_model spare (fun _=>false)).mpr ⟨yes,rfl⟩⟩⟩

private theorem names (spare : Bool) :
    SpectralRawFormula.names ((formula spare).relabel Fin.val)=[0,1,2] := by
  cases spare <;> decide

/-- Truth assignments and occurrence masks are separate interfaces.
The three clauses with two true literals contribute three choices each.
The all-negative clause contributes seven. -/
theorem masks (spare : Bool) : Nat.card (VerifierProjectionLine.Fiber (file spare) true)=
    if spare then 189 else 0 := by
  rw [VerifierMaskHornSharp.unique_product _ _ (parsed spare) (fun _=>false) ?_]
  · cases spare <;> decide
  · intro a model i hi
    have small : i<3 := by rw [names] at hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    exact ((numeric_model spare a).mp model).2 ⟨i,small⟩

set_option maxRecDepth 8192 in
theorem probes (spare : Bool) (i : Fin 3) (v : Bool) :
    trial ((formula spare).relabel Fin.val) i.val v=.unknown := by
  revert spare i v
  decide

set_option maxRecDepth 8192 in
theorem unknown (spare : Bool) : raw (file spare)=.unknown := by
  rw [raw,parsed]
  cases spare <;> decide

theorem undecided (spare : Bool) : read (file spare)=none := by rw [read,unknown]; rfl

open private spelled spelling written from PhysicalPnp.FixedSearchLast

private def digits (i : Fin 3) : Word :=
  if i=0 then [] else if i=1 then [true] else [false,true]

private theorem digits_eq (i : Fin 3) : i.val.bits=digits i := by
  fin_cases i
  · exact Nat.zero_bits
  · exact Nat.one_bits
  · exact (Nat.bit0_bits 1 (by decide)).trans (congrArg (false::·) Nat.one_bits)

private def bytes (b : Bool) : Word :=
  BinarySATRaw.code ((formula b).map (List.map (fun l=>(digits l.1,l.2))))

private theorem file_bytes (b : Bool) : file b=bytes b := by
  rw [file,←written]
  apply congrArg BinarySATRaw.code
  apply List.map_congr_left
  intro c _
  simp only [spelling,digits_eq]

set_option maxRecDepth 16384 in
theorem file_length (spare : Bool) : (file spare).length=137 := by rw [file_bytes]; cases spare <;> decide

set_option maxRecDepth 16384 in
theorem one_bit :
    ∃ front back : Word,front.length=10 ∧ file true=front++[false]++back ∧
      file false=front++[true]++back := by
  simp only [file_bytes]
  refine ⟨(bytes false).take 10,(bytes false).drop 11,?_⟩
  decide

open ClausePairBlindRestriction (restrict)

/-- Without units or empty rows, the reader tries the valuation setting
every name with a positive occurrence true. This negative row defeats it. -/
private def Blocked (F : CNF α) : Prop :=
  (∀c∈F,2≤c.length) ∧ ∃c∈F,∀l∈c,l.2=false ∧ (l.1,true)∈F.flatten

private theorem blocked_basic [DecidableEq α] (F : CNF α) (h : Blocked F) : basic F=.unknown := by
  obtain ⟨width,c,member,force⟩ := h
  have noUnits : singles F=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l pin
    simpa using width [l] ((mem_singles ..).mp pin)
  have same : F.filterMap (reduceRow ([] : List (Lit α)))=F := by
    have row (v : CNF.Clause α) : reduceRow [] v=some v := by simp [reduceRow]
    simpa only [show reduceRow ([] : List (Lit α))=some from funext row] using (List.filterMap_some (l:=F))
  have nonempty : []∉F := by intro z; simpa using width [] z
  have wrong : ¬F.eval (assignment (trueNames F.flatten))=true := by
    intro good
    obtain ⟨l,inside,on_⟩ := (eval_iff ..).mp good c member
    obtain ⟨neg,positive⟩ := force l inside
    have value : assignment (trueNames F.flatten) l.1=true := by
      simpa [assignment] using (mem_trueNames ..).mpr positive
    rw [value,neg] at on_; contradiction
  have emp : trueNames ([] : List (Lit α))=[] := rfl
  simp [basic,noUnits,Clash,same,nonempty,emp,wrong]

private theorem blocked_named (f : α→β) (F : CNF α) (h : Blocked F) : Blocked (F.relabel f) := by
  obtain ⟨width,c,member,force⟩ := h
  constructor
  · rintro d hd
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp hd
    simpa only [CNF.Clause.relabel,List.length_map] using width old member
  · refine ⟨c.relabel f,List.mem_map_of_mem member,?_⟩
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨neg,pos⟩ := force l hl
    obtain ⟨d,hd,hp⟩ := List.mem_flatten.mp pos
    exact ⟨neg,List.mem_flatten.mpr ⟨CNF.Clause.relabel f d,List.mem_map_of_mem hd,List.mem_map_of_mem (f:=Prod.map f id) hp⟩⟩

private theorem branches : ∀(spare : Bool),Blocked (formula spare) ∧
    ∀(i : Fin 3) (b : Bool),Blocked (restrict (formula spare) i b) := by
  unfold Blocked
  decide

private theorem scan_misses [DecidableEq α] (F : CNF α) (us : List α) (base : Blocked F)
    (rest : ∀u∈us,∀b,Blocked (restrict F u b)) : scan F us=.unknown := by
  induction us with
  | nil => exact blocked_basic F base
  | cons u us ih =>
    have lost (b : Bool) := blocked_basic _ (rest u List.mem_cons_self b)
    simp only [scan,splitOn,trial,lost,lift,combine]
    exact ih (fun j hj=>rest j (List.mem_cons_of_mem _ hj))

private def Covers (F G : CNF α) : Prop := ∀c∈F,∃d∈G,c.Perm d

private theorem matched_rows {F G : CNF α} (h : List.Forall₂ List.Perm F G) : Covers F G ∧ Covers G F := by
  have cons_ {F G : CNF α} {c d : CNF.Clause α} (row : c.Perm d) (tail : Covers F G) :
      Covers (c::F) (d::G) := by
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,row⟩
    · obtain ⟨r',hm,perm⟩ := tail r m
      exact ⟨r',List.mem_cons_of_mem _ hm,perm⟩
  induction h with
  | nil => simp [Covers]
  | cons row _ ih => exact ⟨cons_ row ih.1,cons_ row.symm ih.2⟩

private theorem blocked_cover {F G : CNF α} (forward : Covers F G) (back : Covers G F)
    (h : Blocked F) : Blocked G := by
  obtain ⟨width,c,hc,force⟩ := h
  obtain ⟨d,hd,perm⟩ := forward c hc
  refine ⟨fun r hr=>?_,d,hd,fun l hl=>?_⟩
  · obtain ⟨r',hr',same⟩ := back r hr
    exact same.length_eq ▸ width r' hr'
  · obtain ⟨neg,pos⟩ := force l (perm.mem_iff.mpr hl)
    obtain ⟨u,hu,inRow⟩ := List.mem_flatten.mp pos
    obtain ⟨v,hv,same⟩ := forward u hu
    exact ⟨neg,List.mem_flatten.mpr ⟨v,hv,same.mem_iff.mp inRow⟩⟩

private theorem restrict_cover [DecidableEq α] {F G : CNF α} (forward : Covers F G) (u : α) (b : Bool) :
    Covers (restrict F u b) (restrict G u b) := by
  intro r hr
  obtain ⟨c,hc,pick⟩ := List.mem_filterMap.mp hr
  obtain ⟨d,hd,perm⟩ := forward c hc
  obtain ⟨s,select,same⟩ := ClausePairBlindRestriction.row_perm c d r perm u b pick
  exact ⟨s,List.mem_filterMap.mpr ⟨d,hd,select⟩,same⟩

/-- The limit also holds after arbitrary numerical renaming, clause and
literal reordering, and any raw address spelling with the same parsed names. -/
theorem unknown_spelling (spare : Bool) (f : Fin 3 ↪ ℕ) (w : Word)
    (spells : AnchoredPhaseGrid.Readout.Spells (formula spare) f w) : raw w=.unknown := by
  obtain ⟨G,H,parsed_,outer,inner⟩ := spells
  obtain ⟨hw,wh⟩ := matched_rows inner
  have fw : Covers ((formula spare).relabel f) G := fun r hr=>hw r (outer.mem_iff.mp hr)
  have bw : Covers G ((formula spare).relabel f) := by
    intro r hr
    obtain ⟨c,hc,same⟩ := wh r hr
    exact ⟨c,outer.mem_iff.mpr hc,same⟩
  rw [raw,parsed_]
  apply scan_misses _ _ (blocked_cover fw bw (blocked_named f _ (branches spare).1))
  intro u hu b
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  obtain ⟨row,hrow,inside⟩ := List.mem_flatten.mp hl
  obtain ⟨c,hc,same⟩ := bw row hrow
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (same.mem_iff.mp inside)
  apply blocked_cover (restrict_cover fw _ b) (restrict_cover bw _ b)
  change Blocked (restrict ((formula spare).relabel f) (f v.1) b)
  rw [ClausePairBlindRestriction.relabel]
  exact blocked_named f _ ((branches spare).2 v.1 b)

end PhysicalPnp.AnchoredPhaseReader.Limit
