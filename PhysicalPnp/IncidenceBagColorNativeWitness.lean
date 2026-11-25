import PhysicalPnp.IncidenceBagColorSATWitness
import PhysicalPnp.IncidenceBagColorSATRaw
import PhysicalPnp.IncidenceBagColorLists
import PhysicalPnp.ProjectedWitnessInverse

/-! On the original public SAT bytes, a source-synchronized certificate marks
at least one literal per clause. For a graph witness the colors must be proper
and agree with all marked truth terminals. A fixed native single-head machine
verifies exactly this relation. It need not first write out the expanded
graph. The explicit original-site coloring and its third set are decoded below. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Native.Witness
open Std.Sat
open BinarySATGrammar (selected valid Consistent)
open BinarySATVerifier (accepts)
open SpectralRawFormula (pack restrict)

/-- A numeric source name is true exactly if the candidate marks a positive
occurrence. Distinct binary spellings of the same name use the same bit. -/
def valuation (x w : Word) (i : ℕ) : Bool := decide ((i,true)∈selected x w)

private theorem agrees (x w : Word) (consistent : Consistent (selected x w)) :
    ∀l∈selected x w,valuation x w l.1=l.2 := by
  rintro ⟨i,b⟩ mem
  cases b with
  | true=>exact decide_eq_true mem
  | false=>exact decide_eq_false fun positive=>Bool.noConfusion (consistent (i,false) mem (i,true) positive rfl)

open BinarySATGrammar in
open private erase input_formula marked_formula chosen choices chosen_iff eval_raw from PhysicalPnp.BinarySATGrammar in
theorem parses_model (x w : Word) (hit : accepts x w=true) :
    ∃F, HistoryCNF.parse x=some F ∧ F.eval (valuation x w)=true := by
  obtain ⟨length,scan,agree⟩:=(BinarySATMembership.accepts_iff x w).mp hit
  let T:=x.zip w
  obtain ⟨F,eq,cover⟩:=(run_iff T).mp (of_decide_eq_true scan)
  have inp : T.map Prod.fst=x := List.map_fst_zip length.ge
  have flags : T.map Prod.snd=w := List.map_snd_zip length.le
  have words : x=BinarySATRaw.code (erase F) := inp.symm.trans ((congrArg (List.map Prod.fst) eq).trans (input_formula F))
  have kept : selected x w=choices F := by
    calc
      _=chosen T := by simp only [chosen,inp,flags]
      _=choices F := eq ▸ marked_formula F
  refine ⟨_,(BinarySATRaw.parse_iff ..).mpr ⟨_,words,rfl⟩,(eval_raw ..).mpr ?_⟩
  intro row mem
  obtain ⟨src,entered,rfl⟩:=List.mem_map.mp mem
  obtain ⟨l,member,marked⟩:=List.any_eq_true.mp (cover src entered)
  have aligned : ∀p∈choices F,valuation x w p.1=p.2 := kept ▸ agrees x w agree
  exact ⟨l.1,List.mem_map_of_mem member,((chosen_iff F _).mp aligned) _ entered _ member marked⟩

def coloring (F : CNF ℕ) (x w : Word) : Fin (compile (pack F).formula).sites→Palette :=
  fromModel (pack F).formula (restrict (pack F) (valuation x w))

theorem actual (F : CNF ℕ) (x : Word) (parsed : HistoryCNF.parse x=some F) :
    raw x=compile (pack F).formula := by simp [raw,SpectralRawFormula.parse,parsed]

theorem coloring_proper (F : CNF ℕ) (x w : Word) (parsed : HistoryCNF.parse x=some F) (hit : accepts x w=true) :
    Proper (compile (pack F).formula).edges (coloring F x w) := by
  obtain ⟨G,old,sat⟩:=parses_model x w hit
  rw [parsed] at old
  obtain rfl:=Option.some.inj old
  apply color_proper
  rw [←SpectralRawFormula.restore F] at sat
  simpa [CNF.eval_relabel,SpectralRawFormula.restrict] using sat

/-- The mask is synchronized with the source grammar. The palette is arbitrary:
a variable's Boolean value is read relative to its true reference terminal. -/
def Certifies (x w : Word) : Prop :=
  w.length=x.length ∧ valid x w=true ∧
  ∃ F : CNF ℕ,HistoryCNF.parse x=some F ∧ ∃a : ℕ→Bool,∃c : Fin (compile (pack F).formula).sites→Palette,
    Proper (compile (pack F).formula).edges c ∧ fromColor (pack F).formula c=restrict (pack F) a ∧
    ∀l∈selected x w,a l.1=l.2

/-- Native permission to accept is exactly proper graph completion consistent
with all records marked by the proposed source witness. -/
theorem accepts_iff (x w : Word) : accepts x w=true ↔ Certifies x w := by
  constructor
  · intro hit
    obtain ⟨len,scan,same⟩:=(BinarySATMembership.accepts_iff ..).mp hit
    obtain ⟨F,parsed,_⟩:=parses_model x w hit
    exact ⟨len,scan,F,parsed,valuation x w,coloring F x w,coloring_proper F x w parsed hit,
      recover_bits ..,agrees x w same⟩
  · rintro ⟨len,scan,_,_,a,_,_,_,agree⟩
    exact (BinarySATMembership.accepts_iff ..).mpr ⟨len,scan,fun i hi j hj same=>
      (agree i hi).symm.trans ((congrArg a same).trans (agree j hj))⟩

/-- The signed source certificate decodes an actual successful singleton
candidate for the third-color test on the numerically labeled graph. -/
theorem third (F : CNF ℕ) (x w : Word) (parsed : HistoryCNF.parse x=some F) (hit : accepts x w=true)
    (color : Palette) :
    Third.Valid (compile (pack F).formula).edges Finset.univ (Lists.side (coloring F x w) color) := by
  let c:=coloring F x w
  have valid:=Lists.valid_side c color
  have sub (e) (h:e∈(compile (pack F).formula).edges) : e∈Lists.tripartite c :=
    (Lists.adjacent ..).mpr (coloring_proper F x w parsed hit e h)
  obtain ⟨small,free,paint,good⟩:=valid
  exact ⟨small,fun e he=>free e (sub e he),paint,fun e he=>good e (sub e he)⟩

/-- A head-transition bound for every proposed word, including an oversized
or malformed proposal. The two input words occupy the model's paired initial tape. -/
theorem native_check (x w : Word) :
    let M:=BinarySATMembership.verifier
    (M.run (M.initial x w) (4*BinarySATVerifier.ticks x.length*(x.length+w.length+2))).control=.halt true ↔ Certifies x w := by
  obtain ⟨t,ht,ok⟩:=BinarySATVerifier.abstract_run x w
  have native:=BinarySATWindows.runs BinarySATProgram.program x w ok
  have beyond:2*(2*t)*(x.length+w.length+2)≤4*BinarySATVerifier.ticks x.length*(x.length+w.length+2) := by
    apply Nat.mul_le_mul_right; omega
  have halt : (BinarySATMembership.verifier.run (BinarySATMembership.verifier.initial x w)
      (4*BinarySATVerifier.ticks x.length*(x.length+w.length+2))).control=.halt (accepts x w) :=
    BinarySATMembership.verifier.halt_persists _ beyond native
  dsimp only
  rw [halt,Control.halt.injEq]
  exact accepts_iff x w

/-- One input-dependent graph witness in this certificate representation.
The witness writer is an ordinary polynomial-clock, delimited-output machine. -/
theorem writer_iff :
    (∃f : Word→Word,MachineReduction.Writes f ∧ ∀x,(raw x).Three→Certifies x (f x)) ↔ PEqualsNP := by
  constructor
  · rintro ⟨f,writer,select⟩
    apply HistoryWriter.Reduction.raw_sat_iff.mp
    have eq : (fun x=>accepts x (f x))=HistoryCNF.binarySATLanguage := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [HistoryCNF.binarySATLanguage_correct,←raw_iff]
      constructor
      · intro hit
        obtain ⟨F,parsed,sat⟩:=parses_model x (f x) hit
        exact (raw_iff x).mpr ⟨F,parsed,valuation x (f x),sat⟩
      · exact fun yes=>(accepts_iff ..).mpr (select x yes)
    exact eq ▸ ProjectedWitnessInverse.check_written writer
  · intro equal
    refine ⟨FixedSearchNative.mask,FixedSearchNative.writes_of_equal equal,fun x yes=>?_⟩
    apply (accepts_iff ..).mp
    exact (FixedSearchNative.mask_checked x).trans ((HistoryCNF.binarySATLanguage_correct x).mpr ((raw_iff x).mp yes))

end PhysicalPnp.IncidenceBag.Color.SAT.Native.Witness
