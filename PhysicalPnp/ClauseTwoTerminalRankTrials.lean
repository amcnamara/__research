import PhysicalPnp.ClauseTwoTerminalRankDemand
import PhysicalPnp.ClauseSyndromeFiberReader

/-! On a negative input the original fiber-and-matching algorithm tries every
binary candidate. A matched family consists entirely of unit clauses: all
variables are required true and one repeated unit chooses the verdict. -/
namespace PhysicalPnp.ClauseTwoTerminal.Rank

open Std.Sat
open ClauseSyndrome
open ClauseSyndrome.Independent (basis axisCells)
open LocalReferenceSpin (Formula Occ literal)
open SpectralRawFormula (pack)

private theorem place_missed (cs : List (Cell r)) (us : List (Signal r))
    (miss : (Fiber.place cs us).found=none) : (Fiber.place cs us).attempts=us.length := by
  induction us with
  | nil=>rfl
  | cons u us ih=>
    cases hit : (Axis.Work.measure cs u).value with
    | none=>
      simp only [Fiber.place,hit] at miss ⊢
      rw [ih miss,List.length_cons]
    | some ks=>simp [Fiber.place,hit] at miss

theorem miss_attempts (cs : List (Cell r)) (t : Signal r) (miss : t∉outputs cs) :
    (Fiber.decode cs t).attempts=(Fiber.scan (basis cs) t).value.length := by
  have no : (Fiber.decode cs t).found=none := by
    cases hit : (Fiber.decode cs t).found with
    | none=>rfl
    | some pair=>exact False.elim (miss ((Fiber.complete cs t).mp (by simp [Fiber.solve,hit])))
  exact place_missed _ _ no

theorem formula_miss (F : Formula n) (no : ¬∃a,F.eval a=true)
    (rows : ∀j : Fin F.length,0<(F.get j).length) :
    (Fiber.decode (panel F) (demand F)).attempts=2^(usedNames F).length := by
  rw [miss_attempts _ _ (fun h=>no ((panel_iff F).mp h)),candidates,if_pos rows]

/-- If the ordinary binary SAT file is negative and has no empty clause, the
uncompressed matching decoder runs exactly one placement test per source
assignment. The test refers to the decoded file and the original SAT verdict. -/
theorem raw_miss (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (no : ¬ HistoryCNF.BinarySAT x) (rows : ∀j : Fin p.formula.length,0<(p.formula.get j).length) :
    ∃P,Codec.parse (translate x)=some P ∧ (Fiber.decode P.board P.target).attempts=2^p.names.length := by
  refine ⟨publish p.formula,by simp [translate,parsed,Codec.roundtrip],?_⟩
  have noModel : ¬∃a,p.formula.eval a=true := fun h=>no ((SpectralRawFormula.parse_sat x).mpr ⟨p,parsed,h⟩)
  rw [published_board,published_target,formula_miss _ noModel rows,←formula_excess,dense_excess x p parsed]

def repeated (n : ℕ) (b : Bool) : Formula (n+1) :=
  [(0,b)] :: List.ofFn (fun i : Fin (n+1)=>[(i,true)])

def unitFile (n : ℕ) (b : Bool) := HistoryCNF.serialize (repeated n b)

private theorem repeated_model (n : ℕ) (b : Bool) (a : Fin (n+1)→Bool) :
    (repeated n b).eval a=true ↔ a 0=b ∧ ∀i,a i=true := by
  rw [repeated,CNF.eval_cons,Bool.and_eq_true]
  apply and_congr
  · simp
  · simp only [CNF.eval,List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
      CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_false,beq_iff_eq]

theorem unitFile_verdict (n : ℕ) (b : Bool) : HistoryCNF.BinarySAT (unitFile n b) ↔ b=true := by
  unfold HistoryCNF.BinarySAT unitFile
  rw [HistoryCNF.parse_serialize]
  constructor
  · rintro ⟨_,e,a,ok⟩
    cases Option.some.inj e
    rw [CNF.eval_relabel] at ok
    obtain ⟨mark,all⟩:=(repeated_model n b _).mp ok
    exact mark.symm.trans (all 0)
  · rintro rfl
    refine ⟨_,rfl,fun _=>true,?_⟩
    rw [CNF.eval_relabel,repeated_model]
    exact ⟨rfl,fun _=>rfl⟩

private theorem unit_pack (n : ℕ) (b : Bool) :
    (pack ((repeated n b).relabel Fin.val)).names.length=n+1 := by
  rw [SpectralRawFormula.exact_size]
  suffices cover : (SpectralRawFormula.occurrences ((repeated n b).relabel Fin.val)).toFinset=Finset.range (n+1) by
    rw [cover,Finset.card_range]
  ext j
  simp only [List.mem_toFinset,Finset.mem_range,SpectralRawFormula.occurrences,List.mem_flatMap,List.mem_map,
    CNF.relabel,repeated,List.mem_cons,List.mem_ofFn,CNF.Clause.relabel]
  constructor
  · rintro ⟨c,⟨d,_,rfl⟩,l,hl,rfl⟩
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hl
    exact a.1.isLt
  · intro h
    let i : Fin (n+1):=⟨j,h⟩
    exact ⟨_,⟨_,Or.inr ⟨i,rfl⟩,rfl⟩,(j,true),List.mem_map.mpr ⟨(i,true),List.mem_singleton_self _,rfl⟩,rfl⟩

private theorem unit_rows (n : ℕ) (b : Bool) (j : Fin (pack ((repeated n b).relabel Fin.val)).formula.length) :
    0<((pack ((repeated n b).relabel Fin.val)).formula.get j).length := by
  have inFile :
    ((pack ((repeated n b).relabel Fin.val)).formula.get j).length∈
      (pack ((repeated n b).relabel Fin.val)).formula.map List.length :=
    List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩
  rw [SpectralRawFormula.clause_shape] at inFile
  obtain ⟨c,hc,e⟩:=List.mem_map.mp inFile
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
  rw [←e]
  rcases List.mem_cons.mp hd with rfl|h
  · exact Nat.zero_lt_one
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    exact Nat.zero_lt_one

/-- Opposite raw SAT verdicts have exactly the same exponential number of
binary label candidates; the negative member makes every placement attempt. -/
theorem unit_controls (n : ℕ) (b : Bool) :
    ∃P,Codec.parse (translate (unitFile n b))=some P ∧
      (Fiber.scan (basis P.board) P.target).value.length=2^(n+1) ∧
      (b=false → (Fiber.decode P.board P.target).attempts=2^(n+1)) := by
  let p:=pack ((repeated n b).relabel Fin.val)
  have parsed : SpectralRawFormula.parse (unitFile n b)=some p := by
    simp [p,SpectralRawFormula.parse,unitFile,HistoryCNF.parse_serialize]
  obtain ⟨P,out,total⟩:=raw_candidates _ p parsed
  rw [if_pos (unit_rows n b),unit_pack] at total
  refine ⟨P,out,total,?_⟩
  rintro rfl
  have no:=((unitFile_verdict n false).not.mpr Bool.false_ne_true)
  obtain ⟨Q,back,attempts⟩:=raw_miss _ _ parsed no (unit_rows n false)
  have eq:=Option.some.inj (out.symm.trans back)
  rw [eq]
  exact attempts.trans (congrArg (fun z=>2^z) (unit_pack n false))

end PhysicalPnp.ClauseTwoTerminal.Rank
