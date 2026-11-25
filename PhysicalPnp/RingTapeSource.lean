import PhysicalPnp.BinarySATGrammar
import PhysicalPnp.WiringSATTriplesRaw

/-! A regular first pass on ordinary SAT bytes. The scanner accepts exactly a complete
formula with no empty clause, including arbitrary high zeroes in its variable names.
Every other file is replaced by opposing units on name zero. -/
namespace PhysicalPnp.RingTapeSource

open BinarySATGrammar BinarySATRaw
open private erase input_formula from PhysicalPnp.BinarySATGrammar

/-- Mark every literal sign in the public grammar. -/
def signSlot : State → Bool | .sign _ => true | _ => false

def advance (q : State) (b : Bool) := step q b (signSlot q)

def wellformed (x : Word) := decide (x.foldl advance .top = .done)

private def marked (q : State) : Word → Tape
  | [] => []
  | b::s => (b,signSlot q)::marked (advance q b) s

private theorem marked_input (q : State) (x : Word) : (marked q x).map Prod.fst=x := by
  induction x generalizing q with
  | nil => rfl
  | cons b xs ih => simp [marked,ih]

private theorem marked_run (q : State) (x : Word) : run q (marked q x)=x.foldl advance q := by
  induction x generalizing q with
  | nil => rfl
  | cons b xs ih => exact ih (advance q b)

private theorem digit_steps (ds rest : Word) (h : Bool) :
    (digitsCode ds++rest).foldl advance (.tag h)=rest.foldl advance (.clause h) := by
  induction ds with
  | nil => rfl
  | cons b ds ih => exact ih

private theorem clause_steps (c : List Literal) (rest : Word) (h : Bool) :
    (clauseCode c++rest).foldl advance (.clause h)=
      rest.foldl advance (if h || !c.isEmpty then .top else .bad) := by
  induction c generalizing h with
  | nil => cases h <;> rfl
  | cons l ls ih =>
    change (((digitsCode l.1++clauseCode ls)++rest).foldl advance (.tag (h || true)))=_
    rw [List.append_assoc,digit_steps,ih]
    simp

private theorem form_steps (F : Formula) (good : []∉F) : (code F).foldl advance .top=.done := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have ne : c≠[] := fun h=>good (h ▸ List.mem_cons_self ..)
    have non : c.isEmpty=false := by cases c <;> simp_all
    change (clauseCode c++code F).foldl advance (.clause false)=_
    rw [clause_steps,non]
    exact ih (fun z=>good (List.mem_cons_of_mem _ z))

theorem wellformed_code (x : Word) : wellformed x=true ↔ ∃F : Formula,x=code F ∧ []∉F := by
  rw [wellformed,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨F,eq,covered⟩ := (run_iff _).mp ((marked_run .top x).trans h)
    refine ⟨erase F,(marked_input .top x).symm.trans ((congrArg (List.map Prod.fst) eq).trans
      (input_formula F)),?_⟩
    intro empty
    obtain ⟨c,hc,raw⟩ := List.mem_map.mp empty
    have cc : c=[] := by simpa using raw
    have hit := covered c hc
    simp [cc] at hit
  · rintro ⟨F,rfl,good⟩
    exact form_steps F good

private theorem no_empty_meaning (F : Formula) : []∉meaning F ↔ []∉F := by
  simp [meaning,List.mem_map]

theorem wellformed_parse (x : Word) : wellformed x=true ↔
    ∃ F,HistoryCNF.parse x=some F ∧ []∉F := by
  rw [wellformed_code]
  constructor
  · rintro ⟨F,rfl,ok⟩
    exact ⟨meaning F,parse_code F,(no_empty_meaning F).mpr ok⟩
  · rintro ⟨f,h,ok⟩
    obtain ⟨F,rfl,rfl⟩ := (parse_iff x f).mp h
    exact ⟨F,rfl,(no_empty_meaning F).mp ok⟩

def badFile := code [[([],true)],[([],false)]]

def normalize (x : Word) := if wellformed x then x else badFile

theorem normalized (x : Word) : wellformed (normalize x)=true := by
  unfold normalize
  split
  · assumption
  · decide

theorem normalize_length (x : Word) : (normalize x).length≤max 11 x.length := by
  unfold normalize
  split
  · exact Nat.le_max_right .. 
  · exact Nat.le_max_left ..

private theorem empty_iff (F : List (List α)) : []∈F ↔ 0∈F.map List.length := by
  simp [List.mem_map]

private theorem bad_source : WiringSATTriples.source badFile=WiringSATTriples.contradiction := by
  rfl

theorem source_normalize (x : Word) : WiringSATTriples.source (normalize x)=WiringSATTriples.source x := by
  unfold normalize
  split
  · rfl
  · rename_i rejected
    rw [bad_source]
    cases p : HistoryCNF.parse x with
    | none => simp [WiringSATTriples.source,SpectralRawFormula.parse,p]
    | some F =>
      have bad : []∈F := by
        by_contra clean
        exact rejected ((wellformed_parse x).mpr ⟨F,p,clean⟩)
      have h : []∈(SpectralRawFormula.pack F).formula := by
        rw [empty_iff,SpectralRawFormula.clause_shape,←empty_iff]
        exact bad
      simp [WiringSATTriples.source,SpectralRawFormula.parse,WiringSATTriples.clean,p,h]

theorem normalize_sat (x : Word) : HistoryCNF.BinarySAT (normalize x) ↔ HistoryCNF.BinarySAT x := by
  rw [←WiringSATTriples.source_iff,source_normalize,WiringSATTriples.source_iff]

end PhysicalPnp.RingTapeSource
