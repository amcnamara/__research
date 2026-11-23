import PhysicalPnp.ClauseLocalBlocksParse
import PhysicalPnp.ClauseWalshTemplateCost

/-! Meter dense-name packing on the actual decoded identifiers, including
duplicate detection, a linear lookup per literal, and construction of
the packed clauses. A numerical comparison is a word operation. The
raw parser bounds the number of bits in every compared name. -/
namespace PhysicalPnp.ClauseLocalBlocks
open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed occurrences)
open private unique unique_value unique_work from PhysicalPnp.ClauseWalshTemplateCost
open private slot row from PhysicalPnp.SpectralRawFormula

def literals (F : CNF α) := (F.map List.length).sum

private def namesMeter : CNF ℕ→Meter (List ℕ)
  | [] => ⟨[],1⟩
  | c::cs =>
    let rest := namesMeter cs
    ⟨c.map Prod.fst++rest.value,rest.work+3*c.length+2⟩

private theorem names_value (F : CNF ℕ) : (namesMeter F).value=occurrences F := by
  induction F with | nil => rfl | cons c F ih => simp [namesMeter,occurrences] at ih ⊢; exact ih

private theorem names_work (F : CNF ℕ) : (namesMeter F).work=1+3*literals F+2*F.length := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [namesMeter,literals] at ih ⊢; omega

private theorem occurs_length (F : CNF ℕ) : (occurrences F).length=literals F := by
  simp [occurrences,literals,List.length_flatMap,Function.comp_def]

private def findIndex (v : ℕ) : List ℕ→Meter ℕ
  | [] => ⟨0,1⟩
  | a::as =>
    if v=a then ⟨0,1⟩ else let t := findIndex v as; ⟨t.value+1,t.work+2⟩

private theorem index_spec (keys : List ℕ) (v : ℕ) :
    (findIndex v keys).value=keys.idxOf v ∧ (findIndex v keys).work≤2*keys.length+1 := by
  induction keys with
  | nil => simp [findIndex]
  | cons a keys ih =>
    by_cases eq : a=v
    · simp [findIndex,List.idxOf_cons,eq]
    · simp [findIndex,List.idxOf_cons,eq,Ne.symm eq,ih.1]
      omega

private def locate (keys : List ℕ) (v : ℕ) : Meter (Option (Fin keys.length)) :=
  let j := findIndex v keys
  ⟨if h : j.value<keys.length then some ⟨j.value,h⟩ else none,j.work+keys.length+2⟩

private theorem locate_value (keys : List ℕ) (v : ℕ) : (locate keys v).value=slot keys v := by
  simp [locate,slot,(index_spec keys v).1]

private def rowMeter (keys : List ℕ) : CNF.Clause ℕ→Meter (CNF.Clause (Fin keys.length))
  | [] => ⟨[],1⟩
  | (v,b)::tail =>
    let j := locate keys v
    let rest := rowMeter keys tail
    ⟨match j.value with | none=>rest.value | some i=>(i,b)::rest.value,rest.work+j.work+3⟩

private theorem row_value (keys : List ℕ) (c : CNF.Clause ℕ) : (rowMeter keys c).value=row keys c := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    rcases t with ⟨v,b⟩
    cases h : slot keys v <;> simp [rowMeter,locate_value,row,h] at ih ⊢ <;> exact ih

private theorem row_work (keys : List ℕ) (c : CNF.Clause ℕ) :
    (rowMeter keys c).work≤1+c.length*(3*keys.length+6) := by
  induction c with
  | nil => simp [rowMeter]
  | cons t c ih =>
    rcases t with ⟨v,b⟩
    have h := (index_spec keys v).2
    change (rowMeter keys c).work+((findIndex v keys).work+keys.length+2)+3≤
      1+(c.length+1)*(3*keys.length+6)
    rw [Nat.succ_mul c.length]
    omega

private def rowsMeter (keys : List ℕ) : CNF ℕ→Meter (CNF (Fin keys.length))
  | [] => ⟨[],1⟩
  | c::cs =>
    let r := rowMeter keys c
    let t := rowsMeter keys cs
    ⟨r.value::t.value,t.work+r.work+2⟩

private theorem rows_value (keys : List ℕ) (F : CNF ℕ) :
    (rowsMeter keys F).value=F.map (row keys) := by
  induction F with | nil => rfl | cons c F ih => simp [rowsMeter,row_value,ih]

private theorem rows_work (keys : List ℕ) (F : CNF ℕ) :
    (rowsMeter keys F).work≤1+3*F.length+literals F*(3*keys.length+6) := by
  induction F with
  | nil => simp [rowsMeter,literals]
  | cons c F ih =>
    have r := row_work keys c
    change (rowsMeter keys F).work+(rowMeter keys c).work+2≤
      1+3*(F.length+1)+(c.length+literals F)*(3*keys.length+6)
    rw [Nat.add_mul]
    omega

def packNames (F : CNF ℕ) : Meter Packed :=
  let scan := namesMeter F
  let names := unique scan.value
  let content := rowsMeter names.value F
  ⟨⟨names.value,content.value⟩,scan.work+names.work+content.work⟩

theorem packNames_value (F : CNF ℕ) : (packNames F).value=SpectralRawFormula.pack F := by
  let k := (unique (namesMeter F).value).value
  have keyEq : k=SpectralRawFormula.names F := by simp [k,names_value,unique_value,SpectralRawFormula.names]
  exact (congrArg (Packed.mk k) (rows_value k F)).trans
    (congrArg (fun names=>Packed.mk names (F.map (row names))) keyEq)

theorem packNames_work (F : CNF ℕ) (L : ℕ) (clauses : F.length≤L) (entries : literals F≤L) :
    (packNames F).work≤16*(L+1)^2 := by
  let keys := (occurrences F).dedup
  have bound : keys.length≤L := by
    exact (List.dedup_sublist _).length_le.trans ((occurs_length F) ▸ entries)
  have repeated := (unique_work (occurrences F)).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right ((occurs_length F) ▸ entries) 1) 2)
  have indexed := rows_work keys F
  have area := Nat.mul_le_mul entries (Nat.add_le_add_right (Nat.mul_le_mul_left 3 bound) 6)
  have keyEq : (unique (namesMeter F).value).value=keys := by simp [keys,names_value,unique_value]
  have sameWork := congrArg (fun k=>(rowsMeter k F).work) keyEq
  simp only [packNames,names_value,names_work]
  rw [show (rowsMeter (unique (namesMeter F).value).value F).work=(rowsMeter keys F).work from sameWork]
  change 1+3*literals F+2*F.length+(unique (occurrences F)).work+(rowsMeter keys F).work≤_
  nlinarith only [repeated,indexed,clauses,entries,area,Nat.zero_le L,Nat.zero_le (L*L)]

def parsePacked (w : Word) : Meter (Option Packed) :=
  let p := parseNames w
  match p.value with
  | none => ⟨none,p.work+1⟩
  | some F => let q := packNames F; ⟨some q.value,p.work+q.work+1⟩

theorem parsePacked_value (w : Word) : (parsePacked w).value=SpectralRawFormula.parse w := by
  cases h : HistoryCNF.parse w <;> simp [parsePacked,parseNames_value,h,packNames_value,SpectralRawFormula.parse]

private theorem raw_shape (w : Word) (F : CNF ℕ) (ok : HistoryCNF.parse w=some F) :
    F.length≤w.length ∧ literals F≤w.length := by
  have hit : SpectralRawFormula.parse w=some (SpectralRawFormula.pack F) := by simp [SpectralRawFormula.parse,ok]
  have h := (SpectralRawFormula.parse_budget w _ hit).2
  rw [SpectralRawFormula.clause_shape] at h
  change 1+2*(F.map _).length+3*literals F≤w.length at h
  rw [List.length_map] at h
  omega

theorem parsePacked_work (w : Word) : (parsePacked w).work≤35*(w.length+1)^3 := by
  have p := parseNames_work w
  cases h : HistoryCNF.parse w with
  | none =>
    simp only [parsePacked,parseNames_value,h]
    have pos : 0<(w.length+1)^3 := by positivity
    omega
  | some F =>
    obtain ⟨rows,bits⟩ := raw_shape w F h
    have q := packNames_work F w.length rows bits
    simp only [parsePacked,parseNames_value,h]
    nlinarith [Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]

end PhysicalPnp.ClauseLocalBlocks
