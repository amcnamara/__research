import PhysicalPnp.AnchoredWordCNFRaw
import PhysicalPnp.ClauseLocalBlocksPack

/-! Indexed work for materializing the forbidden words. The capped expansion
runs only after the whole span has passed the clash and wildcard tests.
A linked-list tail is expanded once and shared with both possible bits.
The input parser counts word operations on numeric names. -/
namespace PhysicalPnp.AnchoredWordCNF.Work

open Std.Sat
open AnchoredWord (Ban)
open ClauseEnergyPolynomial (Meter)

def countBound (cs : List Cell) (h : ℕ) (ok : cs.count .free≤h) : (expand cs).length≤2^h := by
  rw [expand_length];split <;> first | exact Nat.zero_le _ | exact Nat.pow_le_pow_right (by decide) ok

def expandReport : List Cell→Meter (List (List Bool))
  | []=>⟨[[]],1⟩
  | .clash::_=>⟨[],1⟩
  | .fixed b::cs=>
    let t:=expandReport cs
    ⟨t.value.map (b::·),t.work+2*t.value.length+1⟩
  | .free::cs=>
    let t:=expandReport cs
    ⟨t.value.map (false::·)++t.value.map (true::·),t.work+5*t.value.length+1⟩

theorem expansion_value (cs : List Cell) : (expandReport cs).value=expand cs := by
  induction cs with | nil=>rfl | cons c cs ih=>cases c <;> simp [expandReport,expand,ih]

theorem expansion_work (cs : List Cell) (h : ℕ) (ok : cs.count .free≤h) :
    (expandReport cs).work≤7*(cs.length+1)*2^h := by
  have pos : 0<2^h:=by positivity
  induction cs with
  | nil=>simp [expandReport];omega
  | cons c cs ih=>
    have tail : cs.count .free≤h:=by
      exact List.count_le_count_cons.trans ok
    have size:=countBound cs h tail
    have past:=ih tail
    cases c <;> simp only [expandReport,expansion_value,List.length_cons]
    all_goals nlinarith

private def scan (a : Fin n×Bool) : Clause n→Meter Bool
  | []=>⟨false,0⟩
  | x::xs=>if x=a then ⟨true,1⟩ else let r:=scan a xs;⟨r.value,r.work+1⟩

private theorem scan_eq (a : Fin n×Bool) (c : Clause n) : (scan a c).value=c.contains a := by
  induction c with
  | nil=>rfl
  | cons x xs ih=>by_cases eq:x=a
                  · subst x;simp [scan]
                  · simp [scan,eq,Ne.symm eq,ih]

private theorem scan_le (a : Fin n×Bool) (c : Clause n) : (scan a c).work≤c.length := by
  induction c with
  | nil=>rfl
  | cons x xs ih=>by_cases eq:x=a <;> simp [scan,eq];omega

def classify (c : Clause n) : List (Fin n)→Meter (List Cell)
  | []=>⟨[],1⟩
  | i::is=>
    let f:=scan (i,false) c
    let t:=scan (i,true) c
    let tail:=classify c is
    let mode:=match f.value,t.value with
      | true,true=>Cell.clash | true,false=>.fixed true | false,true=>.fixed false | false,false=>.free
    ⟨mode::tail.value,2*f.work+2*t.work+tail.work+3⟩

theorem classify_value (c : Clause n) (is : List (Fin n)) : (classify c is).value=is.map (cell c) := by
  induction is with
  | nil=>rfl
  | cons i ds ih=>
    cases f:c.contains (i,false) <;> cases t:c.contains (i,true) <;>
      simp only [classify,scan_eq,cell,ih,List.map_cons,f,t]

theorem classify_work (c : Clause n) (is : List (Fin n)) : (classify c is).work≤1+is.length*(4*c.length+3) := by
  induction is with
  | nil=>simp [classify]
  | cons i is ih=>
    have a:=scan_le (i,false) c
    have b:=scan_le (i,true) c
    simp only [classify,List.length_cons];nlinarith only [a,b,ih]

def frontFee (n m : ℕ) := 10*(n+1)*(m+1)
def rowBound (n m h : ℕ) := 2*frontFee n m+(7*(n+1)+3)*2^h+4

def row (h : ℕ) (c : Clause n) : Meter (Option (List Ban)) :=
  let occ:=classify c (positions c)
  let front:=occ.work+frontFee n c.length
  if Cell.clash∈occ.value then ⟨some [],front⟩
  else if occ.value.count .free≤h then
    let exp:=expandReport occ.value
    let stop:=hi c
    ⟨some (exp.value.map (Ban.mk stop)),front+exp.work+2*exp.value.length+1⟩
  else ⟨none,front⟩

theorem row_value (h : ℕ) (c : Clause n) : (row h c).value=clause h c := by
  simp only [row,clause,slots,classify_value,expansion_value]
  split <;> first | rfl | (split <;> rfl)

theorem row_work (h : ℕ) (c : Clause n) : (row h c).work≤rowBound n c.length h := by
  have len : (positions c).length≤n:=by
    simp only [positions,List.length_ofFn,span];exact (Nat.sub_le ..).trans (hi_le c)
  have s : (slots c).length≤n:=by simpa [slots] using len
  have classify_bound:=(classify_work c (positions c)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
  have paid : (classify c (positions c)).work≤frontFee n c.length:=by
    unfold frontFee;nlinarith only [classify_bound,Nat.zero_le n,Nat.zero_le c.length,Nat.zero_le (n*c.length)]
  have pos : 0<2^h:=by positivity
  have sl : (classify c (positions c)).value=slots c:=classify_value ..
  simp only [row,sl]
  split
  · dsimp;unfold rowBound;omega
  · split
    · rename_i ok
      have ec:=(expansion_work _ _ ok).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 (Nat.add_le_add_right s 1)))
      have count:=countBound _ _ ok
      simp only [expansion_value,rowBound];nlinarith
    · dsimp;unfold rowBound;omega

def rows (h : ℕ) : CNF (Fin n)→Meter (Option (List Ban))
  | []=>⟨some [],1⟩
  | c::cs=>
    let t:=row h c
    match t.value with
    | none=>⟨none,t.work+1⟩
    | some b=>
      let r:=rows h cs
      ⟨r.value.map (b++·),t.work+r.work+b.length+1⟩

theorem rows_value (h : ℕ) (F : CNF (Fin n)) : (rows h F).value=collect h F := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>
    cases a:clause h c <;> cases q:collect h cs <;> simp [rows,collect,row_value,a,ih,q]

def unitFee (L h : ℕ) := rowBound L L h+2^h+1

theorem rows_work (h : ℕ) (F : CNF (Fin n)) (L : ℕ) (names : n≤L) (lengths : ∀c∈F,c.length≤L) :
    (rows h F).work≤1+F.length*unitFee L h := by
  induction F with
  | nil=>simp [rows]
  | cons c cs ih=>
    have clen:=lengths c (by simp)
    have mono : rowBound n c.length h≤rowBound L L h:=by
      unfold rowBound frontFee;gcongr
    have t:=(row_work h c).trans mono
    have r:=ih (fun d hd=>lengths d (by simp [hd]))
    simp only [rows,List.length_cons,Nat.succ_mul]
    cases a:(row h c).value with
    | none=>
      dsimp only
      have fee : rowBound L L h≤unitFee L h:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
      have running:=Nat.zero_le (cs.length*unitFee L h)
      omega
    | some b=>
      have count:=clause_count h c b (by rwa [←row_value])
      dsimp;unfold unitFee at *;omega

def raw (h : ℕ) (w : Word) : Meter (Option Loaded) :=
  let p:=ClauseLocalBlocks.parsePacked w
  match p.value with
  | none=>⟨none,p.work+1⟩
  | some packed=>
    let r:=rows h packed.formula
    ⟨r.value.map (Sigma.mk packed.names.length),p.work+r.work+2⟩

theorem raw_value (h : ℕ) (w : Word) : (raw h w).value=load h w := by
  cases eq:SpectralRawFormula.parse w with
  | none=>simp [raw,load,loadWith,ClauseLocalBlocks.parsePacked_value,eq]
  | some p=>
    have same : p.formula.relabel (1 : Equiv.Perm (Fin p.names.length)).symm=p.formula:=by
      change p.formula.relabel id=p.formula;simp
    cases c:collect h p.formula <;> simp [raw,load,loadWith,ClauseLocalBlocks.parsePacked_value,eq,compile,same,rows_value,c]

def rawBound (L h : ℕ) := 35*(L+1)^3+L*unitFee L h+3

theorem raw_work (h : ℕ) (w : Word) : (raw h w).work≤rawBound w.length h := by
  have parsed:=ClauseLocalBlocks.parsePacked_work w
  cases hp:SpectralRawFormula.parse w with
  | none=>simp only [raw,ClauseLocalBlocks.parsePacked_value,hp,rawBound];omega
  | some p=>
    obtain ⟨names,count,_⟩:=SpectralRawFormula.parameter_bounds w p hp
    have lits:=(SpectralRawFormula.parse_budget w p hp).2
    have sub (c) (hc:c∈p.formula) : c.length≤(p.formula.map List.length).sum:=
      List.le_sum_of_mem (List.mem_map_of_mem hc)
    have cap:=(rows_work h p.formula w.length names (fun c hc=>by have:=sub c hc;omega)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1)
    simp only [raw,ClauseLocalBlocks.parsePacked_value,hp,rawBound];omega

end PhysicalPnp.AnchoredWordCNF.Work
