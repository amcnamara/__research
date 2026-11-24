import PhysicalPnp.QuantumRawParityDegree
import PhysicalPnp.HistoryCNF

/-! A chain of signed equality or inequality constraints, exposed as ordinary
binary clauses on consecutive sites. Its two endpoint units impose odd parity
of the m independent edge signs. A symbolic copy of the actual serializer
records the single input bit (if any) supplying every physical address. -/
namespace PhysicalPnp.QuantumRawParity
open Std.Sat (CNF)
open ClauseOverlapLadder (total)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

inductive Source (m : ℕ) where
  | fixed (b : Bool)
  | literal (i : Fin m) (inverted : Bool)
  deriving DecidableEq

def Source.read (p : Source m) (x : Bits m) := match p with
  | .fixed b => b
  | .literal i inverted => x i ^^ inverted

theorem Source.localBit (p : Source m) : ∃s : Finset (Fin m),s.card≤1 ∧ Depends s p.read := by
  cases p with
  | fixed b => exact ⟨∅,by simp,fun _ _ _=>rfl⟩
  | literal i inverted => exact ⟨{i},by simp,fun x y h=>congrArg (· ^^ inverted) (h i (by simp))⟩

abbrev Symbolic (m v : ℕ) := List (List (Fin v × Source m))

def edges (i : Fin m) : Symbolic m (m+1) := [
    [(i.castSucc,.fixed true),(i.succ,.literal i false)],
    [(i.castSucc,.fixed false),(i.succ,.literal i true)] ]

def rows (m : ℕ) : Symbolic m (m+1) :=
  [[(0,.fixed false)]]++(List.finRange m).flatMap edges++[[(Fin.last m,.fixed true)]]

def instantiate (x : Bits m) (F : Symbolic m v) : CNF (Fin v) :=
  F.map (List.map (fun (i,b)=>(i,b.read x)))

def chain (x : Bits m) := instantiate x (rows m)
def word (x : Bits m) := HistoryCNF.serialize (chain x)

private theorem edge_ok (x : Bits m) (y : Bits (m+1)) (i : Fin m) :
    (instantiate x (edges i)).eval y=true ↔ y i.succ=(y i.castSucc ^^ x i) := by
  cases h : x i <;> cases a : y i.castSucc <;> cases b : y i.succ <;>
    simp [instantiate,edges,Source.read,CNF.eval,CNF.Clause.eval,a,b,h,Bool.xor]

theorem chain_ok (x : Bits m) (y : Bits (m+1)) : (chain x).eval y=true ↔
    ClauseOverlapLadder.Chain (fun _=>false) x y := by
  have interior (is : List (Fin m)) :
      (instantiate x (is.flatMap edges)).eval y=true ↔ ∀i∈is,y i.succ=(y i.castSucc ^^ x i) := by
    induction is with
    | nil => simp [instantiate,CNF.eval]
    | cons i is ih =>
      change ((instantiate x (edges i))++(instantiate x (is.flatMap edges))).eval y=true ↔ _
      rw [CNF.eval_append,Bool.and_eq_true,edge_ok,ih,List.forall_mem_cons]
  have beginVal : (instantiate x ([[(0,.fixed false)]] : Symbolic m (m+1))).eval y=(!y 0) := by
    simp [instantiate,Source.read,CNF.eval,CNF.Clause.eval]
  have endVal : (instantiate x ([[(Fin.last m,.fixed true)]] : Symbolic m (m+1))).eval y=y (Fin.last m) := by
    simp [instantiate,Source.read,CNF.eval,CNF.Clause.eval]
  have app (F G : Symbolic m (m+1)) : instantiate x (F++G)=instantiate x F++instantiate x G := List.map_append
  simp only [chain,rows,app,CNF.eval_append,Bool.and_eq_true,beginVal,endVal,interior,List.mem_finRange,
    true_imp_iff,ClauseOverlapLadder.Chain,ClauseOverlapLadder.next,Bool.xor_false,Bool.not_eq_true']
  tauto

theorem decision (x : Bits m) : HistoryCNF.binarySATLanguage (word x)=total x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,word,HistoryCNF.serialize_sat_iff]
  simp only [chain_ok,ClauseOverlapLadder.chain_projection,ClauseOverlapLadder.total_false]
  cases total x <;> decide

private def writeFrame (emit : A→List (Source m)) : List A→List (Source m)
  | [] => [.fixed false]
  | a::as => .fixed true::(emit a++writeFrame emit as)
private def literal (p : Fin v×Source m) : List (Source m) :=
  p.2::writeFrame (fun b=>[.fixed b]) p.1.val.bits

def layout (m : ℕ) := writeFrame (writeFrame literal) (rows m)

private theorem frame_map (x : Bits m) (emit : A→List (Source m)) (raw : A→Word) (as : List A)
    (each : ∀a,(emit a).map (Source.read · x)=raw a) :
    (writeFrame emit as).map (Source.read · x)=frame raw as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [writeFrame,frame,List.map_cons,List.map_append,each,ih]; rfl

private theorem frame_comp (f : A→B) (g : B→Word) (as : List A) :
    frame g (as.map f)=frame (g∘f) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [frame,ih]

theorem spelling (x : Bits m) : (layout m).map (Source.read · x)=word x := by
  let tag (l : Fin (m+1)×Source m) := (l.1.val,l.2.read x)
  have bits (l : Fin (m+1)×Source m) : (literal l).map (Source.read · x)=emitLiteral (tag l) := by
    simp only [literal,List.map_cons,emitLiteral,tag]
    exact congrArg (_::·) (frame_map x (fun b=>[Source.fixed b]) (fun b=>[b]) _ (fun _=>rfl))
  have cl (c : List (Fin (m+1)×Source m)) : (writeFrame literal c).map (Source.read · x)=frame emitLiteral (c.map tag) := by
    rw [frame_comp]
    exact frame_map x literal (emitLiteral∘tag) c bits
  rw [layout,frame_map x _ _ _ cl,word,HistoryCNF.serialize,chain,instantiate,CNF.relabel,emitFormula]
  simp only [List.map_map,frame_comp,Function.comp_def,CNF.Clause.relabel,tag]

theorem fixed_length (x : Bits m) : (word x).length=(layout m).length := by rw [←spelling]; simp

def physical (x : Bits m) (i : Fin (layout m).length) := ((layout m).get i).read x

theorem physical_get (x : Bits m) (i : Fin (layout m).length) :
    physical x i=(word x).get (i.cast (fixed_length x).symm) := by
  have eq := congrArg (fun s : Word=>s[i.val]?) (spelling x)
  change ((layout m).map (Source.read · x))[i.val]?=(word x)[i.val]? at eq
  have within : i.val<(word x).length := i.isLt.trans_le (fixed_length x).ge
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,List.getElem?_eq_getElem within] at eq
  exact Option.some.inj eq

theorem physical_local (m : ℕ) (i : Fin (layout m).length) :
    ∃s : Finset (Fin m),s.card≤1 ∧ Depends s (fun x=>physical x i) := ((layout m).get i).localBit

theorem record_count (x : Bits m) : LocalCNF.records (chain x)=6*m+4 := by
  have contributions (is : List (Fin m)) :
      LocalCNF.records (instantiate x (is.flatMap edges))=6*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change 3+(3+LocalCNF.records (instantiate x (is.flatMap edges)))=6*(is.length+1)
      omega
  change LocalCNF.records (instantiate x (rows m))=_
  simp only [rows,instantiate,List.map_append,LocalCNF.records,List.map_append,List.sum_append]
  change (2+LocalCNF.records (instantiate x ((List.finRange m).flatMap edges)))+2=_
  rw [contributions,List.length_finRange]
  omega

theorem raw_size (x : Bits m) : (word x).length≤1+(2*(m+1).size+3)*(6*m+4) := by
  simpa only [word,record_count] using HistoryCNF.serialize_length (chain x)

end PhysicalPnp.QuantumRawParity
