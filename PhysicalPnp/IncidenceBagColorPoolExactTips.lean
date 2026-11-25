import PhysicalPnp.IncidenceBagColorPoolExactRaw

/-! Write the public matched-file proposals directly, in graph address order.
Each unit/tautology pair has eleven private sites. Only those eleven colors
are inspected at a time. The parser, public unit-sign scans, materialized
sign vector, fixed local inspections and the original pool reader are charged. -/
namespace PhysicalPnp.IncidenceBag.Color.PoolExact.Tips

open SAT SAT.Menu Std.Sat
open private raw_shape from PhysicalPnp.ClauseLocalBlocksPack
open private public_eq from PhysicalPnp.IncidenceBagColorSATMenuMass

private def marks (off : ℕ) (paint : Fin n→Palette) : List ℕ :=
  (List.ofFn (fun i=>if paint i=2 then some (off+i.val) else none)).filterMap id

private theorem join_marks (off : ℕ) (a : Fin n→Palette) (b : Fin m→Palette) :
    marks off (fun i : Fin (n+m)=>Sum.elim a b (finSumFinEquiv.symm i))=marks off a++marks (off+n) b := by
  unfold marks
  rw [List.ofFn_add,List.filterMap_append]
  simp [Nat.add_assoc]

private def localTips (c : CNF.Clause (Fin n)) (a : Bits n) (off : ℕ) : List ℕ :=
  marks off (extendRow c a ∘ (localNumber _).symm)

private def parts (s : Bits n) : List (Fin n)→ℕ→List ℕ
  | [],_=>[]
  | i::rest,off=>localTips (unit i (s i)) s off++localTips (taut i) s (off+4)++parts s rest (off+11)

private theorem bank_cons (c : CNF.Clause (Fin n)) (cs : CNF (Fin n)) (s : Bits n) (off : ℕ) :
    marks off (privateColors (c::cs) s)=localTips c s off++marks (off+(row c).fresh) (privateColors cs s) :=
  join_marks off _ _

private theorem parts_eq (s : Bits n) (is_ : List (Fin n)) (off : ℕ) :
    parts s is_ off=marks off (privateColors (groups is_ s) s) := by
  induction is_ generalizing off with
  | nil=>rfl
  | cons i is_ ih=>
    change _=marks _ (privateColors (unit i (s i)::taut i::groups is_ s) s)
    rw [bank_cons,bank_cons]
    change _=localTips _ _ off++(localTips _ _ (off+4)++marks (off+4+7) _)
    rw [parts,ih,List.append_assoc]

private theorem common_marks (s : Bits n) : marks 0 (commonColor s ∘ (commonNumber n).symm)=[2] := by
  let pairs (i : Fin (n*2)) := bitColor (s (finProdFinEquiv.symm i).1 == ((finProdFinEquiv.symm i).2==1))
  have eq : commonColor s ∘ (commonNumber n).symm=(fun i : Fin (3+n*2)=>Sum.elim id pairs (finSumFinEquiv.symm i)) := by
    funext i
    obtain ⟨j,rfl⟩:=(@finSumFinEquiv 3 (n*2)).surjective i
    cases j <;> simp [Function.comp_def,commonColor,commonNumber,pairs]
  rw [eq,join_marks]
  have different (i : Fin (n*2)) : pairs i≠2 := by
    unfold pairs bitColor;split <;> decide
  simp [marks,different,List.ofFn_succ]

private theorem colors (s : Bits n) : 2::parts s (List.finRange n) (3+n*2)=marks 0 (fromModel (source s) s) := by
  have eq : fromModel (source s) s=(fun i=>Sum.elim (commonColor s ∘ (commonNumber n).symm)
      (privateColors (source s) s) (finSumFinEquiv.symm i)) := by
    funext i
    obtain ⟨j,rfl⟩:=(@finSumFinEquiv (3+n*2) (bank (source s)).fresh).surjective i
    cases j <;> simp [Function.comp_def,fromModel,number]
  rw [eq,join_marks,common_marks,parts_eq,Nat.zero_add]
  rfl

private theorem marks_filter (off : ℕ) (paint : Fin n→Palette) :
    marks off paint=((List.finRange n).filter (fun i=>decide (paint i=2))).map (fun i=>off+i.val) := by
  simp only [marks,List.ofFn_eq_map,List.filterMap_map]
  generalize List.finRange n=is_
  induction is_ with
  | nil=>rfl
  | cons i is_ ih=>by_cases h:paint i=2 <;> simp [h] <;> exact ih

/-- Public formulas are sampled only at singleton rows. Test the row length
by inspecting at most two cons cells, irrespective of the width of a clause. -/
private def unitFlag (i : ℕ) (F : CNF ℕ) : Bool := F.any fun c=>match c with
  | [(j,b)]=>i==j && b
  | _=>false

private theorem flag_eq (F : CNF ℕ) (i : Fin n) : unitFlag i.val F=signs F n i := by
  apply Bool.eq_iff_iff.mpr
  simp only [unitFlag,List.any_eq_true,signs,decide_eq_true_eq]
  constructor
  · rintro ⟨c,mem,hit⟩
    match c with
    | []=>contradiction
    | [(j,b)]=>
      obtain ⟨rfl,rfl⟩:=Bool.and_eq_true_iff.mp hit|>.imp_left beq_iff_eq.mp
      exact mem
    | _::_::_=>contradiction
  · intro mem;exact ⟨_,mem,by simp⟩

private def writeFrom (F : CNF ℕ) (k : ℕ) : List ℕ :=
  let s:=Vector.ofFn (fun i : Fin k=>unitFlag i.val F)
  2::parts s.get (List.finRange k) (3+k*2)

/-- A retained sign vector prevents nested scans inside the private cells.
The bound charges each name equality at up to `L+1` bit inspections. -/
def propose (x : Word) : Work.Job (List ℕ) :=
  let P:=ClauseLocalBlocks.parseNames x
  match P.value with
  | none=>⟨[],P.work+1⟩
  | some F=>
    let k:=F.length/2
    ⟨writeFrom F k,P.work+(F.length+2)+
      (k+1)*(10*(F.length+1)*(x.length+1)+1000)+2⟩

theorem propose_value (s : Bits k) : (propose (file s)).value=Mass.publicTips (file s) := by
  have rows : ((source s).relabel Fin.val).length=2*k := by
    change ((source s).map (CNF.Clause.relabel Fin.val)).length=_
    simpa only [List.length_map,source,List.length_finRange] using (group_sizes (List.finRange k) s).1
  have read : (Vector.ofFn (fun i : Fin k=>unitFlag i.val ((source s).relabel Fin.val))).get=s := by
    funext i;simp [Vector.get,flag_eq,signs_read]
  have parsed : HistoryCNF.parse (file s)=some ((source s).relabel Fin.val):=HistoryCNF.parse_serialize _
  simp only [propose,ClauseLocalBlocks.parseNames_value,parsed]
  rw [rows,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  simp only [writeFrom,read]
  rw [colors,marks_filter,Mass.publicTips,public_eq,raw_board]
  have within (i : Fin (compile (source s)).sites) : i.val<3+13*k:=(source_sizes s).1 ▸ i.isLt
  simp [installed,choice,colorClass,within]

private theorem local_length (c : CNF.Clause (Fin n)) (a : Bits n) (off : ℕ) :
    (localTips c a off).length≤c.length+1+c.length*2 := by
  unfold localTips marks
  exact (List.length_filterMap_le ..).trans_eq List.length_ofFn

private theorem parts_length (s : Bits n) (is_ : List (Fin n)) (off : ℕ) :
    (parts s is_ off).length≤11*is_.length := by
  induction is_ generalizing off with
  | nil=>simp [parts]
  | cons i is_ ih=>
    have u : (localTips (unit i (s i)) s off).length≤4:=local_length ..
    have v : (localTips (taut i) s (off+4)).length≤7:=local_length ..
    have tail:=ih (off+11)
    simp only [parts,List.length_append,List.length_cons];omega

/-- Indexed parser and writer allowance. The eleven local cells use only
constant-size units and pairs, read a stored bit and append at most eleven
names. Terminal names and search costs are accounted for by `raw_result`. -/
def setup (L : ℕ) := 18*(L+1)^3+(L+2)+(L+1)*(10*(L+1)*(L+1)+1000)+2

theorem bounds (x : Word) : (propose x).work≤setup x.length ∧ (propose x).value.length≤11*x.length+1 := by
  have parse_:=ClauseLocalBlocks.parseNames_work x
  cases h:HistoryCNF.parse x with
  | none=>
    simp only [propose,ClauseLocalBlocks.parseNames_value,h,List.length_nil,zero_le,and_true,setup]
    omega
  | some F=>
    have size:=(raw_shape x F h).1
    have half : F.length/2≤x.length:=(Nat.div_le_self ..).trans size
    simp only [propose,ClauseLocalBlocks.parseNames_value,h,setup]
    constructor
    · gcongr
    · unfold writeFrom
      rw [List.length_cons]
      apply Nat.succ_le_succ
      apply (parts_length ..).trans
      simpa using Nat.mul_le_mul_left 11 half

/-- Actual end-to-end indexed polynomial for the old raw reader and this
explicit proposal method on every signed file, with no supplied sign advice. -/
theorem public_polynomial : ∃q : Polynomial ℕ,∀k (s : Bits k),
    (PoolRead.run (file s) (propose (file s))).value=true ∧
    (PoolRead.run (file s) (propose (file s))).work≤q.eval (file s).length := by
  let X:=Polynomial.X (R:=ℕ)
  let p:=18*(X+1)^3+(X+2)+(X+1)*(10*(X+1)*(X+1)+1000)+2+(11*X+1)
  have bounded (x : Word) : (propose x).work≤p.eval x.length ∧ (propose x).value.length≤p.eval x.length := by
    obtain ⟨w,size⟩:=bounds x
    simp [p,X];unfold setup at w;omega
  obtain ⟨q,works⟩:=raw_polynomial propose p bounded
  exact ⟨q,fun _ s=>works (file s) (by rw [propose_value];exact public_valid s)⟩

end PhysicalPnp.IncidenceBag.Color.PoolExact.Tips
