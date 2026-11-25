import PhysicalPnp.AnchoredPhaseGrid

/-! Adjacent sites forced off determine the unpinned phase. Two further
occupied sites then fit precisely when they are disjoint from those negative
pins and from each other's neighbor relation. -/
namespace PhysicalPnp.AnchoredPhaseGrid.Pins

open Std.Sat (CNF)
open GridWitnessOrder (Site Adj Independent)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

def attach (a b c d : Site m) (F : CNF (Var m)) : CNF (Var m) :=
  [(site a,false)] :: [(site b,false)] :: [(site c,true)] :: [(site d,true)] :: F

def word (a b c d : Site m) := HistoryCNF.serialize (attach a b c d (formula m))

theorem parsed (a b c d : Site m) : HistoryCNF.parse (word a b c d)=
    some ((attach a b c d (formula m)).relabel Fin.val) := HistoryCNF.parse_serialize _

theorem attach_eval (a b c d : Site m) (F : CNF (Var m)) (x : Var m → Bool) :
    (attach a b c d F).eval x=true ↔ x (site a)=false ∧ x (site b)=false ∧
      x (site c)=true ∧ x (site d)=true ∧ F.eval x=true := by
  simp [attach,CNF.Clause.eval]

theorem force_phase (x : Var m → Bool) (a b : Site m) (edge : Adj a b)
    (offA : x (site a)=false) (offB : x (site b)=false) (ok : (formula m).eval x=true) : x (phase m)=true := by
  cases ph:x (phase m)
  · exact False.elim ((eval_iff m x).mp ok a b edge (by simp [offA,offB,ph]))
  · rfl

private def lamps (c d : Site m) (j : Site m) := decide (j=c ∨ j=d)

private theorem independent_pair (c d : Site m) (apart : ¬Adj c d) : Independent (lamps c d) := by
  rintro i j edge ⟨onI,onJ⟩
  obtain rfl | rfl := of_decide_eq_true onI <;> obtain rfl | rfl := of_decide_eq_true onJ
  · exact GridWitnessOrder.adj_irrefl _ edge
  · exact apart edge
  · exact apart (GridWitnessOrder.adj_symm edge)
  · exact GridWitnessOrder.adj_irrefl _ edge

theorem sat (a b c d : Site m) (edge : Adj a b) : HistoryCNF.BinarySAT (word a b c d) ↔
    a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ ¬Adj c d := by
  rw [word,HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨x,model⟩
    obtain ⟨ha,hb,hc,hd,base⟩:=(attach_eval ..).mp model
    have ph:=force_phase x a b edge ha hb base
    have distinct (j k : Site m) (off : x (site j)=false) (on_ : x (site k)=true) : j≠k := by
      rintro rfl;rw [off] at on_;contradiction
    exact ⟨distinct a c ha hc,distinct a d ha hd,distinct b c hb hc,distinct b d hb hd,
      fun h=>(eval_iff m x).mp base c d h (by simp [hc,hd,ph])⟩
  · rintro ⟨ac,ad,bc,bd,apart⟩
    refine ⟨assignment true (lamps c d),(attach_eval ..).mpr ?_⟩
    exact ⟨by simp [lamps,ac,ad],by simp [lamps,bc,bd],by simp [lamps],by simp [lamps],
      (section_true _).mpr (independent_pair c d apart)⟩

private def point (k : ℕ) (r c : Fin 3) : Site (k+3) :=
  (⟨r.val,by omega⟩,⟨c.val,by omega⟩)

def matched (k : ℕ) (compatible : Bool) :=
  word (point k 1 0) (point k 1 1) (point k 0 0) (point k 0 (if compatible then 2 else 1))

theorem matched_sat (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (matched k b) ↔ b=true := by
  have edge : Adj (point k 1 0) (point k 1 1) := .inl ⟨rfl,.inl rfl⟩
  unfold matched; rw [sat _ _ _ _ edge]
  cases b <;> simp [GridWitnessOrder.Adj,GridWitnessOrder.Next,point,
    show ((2 : Fin 3) : ℕ)=2 by rfl]
  intro eq; have rows:=congrArg (fun p : Site (k+3)=>p.1.val) eq
  change 1=0 at rows; contradiction

private def token (i : ℕ) (s : Bool) : Word := true :: frame emitLiteral [(i,s)]

private theorem spelling (a b c d : Site m) : word a b c d=
    token (site a).val false ++ token (site b).val false ++ token (site c).val true ++
      token (site d).val true ++ file m := by
  simp only [word,attach,HistoryCNF.serialize,file,CNF.relabel,CNF.Clause.relabel,List.map_cons,List.map_nil,
    emitFormula,frame,token,List.cons_append,List.nil_append,List.append_assoc]

/-- The final address is either 2 or 3. All other binary digits, including
all clause signs, agree on the true and false decisions. -/
theorem one_bit (k : ℕ) : ∃ front back : Word,matched k true=front++[true]++back ∧
    matched k false=front++[false]++back := by
  let first := token (site (point k 1 0)).val false ++ token (site (point k 1 1)).val false ++
    token (site (point k 0 0)).val true
  have address (j : Fin 3) : (site (point k 0 j)).val=j.val+1 := by
    simp [site,point,GridWitnessOrder.number,finProdFinEquiv]
  have source (b : Bool) : matched k b=first++token (if b then 3 else 2) true++file (k+3) := by
    cases b <;> simp [matched,spelling,first,address,show ((2 : Fin 3) : ℕ)=2 by rfl]
  have bits2 : Nat.bits 2=[false,true] := by simpa only [Nat.one_bits] using Nat.bit0_bits 1 (by decide)
  have bits3 : Nat.bits 3=[true,true] := by simpa only [Nat.one_bits] using Nat.bit1_bits 1
  refine ⟨first++[true,true,true,true],[true,true,false,false]++file (k+3),?_,?_⟩
  · rw [source];simp [List.append_assoc,token,frame,emitLiteral,bits3]
  · rw [source];simp [List.append_assoc,token,frame,emitLiteral,bits2]

theorem matched_length (k : ℕ) : (matched k true).length=(matched k false).length := by
  obtain ⟨front,back,yes,no⟩:=one_bit k;simp [yes,no]

theorem length_bound (a b c d : Site m) : (word a b c d).length ≤
    1+(2*(m*m+1).size+3)*(16*m*(m-1)+8) := by
  have count : LocalCNF.records (attach a b c d (formula m))=16*m*(m-1)+8 := by
    change 2+(2+(2+(2+LocalCNF.records (formula m))))=_;rw [records];omega
  simpa only [word,count] using HistoryCNF.serialize_length (attach a b c d (formula m))

end PhysicalPnp.AnchoredPhaseGrid.Pins
