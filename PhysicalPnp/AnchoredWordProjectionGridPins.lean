import PhysicalPnp.AnchoredWordProjectionPins

/-! Two physical decisions on the very same grid. Forcing two vertices to
be occupied is compatible exactly when no edge joins them. In a growing
matched pair the original raw files differ at just one address digit. -/
namespace PhysicalPnp.AnchoredWordProjection.Pins

open Std.Sat (CNF)
open GridWitnessOrder (Site Adj Independent number formula)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

def word (a b : Site m) := HistoryCNF.serialize (attach (number m a) (number m b) (formula m))

theorem parsed (a b : Site m) : HistoryCNF.parse (word a b) =
    some (attach (number m a).val (number m b).val ((formula m).relabel Fin.val)) :=
  HistoryCNF.parse_serialize _

theorem sat (a b : Site m) : HistoryCNF.BinarySAT (word a b) ↔ ¬Adj a b := by
  rw [word,HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨x,yes⟩ edge
    obtain ⟨one,two,ok⟩ := (attach_eval ..).mp yes
    exact (GridWitnessOrder.eval_iff m x).mp ok a b edge ⟨one,two⟩
  · intro clear
    let x (i : Fin (m*m)) := decide (i=number m a ∨ i=number m b)
    have value (j : Site m) : x (number m j)=true ↔ j=a ∨ j=b := by simp [x]
    refine ⟨x,(attach_eval ..).mpr ⟨(value _).mpr (.inl rfl),(value _).mpr (.inr rfl),?_⟩⟩
    apply (GridWitnessOrder.eval_iff m x).mpr
    rintro j k edge ⟨hj,hk⟩
    rcases (value _).mp hj with rfl | rfl <;> rcases (value _).mp hk with rfl | rfl
    · exact GridWitnessOrder.adj_irrefl _ edge
    · exact clear edge
    · exact clear (GridWitnessOrder.adj_symm edge)
    · exact GridWitnessOrder.adj_irrefl _ edge

theorem grid_pinned (h : ℕ) (a b : Site m) :
    amplitudes h (word a b)=some (if Adj a b then [2,2,2] else [2,-2,2]) := by
  have neg := (unate_relabel (formula m) Fin.val (fun _=>false)).mpr (grid_unate m)
  rcases negative_amplitudes h (word a b) _ _ _ (parsed a b) neg with ⟨yes,out⟩ | ⟨no,out⟩
  · simpa only [if_neg ((sat a b).mp yes)] using out
  · have edge : Adj a b := by by_contra absent; exact no ((sat a b).mpr absent)
    simpa only [if_pos edge] using out

private def top (m : ℕ) (j : Fin 4) : Site (m+4) := (0,⟨j.val,by omega⟩)

private theorem address (m : ℕ) (j : Fin 4) : (number (m+4) (top m j)).val=j.val := by
  simp [number,top,finProdFinEquiv]

def matched (m : ℕ) (compatible : Bool) := word (top m 1) (top m (if compatible then 3 else 2))

private theorem neighbor (m : ℕ) : Adj (top m 1) (top m 2) := by
  left;exact ⟨rfl,.inl rfl⟩
private theorem distant (m : ℕ) : ¬Adj (top m 1) (top m 3) := by
  simp [GridWitnessOrder.Adj,GridWitnessOrder.Next,top,show ((3 : Fin 4) : ℕ)=3 by rfl]

theorem matched_sat (m : ℕ) (b : Bool) : HistoryCNF.BinarySAT (matched m b) ↔ b=true := by
  cases b <;> simp [matched,sat,neighbor,distant]

theorem matched_amplitudes (m h : ℕ) (b : Bool) :
    amplitudes h (matched m b)=some (if b then [2,-2,2] else [2,2,2]) := by
  cases b <;> simp [matched,grid_pinned,neighbor,distant]

private def unitPrefix (v : ℕ) : Word := true :: frame emitLiteral [(v,true)]

private theorem spelling (a b : Site m) : word a b =
    unitPrefix (number m a).val ++ unitPrefix (number m b).val ++ GridWitnessOrder.file m := by
  simp only [word,attach,HistoryCNF.serialize,GridWitnessOrder.file,CNF.relabel,CNF.Clause.relabel,
    List.map_cons,List.map_nil,emitFormula,frame,unitPrefix,List.cons_append,List.nil_append,List.append_assoc]

/-- The pulse program sees real equal-length raw files with a single address
bit flipped in the second pin. The ordinary grid suffix is identical. -/
theorem one_bit (m : ℕ) : ∃ before after : Word,
    matched m true=before++[true]++after ∧ matched m false=before++[false]++after ∧
    before.length+1+after.length=(GridWitnessOrder.file (m+4)).length+16 := by
  let tail := GridWitnessOrder.file (m+4)
  let P := unitPrefix 1
  have source (b : Bool) : matched m b = P++unitPrefix (if b then 3 else 2)++tail := by
    cases b <;> simp [matched,spelling,address,P,tail,show ((3 : Fin 4) : ℕ)=3 by rfl]
  have bits2 : Nat.bits 2=[false,true] := by simpa only [Nat.one_bits] using Nat.bit0_bits 1 (by decide)
  have bits3 : Nat.bits 3=[true,true] := by simpa only [Nat.one_bits] using Nat.bit1_bits 1
  refine ⟨P++[true,true,true,true],[true,true,false,false]++tail,?_,?_,?_⟩
  · rw [source]; simp [List.append_assoc,unitPrefix,frame,emitLiteral,bits3]
  · rw [source]; simp [List.append_assoc,unitPrefix,frame,emitLiteral,bits2]
  · have size : P.length=7:=by simp [P,unitPrefix,frame,emitLiteral]
    simp [tail,size];omega

end PhysicalPnp.AnchoredWordProjection.Pins
