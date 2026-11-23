import PhysicalPnp.EqualityChainCut
import PhysicalPnp.WarmEqualityChainSize

/-! A gate/variable-addressed mask on the exact numbered selector network.
The uniform rule looks only at the role of a spin, its gate port, literal
position and whether a guard belongs to one of the two boundary clauses. -/

namespace PhysicalPnp.EqualityChainCut
open LocalReferenceSpin (Formula Spin Factor ClauseId)
open PlanarVerifierReadout (rows columns spinIndex factorIndex)
open WarmEqualityChain (formula link)
open private partialOr from PhysicalPnp.LocalReferenceSpin

/-- An addressed logical data spin or gauge spin in the actual selector source. -/
inductive Name (F : Formula d)
  | horizontal (row : Spin F) (column : Fin (columns F+1))
  | vertical (row : Fin (rows F+1)) (gate : Factor F) (port : Fin 3)
  | gauge (row : Fin (rows F+1)) (column : Fin (columns F+1))

def location (F : Formula d) : Name F ≃ IsingGaugeGrid.Vertex F where
  toFun
    | .horizontal i c => .inl (.horizontal (spinIndex F i) c)
    | .vertical r f k => .inl (.vertical r (factorIndex F f) k)
    | .gauge r c => .inr (r,c)
  invFun
    | .inl (.horizontal i c) => .horizontal ((spinIndex F).symm i) c
    | .inl (.vertical r j k) => .vertical r ((factorIndex F).symm j) k
    | .inr (r,c) => .gauge r c
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with (_|_)|⟨r,c⟩ <;> simp

private def Short (c : Std.Sat.CNF.Clause α) :=
  (∃ l,c=[l]) ∨ ∃ i j b,c=[(i,b),(j,!b)]

private theorem links_short {c : Std.Sat.CNF.Clause (Fin (n+1))}
    (h : c∈LocalCNF.each (fun i : Fin n => link i)) : ∃ i j b,c=[(i,b),(j,!b)] := by
  obtain ⟨l,hl,hc⟩ := List.mem_flatten.mp h
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp hl
  subst l
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl <;> exact ⟨_,_,_,rfl⟩

private theorem chain_short (n : ℕ) (b : Bool) (c : ClauseId (formula n b)) : Short ((formula n b)[c]) := by
  have he := List.getElem_mem (l:=formula n b) c.isLt
  change (formula n b)[c]∈[[(0,true)],[(Fin.last n,b)]]++LocalCNF.each (fun i : Fin n => link i) at he
  rcases List.mem_append.mp he with hh|hh
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with h|h <;> exact .inl ⟨_,h⟩
  · exact .inr (links_short hh)

private theorem unit_at (n : ℕ) (b : Bool) (c : ClauseId (formula n b)) :
    (((formula n b)[c]).length==1) = decide (c.val<2) := by
  obtain ⟨i,hi⟩ := c
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      have less : i < (LocalCNF.each (fun i : Fin n => link i)).length := by
        simp only [formula,List.cons_append,List.nil_append,List.length_cons] at hi
        omega
      obtain ⟨_,_,_,h⟩ := links_short (List.getElem_mem (l:=LocalCNF.each (fun i : Fin n => link i)) less)
      change (((LocalCNF.each (fun i : Fin n => link i))[i]).length==1) = false
      rw [h]
      rfl

private theorem prefix_delta (c : Std.Sat.CNF.Clause α) (h : Short c) (k : ℕ) (hk : k≤c.length) :
    ((c.take k).any (fun l => false==l.2) ^^ (c.take k).any (fun l => true==l.2)) = (k==1) := by
  rcases h with ⟨⟨i,b⟩,rfl⟩ | ⟨i,j,b,rfl⟩
  · change k≤1 at hk
    interval_cases k <;> cases b <;> rfl
  · change k≤2 at hk
    interval_cases k <;> cases b <;> rfl

def rowMark (F : Formula d) : Spin F → Bool
  | .inl _ | .inr (.inl _) => true
  | .inr (.inr x) => x.2.val==1

private theorem row_delta (n : ℕ) (b : Bool) (s : Spin (formula n b)) :
    (LocalReferenceSpin.extend (formula n b) false (fun _ => false) s ^^
      LocalReferenceSpin.extend (formula n b) true (fun _ => true) s) = rowMark _ s := by
  rcases s with sw | (wire | ⟨c,k⟩)
  · rfl
  · rfl
  · exact prefix_delta _ (chain_short n b c) _ (Nat.le_of_lt_succ k.isLt)

def gateMark (f : Factor F) (k : Fin 3) : Bool :=
  match f with
  | .switchBond .. | .wireBond .. | .lock .. => decide (k.val<2)
  | .seed .. => false
  | .gate o => if k=0 then o.2.val==1 else if k=1 then true else o.2.val==0
  | .guard c => (k==0) || ((k==1) && decide (c.val<2))

private theorem port_mark (n : ℕ) (b : Bool) (f : Factor (formula n b)) (k : Fin 3) :
    ((PlanarVerifierReadout.slot (formula n b) f k).map (rowMark _)).getD false = gateMark f k := by
  cases f with
  | switchBond j | wireBond i j | lock i | seed c => fin_cases k <;> rfl
  | gate o =>
    obtain ⟨c,j⟩ := o
    fin_cases k <;> simp [PlanarVerifierReadout.slot,LocalReferenceSpin.sites,LocalReferenceSpin.acc,LocalReferenceSpin.socket,
      LocalReferenceSpin.wire,rowMark,gateMark]
  | guard c =>
    fin_cases k
    · rfl
    · exact unit_at n b c
    · rfl

private theorem vertical_state (F : Formula d) (b : Bool) (a : Fin d→Bool) (r : Fin (rows F+1)) (f : Factor F) (k : Fin 3) :
    dataState F b a (.vertical r (factorIndex F f) k) =
      ((PlanarVerifierReadout.slot F f k).map (LocalReferenceSpin.extend F b a)).getD false := by
  change (((PlanarVerifierReadout.slot F ((factorIndex F).symm (factorIndex F f)) k).map (spinIndex F)).elim false
    (rowBits F b a)) = _
  rw [Equiv.symm_apply_apply]
  cases h : PlanarVerifierReadout.slot F f k <;> simp [rowBits]

def named (F : Formula d) : Name F → Bool
  | .horizontal i _ => rowMark F i
  | .vertical _ f k => gateMark f k
  | .gauge .. => false

/-- Every logical source address of the actual numbered verifier has this
public value. The equality holds for both boundary signs, even when the
candidate costs two extra physical units. -/
theorem named_correct (n : ℕ) (b : Bool) (u : Name (formula n b)) : let F := formula n b
    sourceCandidate F (fun _ => true) (IsingSelectorRecords.vertex F (location F u)) = named F u := by
  dsimp only
  simp only [sourceCandidate,SignedCut.flip,SignedCutQuotientExamples.standbySource,Function.comp_apply,
    Equiv.symm_apply_apply,inactive_state]
  cases u with
  | gauge r c => rfl
  | horizontal i c =>
    simp only [location,Equiv.coe_fn_mk,gaugeState,IsingGaugeGrid.frame,IsingGaugeGrid.flipBit,
      Bool.false_eq_true,if_false,dataState,PlanarSpinGrid.extend,rowBits,Equiv.symm_apply_apply,named]
    exact row_delta n b i
  | vertical r f k =>
    simp only [location,Equiv.coe_fn_mk,gaugeState,IsingGaugeGrid.frame,IsingGaugeGrid.flipBit,
      Bool.false_eq_true,if_false,named,vertical_state]
    rw [← port_mark n b f k]
    cases h : PlanarVerifierReadout.slot (formula n b) f k with
    | none => rfl
    | some s => exact row_delta n b s

end PhysicalPnp.EqualityChainCut
