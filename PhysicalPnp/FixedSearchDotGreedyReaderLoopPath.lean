import PhysicalPnp.FixedSearchDotGreedyReaderLoopCount

/-! For every queried numerical site, the leading pin count selects exactly
the complement of its unique witness bit. Only the list of earlier names and
its final zero-name marker matter to this prediction. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width data node row gate products leftRows rightRows)
open private tail_witness from PhysicalPnp.FixedSearchDotWitnessSolve

private theorem total_ofFn (s : Bits n) : (List.ofFn s).foldr Bool.xor false = ClauseOverlapLadder.total s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ]; exact congrArg (s 0 ^^ ·) (ih (Fin.tail s))

theorem node_suffix (a b : Bits n) (k : Fin (n+1)) :
    parity ((List.finRange n).drop k.val) a b = !ParityWitness.witness (products a b) k := by
  induction n with
  | zero =>
    have h : k = 0 := Fin.ext (by have := k.isLt; change k.val = 0; omega)
    rw [h]
    rfl
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.drop_zero, parity, ←List.ofFn_eq_map, total_ofFn,
        ParityWitness.witness, ClauseOverlapLadder.path_first, Bool.not_not]
    | succ k =>
      have head := congrFun (tail_witness (products a b)) k
      change ParityWitness.witness (products a b) k.succ = _ at head
      rw [head, Fin.val_succ, List.finRange_succ_eq_map, List.drop_succ_cons, ← List.map_drop,
        parity, List.map_map]
      exact ih (Fin.tail a) (Fin.tail b) k

theorem prediction_witness (a b : Bits n) (i : Fin (width n)) :
    prediction (List.finRange n) (List.finRange n) a b i.val = !DotWitness.witness a b i := by
  by_cases lo : i.val ≤ n
  · let j : Fin (n+1) := ⟨i.val, by omega⟩
    have addr : node j = i := Fin.ext rfl
    rw [prediction, List.length_finRange, if_pos lo, ← addr, DotWitness.witness, DotWitness.join_node]
    exact node_suffix a b j
  · have good : i.val-n-1 < n := by have := i.isLt; dsimp [width] at this; omega
    let j : Fin n := ⟨i.val-n-1,good⟩
    have addr : data j = i := Fin.ext (by dsimp [data,j]; omega)
    have found : ((List.finRange n).map a)[i.val-n-1]? = some (a j) := by
      rw [List.getElem?_eq_getElem (by simpa only [List.length_map,List.length_finRange] using good),
        List.getElem_map,List.getElem_finRange]
      rfl
    rw [prediction, List.length_finRange, if_neg lo, found, ←addr, DotWitness.witness, DotWitness.join_data]
    rfl

private theorem begin_gates (is : List (Fin n)) (a b : Bits n) (ps : CNF (Fin (width n))) (z : Bool)
    (pos : PositivePins ps) (within : ps.length ≤ is.length+is.length)
    (L C B : CNF (Fin (width n))) :
    Rows driver .hunt (units is a ++ L) (gates is b ++ [(node (Fin.last n),true)] :: Positive.pad (width n))
      (ps ++ [(0,z)]::C) (ps ++ [(0,z)]::(units is a ++ B)) (prediction is is a b ps.length) := by
  cases is with
  | nil =>
    have small : ps.length = 0 := by simpa using within
    rw [small]
    apply Rows.rightNext (p':=.hunt) rfl rfl
    have dirs (c : CNF.Clause (Fin (width n))) (hc : c ∈ Positive.pad (width n)) :
        driver.dispatch .hunt (summary c) = .inr .hunt := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      rfl
    simpa only [List.append_nil] using right_skip (Positive.pad (width n)) dirs
      (Rows.rightEnd (P:=driver) (p:=.hunt) (L:=units [] a ++ L) (C:=ps ++ [(0,z)]::C)
        (B:=ps ++ [(0,z)]::(units [] a ++ B)) rfl)
  | cons i is =>
    exact enter_first (c:=row i (b i) false false) rfl
      (countdown (i::is) (i::is) a b ps ps pos pos within z z L (Positive.pad _) C B)

/-- Positive-name pin rows count the current queried site. All their signs are unrestricted. -/
theorem rows_path (g : ℕ) (a b : Bits n) (i : Fin (width n)) (ps : CNF (Fin (width n))) (last : Bool)
    (len : ps.length = i.val) (pos : PositivePins ps) :
    let F := ps ++ [(0,last)] :: DotSpacer.formula g a b
    Rows driver .boot F F F F (!DotWitness.witness a b i) := by
  let body := DotSpacer.formula g a b
  let F := ps ++ [(0,last)] :: body
  let tail := DotSpacer.rows n g ++ rightRows b
  let pre := ps ++ [(0,last)] :: (leftRows a ++ DotSpacer.rows n g)
  have count : ps.length ≤ (List.finRange n).length + (List.finRange n).length := by
    have h := i.isLt; dsimp [width] at h
    rw [len,List.length_finRange]; omega
  have loop := begin_gates (List.finRange n) a b ps last pos count tail body tail
  rw [len,prediction_witness] at loop
  have h : Rows driver .hunt body (rightRows b) F F (!DotWitness.witness a b i) := by
    simpa only [body, F, DotSpacer.formula, leftRows, rightRows, units, gates, tail, List.append_assoc,
      List.cons_append, List.nil_append] using loop
  have neutral (c : CNF.Clause (Fin (width n))) (hc : c ∈ pre) : driver.dispatch .hunt (summary c) = .inr .hunt := by
    rcases List.mem_append.mp hc with prior|other
    · obtain ⟨j,s,_,rfl⟩ := pos c prior
      rfl
    rcases List.mem_cons.mp other with rfl|more
    · rfl
    rcases List.mem_append.mp more with left|gap
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp left
      rfl
    · rw [(List.mem_replicate.mp gap).2]; rfl
  apply boot_pins ps pos last
  simpa only [pre, body, F, DotSpacer.formula, List.append_assoc, List.cons_append] using right_skip pre neutral h

end PhysicalPnp.FixedSearch.DotGreedyReader
