import PhysicalPnp.FixedSearchDotFirstReaderRows

/-! The dot reader runs on the first false-pin query of every spaced
positive instance, including zero data bits and arbitrarily long padding. -/
namespace PhysicalPnp.FixedSearch.DotFirstReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width data node row gate products dot leftRows rightRows)

private def parity (is : List (Fin n)) (a b : Bits n) := (is.map (products a b)).foldr Bool.xor false

private theorem parity_all (a b : Bits n) : parity (List.finRange n) a b = dot a b := by
  have xor (s : Bits n) : (List.ofFn s).foldr Bool.xor false = ClauseOverlapLadder.total s := by
    clear a b
    induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ]; exact congrArg (s 0 ^^ ·) (ih (Fin.tail s))
  simpa only [parity, ←List.ofFn_eq_map, dot] using xor (products a b)

private theorem skip (xs : CNF (Fin d)) {L R : CNF (Fin d)} {ans : Bool}
    (neutral : ∀ c ∈ xs, dispatch .hunt (summary c) = .inr .hunt)
    (done : Rows .hunt L R ans) : Rows .hunt L (xs ++ R) ans := by
  induction xs with
  | nil => exact done
  | cons c cs ih => exact .rightNext rfl (neutral c List.mem_cons_self) (ih (fun z hz => neutral z (List.mem_cons_of_mem _ hz)))

/-- Once a first gate row has been found, the left cursor consumes one data
unit and the right cursor finishes the remaining three gate rows. -/
private theorem oneGate (p : Phase) (acc : Bool) (i : Fin n) (a b : Bool)
    {L R : CNF (Fin (width n))} {ans : Bool}
    (h : side p = true) (cmd : dispatch p (summary (row i b false false)) = .inr (.data acc))
    (done : Rows (.nextGate (acc ^^ (a && b))) L R ans) :
    Rows p ([(data i,a)]::L) (gate i b ++ R) ans := by
  have readBit : dispatch (.third acc a) (summary (row i b true false)) = .inr (.fourth (acc ^^ (a && b))) := by
    cases b <;> rfl
  exact .rightNext h cmd (.leftNext rfl rfl (.rightNext rfl rfl
    (.rightNext rfl readBit (.rightNext rfl rfl done))))

private theorem loop (is : List (Fin n)) (a b : Bits n) (L R : CNF (Fin (width n))) (acc : Bool) :
    Rows (.nextGate acc) (is.map (fun i => [(data i,a i)]) ++ L)
      (is.flatMap (fun i => gate i (b i)) ++ [(node (Fin.last n),true)] :: R) (acc ^^ parity is a b) := by
  induction is generalizing acc with
  | nil =>
    change Rows (.nextGate acc) L ([(node (Fin.last n),true)] :: R) (acc ^^ false)
    rw [Bool.xor_false]
    exact .rightStop rfl rfl
  | cons i is ih =>
    have next := oneGate (.nextGate acc) acc i (a i) (b i) rfl rfl (ih (acc ^^ (a i && b i)))
    simpa only [List.map_cons, List.flatMap_cons, List.cons_append, List.append_assoc,
      parity, List.foldr_cons, products, Bool.xor_assoc] using next

private theorem beginGates (is : List (Fin n)) (a b : Bits n) (L : CNF (Fin (width n))) :
    Rows .hunt (is.map (fun i => [(data i,a i)]) ++ L)
      (is.flatMap (fun i => gate i (b i)) ++ [(node (Fin.last n),true)] :: Positive.pad (width n))
      (parity is a b) := by
  cases is with
  | nil =>
    have dirs (c : CNF.Clause (Fin (width n))) (hc : c ∈ Positive.pad (width n)) :
        dispatch .hunt (summary c) = .inr .hunt := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      rfl
    apply Rows.rightNext rfl rfl
    simpa only [List.append_nil] using skip (Positive.pad (width n)) dirs (Rows.rightEnd (L:=L) (p:=.hunt) rfl)
  | cons i is =>
    have next := oneGate .hunt false i (a i) (b i) rfl rfl
      (loop is a b L (Positive.pad (width n)) (false ^^ (a i && b i)))
    simpa only [List.map_cons, List.flatMap_cons, List.cons_append, List.append_assoc,
      parity, List.foldr_cons, products, Bool.false_xor] using next

theorem rows_query (g : ℕ) (a b : Bits n) :
    let F := pin (DotSpacer.formula g a b) 0 false
    Rows .boot F F (dot a b) := by
  let pre : CNF (Fin (width n)) := [(0,false)] :: (leftRows a ++ DotSpacer.rows n g)
  have neutral (c : CNF.Clause (Fin (width n))) (hc : c ∈ pre) :
      dispatch .hunt (summary c) = .inr .hunt := by
    rcases List.mem_cons.mp hc with rfl|more
    · rfl
    rcases List.mem_append.mp more with unit|spacer
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp unit
      rfl
    · have eq : c = Positive.taut 0 := (List.mem_replicate.mp spacer).2
      rw [eq]; rfl
  have gates : Rows .hunt (DotSpacer.formula g a b) (rightRows b) (dot a b) := by
    have h := beginGates (List.finRange n) a b (DotSpacer.rows n g ++ rightRows b)
    rw [parity_all] at h
    simpa only [DotSpacer.formula, leftRows, rightRows, List.append_assoc, List.cons_append, List.nil_append] using h
  apply Rows.leftNext rfl (p':=.hunt) rfl
  exact skip pre neutral gates

theorem ordinary_query (g : ℕ) (a b : Bits n) : ordinary (DotSpacer.query g a b) = dot a b :=
  rows_answer _ _ (rows_query g a b)

theorem native_query (g : ℕ) (a b : Bits n) :
    let w := DotSpacer.query g a b
    (machine.run (machine.initial w []) (4*(w.length+2)^2)).control = .halt (dot a b) := by
  dsimp only
  rw [native, ordinary_query]

theorem query_truth (g : ℕ) (a b : Bits n) :
    ordinary (DotSpacer.query g a b) = HistoryCNF.binarySATLanguage (DotSpacer.query g a b) := by
  rw [ordinary_query, eq_comm]
  apply Bool.eq_iff_iff.mpr
  rw [DotSpacer.query, HistoryCNF.binarySATLanguage_correct, HistoryCNF.serialize_sat_iff]
  simp only [pin_eval, DotSpacer.forced]
  constructor
  · rintro ⟨z, head, rfl⟩
    simpa only [DotWitness.witness_zero, Bool.not_eq_false'] using head
  · intro yes
    exact ⟨_, by rw [DotWitness.witness_zero,yes]; rfl, rfl⟩

end PhysicalPnp.FixedSearch.DotFirstReader
