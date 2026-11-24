import PhysicalPnp.FixedSearchCalibration

/-! Count the binary port positions that actually differ between the
two prepared unit questions at the same setting. Only two one-hot mark
banks change, even when the reserved data image is very large. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription.Calibration

open FixedProgram hiding frame
open PhysicalRace FixedProgram.Table FixedProgram.Cone
open HistoryBoundaryCodeNoise (directed)
open FixedProcessorExact (portCode cell_distance)
open private emitFormula emitLiteral frame from PhysicalPnp.HistoryCNF
open private cutoff from PhysicalPnp.FixedSearchCalibration

theorem question_bits (b : Bool) :
    Units.question b=[true,true,false,false,false,true,true,b,false,false,false] := by
  simp [Units.question,pin,Units.form,HistoryCNF.serialize,Std.Sat.CNF.relabel,
    Std.Sat.CNF.Clause.relabel,emitFormula,emitLiteral,frame]

private theorem tape_off (j : ℤ) (away : j≠7) :
    layout (Units.question false) [] j=layout (Units.question true) [] j := by
  rw [question_bits,question_bits]
  unfold layout
  split
  · rfl
  · rename_i nonneg
    generalize eq : j.toNat=n
    have skip : n≠7 := by omega
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | 7 => contradiction
    | n+8 => rfl

private def seventh (d : ℕ) (deep : 7≤d) : Sites d := ⟨d+7,by omega⟩

private theorem sources (d : ℕ) (deep : 7≤d) :
    source (Units.question false) [] d (seventh d deep)=1 ∧
    source (Units.question true) [] d (seventh d deep)=2 ∧
    ∀h : Sites d,h≠seventh d deep →
      source (Units.question false) [] d h=source (Units.question true) [] d h := by
  have atSeven : pos d (seventh d deep)=7 := by simp [seventh,pos]
  constructor
  · rw [source,atSeven,question_bits]; decide
  constructor
  · rw [source,atSeven,question_bits]; decide
  · intro h other
    apply congrArg tag (tape_off _ ?_)
    intro eq
    apply other
    apply Fin.ext
    change h.val=d+7
    unfold pos at eq
    omega

private theorem mark_diff {k n : ℕ} (R : Rule (Fin k)) (load : Fin 2→Fin 4→Fin k) (read : Fin k→Bool)
    (a b : Fin n→Fin 4) (j : Fin n) (fa : a j=1) (tb : b j=2)
    (same : ∀h,h≠j → a h=b h) (z : Name k n) :
    image R load read a z≠image R load read b z ↔ z=markBit j 1 ∨ z=markBit j 2 := by
  rcases z with r | r | r | ⟨h,m⟩ | r | r
  all_goals try simp [image,markBit]
  by_cases here : h=j
  · subst h
    rw [fa,tb]
    fin_cases m <;> simp only [eq_self_iff_true,true_and] <;> decide
  · simp [here,same h here]

private theorem port_inj : Function.Injective portCode := by
  intro a b eq
  by_contra different
  have diff := cell_distance a b different
  simp [eq,directed] at diff

private abbrev DataName (i u : ℕ) := Name (states i u) (2*depth u+1)

private def bank (i u : ℕ) (flag : Bool) (z : DataName i u) :=
  loaded i u (Units.question flag) (address (states i u) (2*depth u+1) z)

private theorem banks_differ (i u : ℕ) (deep : 7≤depth u) (z : DataName i u) :
    bank i u false z≠bank i u true z ↔
    z=markBit (seventh (depth u) deep) 1 ∨ z=markBit (seventh (depth u) deep) 2 := by
  obtain ⟨first,second,others⟩ := sources (depth u) deep
  let M := TimedGuest.machine i u
  let a := address (HistoryCNF.siteCount M) (2*depth u+1) z
  change portCode (seed M.device (HistoryCNF.siteIndex M) (Units.question false) [] (depth u) a) ≠
    portCode (seed M.device (HistoryCNF.siteIndex M) (Units.question true) [] (depth u) a) ↔ _
  simp only [ne_eq,port_inj.eq_iff,seed,prepared,line,config,a,data_at,Prod.mk.injEq,true_and,and_true]
  exact mark_diff (transition (TimedGuest.machine i u).device (HistoryCNF.siteIndex _))
      (loading (TimedGuest.machine i u).device (HistoryCNF.siteIndex _))
      (reading (TimedGuest.machine i u).device (HistoryCNF.siteIndex _))
      _ _ _ first second others z

/-- Hamming distance between the two complete installed data segments,
summing both directed bit differences at each physical bank. -/
def changed (i u : ℕ) := ∑z : DataName i u,
  (directed (bank i u false z) (bank i u true z)+directed (bank i u true z) (bank i u false z))

private theorem per_bank (a b : Cell) :
    directed (portCode a) (portCode b)+directed (portCode b) (portCode a)=
      if portCode a≠portCode b then 480 else 0 := by
  by_cases equal : a=b
  · subst b; simp [directed]
  · simp [port_inj.ne equal,cell_distance _ _ equal,cell_distance _ _ (Ne.symm equal)]

theorem changed_exact (i u : ℕ) (deep : 7≤depth u) : changed i u=960 := by
  classical
  let a : DataName i u := markBit (seventh (depth u) deep) 1
  let b : DataName i u := markBit (seventh (depth u) deep) 2
  have diff : a≠b := by simp [a,b,markBit]
  have term (z : DataName i u) :
      directed (bank i u false z) (bank i u true z)+directed (bank i u true z) (bank i u false z)=
      (if z=a then 480 else 0)+(if z=b then 480 else 0) := by
    change directed (portCode _) (portCode _)+directed (portCode _) (portCode _)=_
    rw [per_bank]
    change (if bank i u false z≠bank i u true z then 480 else 0)=_
    have atZ : bank i u false z≠bank i u true z ↔ z=a ∨ z=b := banks_differ _ _ deep z
    by_cases za : z=a
    · have zb : z≠b := fun h=>diff (za.symm.trans h)
      simp only [if_pos (atZ.mpr (Or.inl za)),if_pos za,if_neg zb,Nat.add_zero]
    · by_cases zb : z=b
      · simp only [if_pos (atZ.mpr (Or.inr zb)),if_neg za,if_pos zb,Nat.zero_add]
      · have off := fun h=>(atZ.mp h).elim za zb
        simp only [if_neg off,if_neg za,if_neg zb,Nat.zero_add]
  simp [changed,term,Finset.sum_add_distrib]

/-- One public input-sign bit changes exactly 960 initial port positions
within a data segment reserving at least 2^193 positions. Both statements
hold for every eligible setting that solves both signed units. -/
theorem footprint_and_changes (ok : e+s≤239) (b : Bool→Bench e s) (i u : ℕ) (listed : i≤u)
    (both : ∀v : Bool,(attemptLog (b v) i u (Units.file v)).1.isSome=true) :
    2^193≤dataBits i u ∧ changed i u=960 := by
  have high := unit_index ok b i u listed both
  exact ⟨unit_floor ok b i u listed both,changed_exact i u (by unfold depth; omega)⟩

/-- There is a single legal setting attaining both responses for every
admissible fault history. The space-versus-change comparison is nonvacuous. -/
theorem realized (ok : e+s≤239) : ∃i u : ℕ,i≤u ∧
    (∀b : Bench e s,∀v : Bool,(attemptLog b i u (Units.file v)).1.isSome=true) ∧
    2^193≤dataBits i u ∧ changed i u=960 := by
  obtain ⟨m,beyond⟩ := FailureRadius.unbounded 6
  obtain ⟨i,u,listed,_,covers⟩ := (cutoff m 6).mp (beyond m le_rfl)
  have both (b : Bench e s) (v : Bool) : (attemptLog b i u (Units.file v)).1.isSome=true := by
    obtain ⟨size,c,_,success⟩ := Units.separate_and_common.1 v
    rw [answer ok b _ _ listed]
    exact covers _ size.le (decoded_sound (c:=c) (by simp [success]))
  exact ⟨i,u,listed,both,footprint_and_changes ok (fun _=>clean e s) i u listed (both (clean e s))⟩

end PhysicalPnp.FixedSearch.ClockedDescription.Calibration
