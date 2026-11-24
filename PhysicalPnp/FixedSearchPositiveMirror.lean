import PhysicalPnp.FixedSearchPositiveBound
import PhysicalPnp.FixedMirrorClock

/-! A public positive control for the same files. The autonomous reflected
reader computes disagreement outside port 2. Both halves begin with the
same tautologies, so that port agrees as well. The inverted origin bit
is the satisfiability answer. No schedule or variable count is preloaded. -/
namespace PhysicalPnp.FixedSearch.Positive

open Crossing.Files (Payload)

def halfWidth (n : ℕ) := unitWidth n+gapWidth n

private theorem pair_at (a b : Payload n) (j : ℕ) (small : j<halfWidth n) :
    (file a b)[j]?=(half a)[j]? ∧ (file a b)[halfWidth n+j]?=(half b)[j]? := by
  have l : j<(half a).length := by simpa [halfWidth,half_size] using small
  have r : j<(half b).length := by simpa [halfWidth,half_size] using small
  have far : (half a).length≤halfWidth n+j := by rw [half_size]; dsimp [halfWidth]; omega
  rw [shape,List.append_assoc]
  constructor
  · exact List.getElem?_append_left l
  · rw [List.getElem?_append_right far,half_size]
    change (half b++[false])[halfWidth n+j-halfWidth n]?=_
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left r]

private theorem common_sign (a b : Payload n) (pos : 0<n) : (half a)[2]?=(half b)[2]? := by
  have inside : 2<(bytes (pad n)).length := by rw [gap_size]; dsimp [gapWidth]; omega
  simp only [half,List.getElem?_append_left inside]

theorem difference (a b : Payload n) (pos : 0<n) :
    (∃j,j<halfWidth n ∧ j≠2 ∧ (file a b)[j]?.getD false≠(file a b)[halfWidth n+j]?.getD false) ↔ a≠b := by
  constructor
  · rintro ⟨j,small,_,wrong⟩ rfl
    obtain ⟨l,r⟩ := pair_at a a j small
    exact wrong (congrArg (fun v : Option Bool => v.getD false) (l.trans r.symm))
  · intro ne
    by_contra miss
    apply ne
    apply half_injective n
    apply List.ext_getElem
    · simp [half_size]
    · intro j ha hb
      have inBounds : j<halfWidth n := by simpa [half_size,halfWidth] using ha
      by_cases port : j=2
      · subst j
        have eq := common_sign a b pos
        simpa only [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.some.injEq] using eq
      · obtain ⟨l,r⟩ := pair_at a b j inBounds
        have eq : (file a b)[j]?.getD false=(file a b)[halfWidth n+j]?.getD false := by
          by_contra wrong
          exact miss ⟨j,inBounds,port,wrong⟩
        simpa only [l,r,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.getD_some] using eq

def reader : LocalDevice :=
  let original := FixedMirror.twice FixedMirror.device
  { original with read := fun s => !original.read s }

def language (x : Word) := reader.output x (3*x.length+3)

private theorem flips (x : Word) : language x= !(FixedMirror.language x) := rfl

private theorem empty (a b : Payload 0) : file a b=[false] := by
  simp [file,formula,halfFormula,pad,QuantumCoolingPinned.formula,ProductFieldCyclic.units,List.ofFn_zero]
  rfl

theorem mirror (a b : Payload n) : language (file a b)=HistoryCNF.binarySATLanguage (file a b) := by
  by_cases pos : 0<n
  · let m := halfWidth n
    have mpos : 0<m := by dsimp [m,halfWidth,unitWidth,gapWidth]; omega
    have size : (file a b).length=2*m+1 := by simp [shape,half_size,m,halfWidth]; omega
    have obs := FixedMirror.compare (file a b) m size mpos
    rw [difference a b pos] at obs
    have sign : FixedMirror.device.output (file a b) (3*m+3)=decide (a≠b) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using obs)
    rw [flips,FixedMirror.language,show 3*(file a b).length+3=2*(3*m+3) by omega,FixedMirror.double_output,sign,sat]
    by_cases e : a=b <;> simp [e]
  · have z : n=0 := by omega
    subst n
    rw [sat,empty]
    have single : a=b := Subsingleton.elim _ _
    simp only [single,decide_true]
    rw [flips]
    rfl

theorem local_linear : InLocalP language := by
  refine ⟨reader,3*Polynomial.X+3,fun x => ?_⟩
  simp [language]

theorem ordinary_polynomial : InP language := inLocalP_iff_inP.mp local_linear

/-- An evaluator materializes the actual shrinking spacetime cone, with
one counted local rule application at each internal cell. -/
def simulate (x : Word) := FixedMirror.finiteOutput reader x (3*x.length+3)

theorem simulation (a b : Payload n) :
    simulate (file a b)=(decide (a=b),(3*(file a b).length+3)^2) := by
  rw [simulate,FixedMirror.finiteOutput_spec]
  change (language (file a b),_) = _
  rw [mirror,sat]

/-- Every one-head implementation of this uniform P language still incurs
the positive-input transport lower bound on the matching mirrored files. -/
theorem matched (M : Machine) (decides : ∀x,∃t,(M.run (M.initial x []) t).control=.halt (language x))
    (n : ℕ) (pos : 0<n) : ∃a : Payload n, let x := file a a
      language x=true ∧ candidate x=List.ofFn a ∧
      ∀t,(M.run (M.initial x []) t).control=.halt true → gapWidth n*((n-1)/Crossing.bits M)≤2*t := by
  obtain ⟨a,lower⟩ := slow_yes M n pos (fun a b => by simpa only [mirror,sat] using decides (file a b))
  exact ⟨a,by simp [mirror,sat],candidate_eq a a,lower⟩

/-- Check the guessed assignment against every original signed clause,
including on arbitrary words outside the comparison family. -/
def checkCandidate (x : Word) : Bool :=
  (HistoryCNF.parse x).any (fun f => f.eval (fun i => (candidate x)[i]?.getD false))

theorem check_sound (x : Word) (yes : checkCandidate x=true) : HistoryCNF.BinarySAT x := by
  cases h : HistoryCNF.parse x with
  | none => simp [checkCandidate,h] at yes
  | some f => exact ⟨f,h,_,by simpa [checkCandidate,h] using yes⟩

theorem check_complete (a b : Payload n) :
    checkCandidate (file a b)=HistoryCNF.binarySATLanguage (file a b) := by
  rw [checkCandidate,candidate_eq,sat,file,HistoryCNF.parse_serialize]
  have decode : (fun i : Fin n => (List.ofFn b)[i.val]?.getD false)=b := by
    funext i
    simp [List.getElem?_ofFn,i.isLt]
  change ((formula a b).relabel Fin.val).eval _=_
  rw [Std.Sat.CNF.eval_relabel]
  change (formula a b).eval (fun i : Fin n => (List.ofFn b)[i.val]?.getD false)=_
  rw [decode]
  apply Bool.eq_iff_iff.mpr
  rw [model_iff,decide_eq_true_eq]
  exact ⟨fun h => h.1.symm,fun e => ⟨e.symm,rfl⟩⟩

/-- For any proposed constant multiplier and any finite observation
cutoff there is a longer, positively verified file on which every native
acceptance takes more than that multiplier times the physical bit length. -/
theorem past_linear (M : Machine)
    (decides : ∀x,∃t,(M.run (M.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (multiplier cutoff : ℕ) : ∃x : Word, cutoff<x.length ∧ checkCandidate x=true ∧
      ∀t,(M.run (M.initial x []) t).control=.halt true → multiplier*x.length<t := by
  let q := 12*(multiplier+1)
  let b := Crossing.bits M
  let n := q*b+cutoff+1
  have bpos : 0<b := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))
  have npos : 0<n := by dsimp [n]; omega
  have rate : q≤(n-1)/b := (Nat.le_div_iff_mul_le bpos).mpr (by dsimp [n]; omega)
  obtain ⟨a,hard⟩ := slow_yes M n npos (fun a b => by simpa only [sat] using decides (file a b))
  have big : cutoff<(file a a).length := by rw [file_length]; dsimp [length,n]; omega
  have g : 0<gapWidth n := by dsimp [gapWidth]; omega
  have size : (file a a).length≤5*gapWidth n := by
    rw [file_length]
    have h := (bounds n).2
    omega
  refine ⟨file a a,big,by simp [check_complete,sat],?_⟩
  intro t done
  have pay := hard t done
  have charge : 2*(multiplier*(file a a).length)<2*t := calc
    _ ≤ 2*(multiplier*(5*gapWidth n)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ size)
    _ = gapWidth n*(10*multiplier) := by ring
    _ < gapWidth n*q := Nat.mul_lt_mul_of_pos_left (by dsimp [q]; omega) g
    _ ≤ gapWidth n*((n-1)/b) := Nat.mul_le_mul_left _ rate
    _ ≤ _ := pay
  omega

end PhysicalPnp.FixedSearch.Positive
