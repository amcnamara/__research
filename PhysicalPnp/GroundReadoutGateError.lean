import PhysicalPnp.GroundReadoutGadgets

/-! Exact worst-row error of a random choice of a physical binary-readout
gadget for a verifier occurrence gate. The choice is shared across candidate
rows and made before learning the exposed triple. -/

namespace PhysicalPnp.GroundReadoutGateError

open GroundReadoutGate (Triple Predicate Closed gate)
open GroundReadoutGadgets (Physical)

def critical (sign : Bool) : Fin 4 → Triple :=
  ![![false,!sign,false], ![false,sign,true], ![true,!sign,true], ![false,!sign,true]]

def change (sign : Bool) (j : Fin 4) (x : Triple) := gate sign x ^^ decide (x=critical sign j)

def miss (r : Predicate) (sign : Bool) (x : Triple) : ℕ := if r x=gate sign x then 0 else 1

private theorem values (sign : Bool) : gate sign (critical sign 0)=true ∧ gate sign (critical sign 1)=true ∧
    gate sign (critical sign 2)=true ∧ gate sign (critical sign 3)=false ∧
    SignedGroundMedian.combine SignedGroundMedian.middle (critical sign 0) (critical sign 1) (critical sign 2)=critical sign 3 := by
  cases sign <;> decide

theorem must_miss (sign : Bool) (r : Predicate) (closed : Closed r) :
    1 ≤ ∑ j : Fin 4, miss r sign (critical sign j) := by
  have differs : ∃ j : Fin 4, r (critical sign j) ≠ gate sign (critical sign j) := by
    by_contra! agree
    obtain ⟨a,b,c,d,med⟩ := values sign
    have bad := closed _ _ _ ((agree 0).trans a) ((agree 1).trans b) ((agree 2).trans c)
    rw [med,agree 3,d] at bad
    contradiction
  obtain ⟨j,h⟩ := differs
  have each := Finset.single_le_sum (fun (i : Fin 4) _ => Nat.zero_le (miss r sign (critical sign i)))
    (Finset.mem_univ j)
  simpa only [miss,if_neg h] using each

private theorem changes_closed (sign : Bool) (j : Fin 4) : Closed (change sign j) := by
  apply (GroundReadoutGate.closed_iff_pairs _).mpr
  exact (show ∀ (s : Bool) (i : Fin 4) (x : Triple), change s i x=true ↔ GroundReadoutGate.fromPairs (change s i) x
    from by unfold GroundReadoutGate.fromPairs; decide) sign j

theorem gadgets (sign : Bool) (j : Fin 4) : Physical (change sign j) :=
  GroundReadoutGadgets.sufficient _ (changes_closed sign j)

def error [Fintype I] (mass : I → ℚ) (table : I → Predicate) (sign : Bool) (x : Triple) : ℚ :=
  ∑ i, mass i * miss (table i) sign x

theorem critical_sum [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0≤mass i) (unit : ∑ i,mass i=1)
    (table : I → Predicate) (realized : ∀ i, Physical (table i)) (sign : Bool) :
    (1:ℚ) ≤ ∑ j : Fin 4,error mass table sign (critical sign j) := by
  have each (i : I) : (1:ℚ) ≤ ∑ j : Fin 4, (miss (table i) sign (critical sign j) : ℚ) := by
    exact_mod_cast must_miss sign (table i) (GroundReadoutGadgets.necessary _ (realized i))
  rw [← unit]
  unfold error
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (each i) (nonneg i)

theorem worst_row [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0≤mass i) (unit : ∑ i,mass i=1)
    (table : I → Predicate) (realized : ∀ i, Physical (table i)) (sign : Bool) :
    ∃ j : Fin 4, 1/4 ≤ error mass table sign (critical sign j) := by
  have sum := critical_sum mass nonneg unit table realized sign
  by_contra! small
  have contradiction := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _ => small i)
  norm_num at contradiction
  linarith

theorem attained (sign : Bool) (x : Triple) : error (fun _ : Fin 4 => 1/4) (change sign) sign x ≤ 1/4 := by
  have one : ∀ (s : Bool) (y : Triple), (∑ j : Fin 4, miss (change s j) s y) ≤ 1 := by decide
  have rat : (∑ j : Fin 4, (miss (change sign j) sign x : ℚ)) ≤ 1 := by exact_mod_cast one sign x
  unfold error
  rw [← Finset.mul_sum]
  linarith

/-- On a fixed accepted critical row, independent gadget choices for m
separate occurrences accept together on exactly three of four choices per site. -/
theorem joined (sign : Bool) (m : ℕ) :
    (Finset.univ.filter (fun tape : Fin m→Fin 4 =>
      ∀ i, change sign (tape i) (critical sign 0)=true)).card = 3^m := by
  have row : ∀ (s : Bool) (j : Fin 4), change s j (critical s 0)=true ↔ j≠0 := by decide
  let S := {j : Fin 4 // j≠0}
  let eqv : {tape : Fin m→Fin 4 // ∀ i, tape i≠0} ≃ (Fin m → S) :=
    ⟨fun tape i => ⟨tape.1 i,tape.2 i⟩,fun u=>⟨fun i=>(u i).1,fun i=>(u i).2⟩,fun _=>rfl,fun _=>rfl⟩
  simp only [row,← Fintype.card_subtype]
  rw [Fintype.card_congr eqv,Fintype.card_fun,Fintype.card_fin]
  rfl

end PhysicalPnp.GroundReadoutGateError
