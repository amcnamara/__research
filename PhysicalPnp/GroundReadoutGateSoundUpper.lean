import PhysicalPnp.GroundReadoutGateError
import PhysicalPnp.GroundReadoutGateSoundLower
import PhysicalPnp.GroundReadoutFlowTernary

/-! Independently omit one accepted critical row of each verifier OR gate.
The common random tape programs a sound binary gadget before the candidate
triple at any port is known. Its behavior is proved for every candidate. -/
namespace PhysicalPnp.GroundReadoutGateSoundUpper

open GroundReadoutGate (Triple gate emit)
open GroundReadoutGateError (critical change)
open GroundReadoutBinary (Clause holds)

abbrev Row (b : ℕ) := Fin b × Fin 3 → Bool
abbrev Tape (b : ℕ) := Fin b → Fin 3

def block (x : Row b) (i : Fin b) (j : Fin 3) := x (i,j)
def retained (sign : Bool) (drop : Fin 3) := change sign drop.castSucc

def Model (sign : Fin b→Bool) (tape : Tape b) (x : Row b) :=
  ∀i,retained (sign i) (tape i) (block x i)=true

def Legal (sign : Fin b→Bool) (x : Row b) := ∀i,gate (sign i) (block x i)=true

instance (sign : Fin b→Bool) (t : Tape b) (x : Row b) : Decidable (Model sign t x) := by
  unfold Model
  infer_instance
instance (sign : Fin b→Bool) (x : Row b) : Decidable (Legal sign x) := by
  unfold Legal
  infer_instance

theorem retained_iff : ∀(s : Bool) (j : Fin 3) (x : Triple),
    retained s j x=true ↔ gate s x=true ∧ x≠critical s j.castSucc := by decide

theorem sound (sign : Fin b→Bool) (t : Tape b) (x : Row b) (yes : Model sign t x) : Legal sign x :=
  fun i=>((retained_iff ..).mp (yes i)).1

private theorem closed (s : Bool) (j : Fin 3) : GroundReadoutGate.Closed (retained s j) :=
  GroundReadoutGadgets.necessary _ (GroundReadoutGateError.gadgets s j.castSucc)

theorem model_closed (sign : Fin b→Bool) (t : Tape b) (x y z : Row b)
    (hx : Model sign t x) (hy : Model sign t y) (hz : Model sign t z) :
    Model sign t (SignedGroundMedian.combine SignedGroundMedian.middle x y z) :=
  fun i=>closed (sign i) (t i) (block x i) (block y i) (block z i) (hx i) (hy i) (hz i)

def address (i : Fin b) (j : Fin 3) : Fin (b*3) := finProdFinEquiv (i,j)

def clauses (sign : Fin b→Bool) (t : Tape b) : List (Clause (b*3)) :=
  (List.finRange b).flatMap (fun i=>emit (retained (sign i) (t i)) (address i))

def expose (s : Fin (b*3)→Bool) (p : Fin b × Fin 3) := s (address p.1 p.2)
def pack (x : Row b) (v : Fin (b*3)) := x (finProdFinEquiv.symm v)

theorem expose_pack (x : Row b) : expose (pack x)=x := by funext p; simp [expose,pack,address]

theorem compile_exact (sign : Fin b→Bool) (t : Tape b) (s : Fin (b*3)→Bool) :
    holds (clauses sign t) s ↔ Model sign t (expose s) := by
  constructor
  · intro h i
    apply (GroundReadoutGate.emit_exact (retained (sign i) (t i)) (closed (sign i) (t i)) (address i) s).mp
    exact fun c mem=>h c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,mem⟩)
  · intro h c mem
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp mem
    exact (GroundReadoutGate.emit_exact _ (closed (sign i) (t i)) (address i) s).mpr (h i) c here

/-- The existing pair-projection emitter needs four clauses, or five when
the omitted critical row is the one whose output accumulator is false. -/
theorem local_size (s : Bool) (j : Fin 3) (addr : Fin 3→Fin n) :
    (emit (retained s j) addr).length=if j=0 then 5 else 4 := by
  have small : ∀(v : Bool) (k : Fin 3),(emit (retained v k) id).length=if k=0 then 5 else 4 := by decide
  simpa only [emit,List.length_map] using small s j

theorem size_exact (sign : Fin b→Bool) (t : Tape b) :
    (clauses sign t).length=4*b+(Finset.univ.filter (fun i=>t i=0)).card := by
  simp only [clauses,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn,local_size]
  have split (i : Fin b) : (if t i=0 then 5 else 4) = 4+(if t i=0 then 1 else 0) := by split <;> decide
  simp only [split,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,Nat.mul_comm b 4,Finset.card_filter]

theorem size_le (sign : Fin b→Bool) (t : Tape b) : (clauses sign t).length≤5*b := by
  rw [size_exact]
  have small := Finset.card_filter_le (s:=Finset.univ) (fun i=>t i=0)
  simp only [Finset.card_univ,Fintype.card_fin] at small
  omega

/-- No bonds or hidden spins. All 3b physical spins are exposed as literal ports. -/
def Gadget (sign : Fin b→Bool) (t : Tape b) (s : Fin (b*3)→Bool) :=
  GroundReadoutMajority.Ground (GroundReadoutFlow.Ternary.independent (b*3))
    (fun _=>1) (fun _ _=>0) 0
    (fun j : Fin (clauses sign t).length=>GroundReadoutGadgets.probe ((clauses sign t).get j)) s

theorem gadget_iff (sign : Fin b→Bool) (t : Tape b) (s : Fin (b*3)→Bool) :
    Gadget sign t s ↔ Model sign t (expose s) := by
  change (GroundReadoutFlow.Ternary.spinEnergy s=0 ∧ _) ↔ _
  rw [GroundReadoutFlow.Ternary.zero,GroundReadoutGadgets.test_list,compile_exact]
  simp

theorem realizes (sign : Fin b→Bool) (t : Tape b) (x : Row b) :
    (∃s,Gadget sign t s ∧ expose s=x) ↔ Model sign t x := by
  constructor
  · rintro ⟨s,h,rfl⟩
    exact (gadget_iff ..).mp h
  · intro h
    exact ⟨pack x,(gadget_iff ..).mpr (by rwa [expose_pack]),expose_pack x⟩

def criticalAt (sign : Bool) (x : Triple) := (List.finRange 3).any (fun j=>decide (x=critical sign j.castSucc))

def criticalCount (sign : Fin b→Bool) (x : Row b) :=
  (Finset.univ.filter (fun i=>criticalAt (sign i) (block x i))).card

def wins (sign : Fin b→Bool) (x : Row b) := (Finset.univ.filter (fun t=>Model sign t x)).card

private theorem per_site : ∀(s : Bool) (r : Triple),
    Fintype.card {j : Fin 3 // retained s j r=true} =
      if gate s r then (if criticalAt s r then 2 else 3) else 0 := by decide

theorem wins_product (sign : Fin b→Bool) (x : Row b) :
    wins sign x=∏i : Fin b,Fintype.card {j : Fin 3 // retained (sign i) j (block x i)=true} := by
  let e : {t : Tape b // Model sign t x} ≃ ((i : Fin b)→{j : Fin 3 // retained (sign i) j (block x i)=true}) :=
    ⟨fun t i=>⟨t.val i,t.property i⟩, fun y=>⟨fun i=>(y i).val,fun i=>(y i).property⟩,fun _=>rfl,fun _=>rfl⟩
  rw [wins,←Fintype.card_subtype,Fintype.card_congr e,Fintype.card_pi]

theorem wins_exact (sign : Fin b→Bool) (x : Row b) (legal : Legal sign x) :
    wins sign x=2^(criticalCount sign x)*3^(b-criticalCount sign x) := by
  rw [wins_product]
  have accepted (i : Fin b) : gate (sign i) (block x i)=true := legal i
  simp only [per_site,accepted,if_true,Finset.prod_ite,Finset.prod_const]
  have complement := Fintype.card_subtype_compl (fun i=>criticalAt (sign i) (block x i)=true)
  simp only [Fintype.card_subtype,Fintype.card_fin] at complement
  rw [complement]
  rfl

theorem wins_zero (sign : Fin b→Bool) (x : Row b) (invalid : ¬Legal sign x) : wins sign x=0 := by
  unfold wins
  have empty : (Finset.univ.filter (fun t=>Model sign t x))=∅ :=
    Finset.filter_eq_empty_iff.mpr (fun t _ h=>invalid (sound sign t x h))
  rw [empty,Finset.card_empty]

def probability (sign : Fin b→Bool) (x : Row b) : ℚ := wins sign x/(3:ℚ)^b

def mass (_ : Tape b) : ℚ := 1/(3:ℚ)^b

theorem mass_total (b : ℕ) : ∑t : Tape b,mass t=1 := by
  simp [mass,Fintype.card_fun]

theorem weighted (sign : Fin b→Bool) (x : Row b) :
    (∑t : Tape b,if Model sign t x then mass t else 0)=probability sign x := by
  simp [probability,wins,mass,Finset.sum_ite,div_eq_mul_inv]

theorem criticalCount_le (sign : Fin b→Bool) (x : Row b) : criticalCount sign x≤b := by
  simpa only [Finset.card_univ,Fintype.card_fin,criticalCount] using
    Finset.card_filter_le (s:=Finset.univ) (fun i=>criticalAt (sign i) (block x i)=true)

theorem probability_exact (sign : Fin b→Bool) (x : Row b) (legal : Legal sign x) :
    probability sign x=(2/3:ℚ)^(criticalCount sign x) := by
  let h := criticalCount sign x
  have split : h+(b-h)=b := Nat.add_sub_of_le (criticalCount_le sign x)
  have denom : (3:ℚ)^b=3^h*3^(b-h) := by rw [←pow_add,split]
  rw [probability,wins_exact sign x legal,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow]
  change (2:ℚ)^h*3^(b-h)/3^b=2^h/3^h
  rw [denom]
  field_simp
  ring

theorem worst_legal (sign : Fin b→Bool) (x : Row b) (legal : Legal sign x) :
    (2/3:ℚ)^b≤probability sign x := by
  rw [probability_exact sign x legal]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (criticalCount_le sign x)

def criticalWord (sign : Fin b→Bool) (word : Tape b) (p : Fin b × Fin 3) :=
  critical (sign p.1) (word p.1).castSucc p.2

theorem critical_probability (sign : Fin b→Bool) (word : Tape b) :
    probability sign (criticalWord sign word)=(2/3:ℚ)^b := by
  have legal : ∀(s : Bool) (j : Fin 3), gate s (critical s j.castSucc)=true := by decide
  have hit : ∀(s : Bool) (j : Fin 3),criticalAt s (critical s j.castSucc)=true := by decide
  have ok : Legal sign (criticalWord sign word) := fun i=>legal (sign i) (word i)
  rw [probability_exact sign _ ok]
  have every (i : Fin b) : criticalAt (sign i) (block (criticalWord sign word) i)=true := hit (sign i) (word i)
  simp [criticalCount,every]

/-- The same random setting is used before every exposed input. This is the
normalized finite-law observable appearing in the universal converse. -/
theorem acceptance_eq (sign : Fin b→Bool) (x : Row b) :
    GroundReadoutGateSoundLower.acceptance mass (Model sign) x=probability sign x := by
  classical
  rw [←weighted]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : Model sign t x <;> simp [h]

theorem attained (sign : Fin b→Bool) :
    (∀x,¬GroundReadoutGateSoundLower.Valid sign x → GroundReadoutGateSoundLower.acceptance mass (Model sign) x=0) ∧
    (∀x,GroundReadoutGateSoundLower.Valid sign x → (2/3:ℚ)^b≤GroundReadoutGateSoundLower.acceptance mass (Model sign) x) ∧
    (∀w : Tape b, GroundReadoutGateSoundLower.acceptance mass (Model sign)
      (GroundReadoutGateSoundLower.criticalWord sign w)=(2/3:ℚ)^b) := by
  refine ⟨fun x invalid=>?_,fun x valid=>?_,fun w=>?_⟩
  · rw [acceptance_eq,probability,wins_zero sign x invalid]
    simp
  · rw [acceptance_eq]
    exact worst_legal sign x valid
  · rw [acceptance_eq]
    exact critical_probability sign w

end PhysicalPnp.GroundReadoutGateSoundUpper
