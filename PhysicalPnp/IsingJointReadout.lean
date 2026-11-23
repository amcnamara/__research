import PhysicalPnp.IsingGaugeNoise

/-! A joint reading gives a relative bit together with a fair orientation.
Independent repeated joint readings admit exactly the same tests as the relative bit. -/

namespace PhysicalPnp.IsingJointReadout

private def sectorMass [Fintype A] (ref lit : A→Bool) (mass : A→ℚ) (a : Bool) :=
  ∑ s, if ref s=a ∧ lit s=true then mass s else 0

theorem joint [Fintype A] (swap : A≃A) (ref lit : A→Bool) (mass : A→ℚ)
    (opp : ∀ s,ref (swap s)= !(ref s)) (inv : ∀ s,lit (swap s)=lit s) (same : ∀ s,mass (swap s)=mass s)
    (a : Bool) : BathCalibration.probability (fun s => (ref s==a) && lit s) mass =
      BathCalibration.probability lit mass/2 := by
  have mirror : sectorMass ref lit mass false=sectorMass ref lit mass true := by
    unfold sectorMass
    rw [← swap.sum_comp (fun s => if ref s=false ∧ lit s=true then mass s else 0)]
    apply Finset.sum_congr rfl
    intro s _
    simp only [opp,inv,same,Bool.not_eq_false']
  have whole : sectorMass ref lit mass false+sectorMass ref lit mass true=∑ s, if lit s then mass s else 0 := by
    simp only [sectorMass,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    cases ref s <;> cases lit s <;> simp
  have eq : (∑ s, if lit s then mass s else 0)=2*sectorMass ref lit mass a := by
    rw [← whole,mirror]; cases a <;> simp [mirror,two_mul]
  simp only [BathCalibration.probability,Bool.and_eq_true,beq_iff_eq]
  change sectorMass ref lit mass a / (∑ s, mass s)=_/2
  rw [eq]
  ring

private theorem complement [Fintype A] [Nonempty A] (lit : A→Bool) (mass : A→ℚ) (pos : ∀ s,0<mass s) :
    BathCalibration.probability (fun s => !(lit s)) mass=1-BathCalibration.probability lit mass := by
  have sum : (∑ s, if !(lit s) then mass s else 0)+(∑ s, if lit s then mass s else 0)=∑ s, mass s := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro s _
    cases lit s <;> simp
  have den := (Finset.sum_pos (fun s _ => pos s) Finset.univ_nonempty).ne'
  simp only [Bool.not_eq_true'] at sum
  unfold BathCalibration.probability
  field_simp
  linarith only [sum]

open LocalReferenceSpin (Formula)
open IsingGaugeReadout (Space Ref Leaf observed population)

def probability (F : Formula d) (n : ℕ) (a b : Bool) :=
  BathCalibration.probability (fun x : Space F n => (x (Ref F n)==a) && (x (Leaf F n)==b))
    (fun x => (1/2:ℚ)^IsingGaugeLayout.energy F n x)

theorem pair_law (F : Formula d) (n : ℕ) (a b : Bool) :
    probability F n a b = (if xor a b then population F n else 1-population F n)/2 := by
  let mass (x : Space F n) := (1/2:ℚ)^IsingGaugeLayout.energy F n x
  let relative := observed F n
  let ref := fun x : Space F n => x (Ref F n)
  let hit := fun x : Space F n => relative x == xor a b
  have agree (x : Space F n) : ((ref x==a)&&(x (Leaf F n)==b))=((ref x==a)&&hit x) := by
    simp only [ref,hit,relative,IsingGaugeReadout.reads_disagreement]
    cases a <;> cases b <;> cases x (Ref F n) <;> cases x (Leaf F n) <;> rfl
  have inv (x : Space F n) : hit (SpinFlip.flip x)=hit x := by
    simp only [hit,relative,IsingGaugeReadout.reads_disagreement,SpinFlip.flip]
    cases x (Ref F n) <;> cases x (Leaf F n) <;> rfl
  change BathCalibration.probability (fun x => (ref x==a)&&(x (Leaf F n)==b)) mass=_
  simp_rw [agree]
  rw [joint (SpinFlip.spinEquiv _) ref hit mass (fun _ => rfl) inv
    (fun x => congrArg (fun e => (1/2:ℚ)^e) (IsingGaugeReadout.energy_flip F n x))]
  cases eq : xor a b
  · have h : hit=fun x => !(relative x) := by funext x; dsimp only [hit]; rw [eq]; cases relative x <;> rfl
    rw [h,complement relative mass (fun _ => pow_pos (by norm_num) _)]
    rfl
  · have h : hit=relative := by funext x; dsimp only [hit]; rw [eq]; cases relative x <;> rfl
    rw [h]
    rfl

open Precision (ShotTest Probability)

private noncomputable def average (a b : Probability) : Probability :=
  ⟨(a.val+b.val)/2,by constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]⟩

private noncomputable def halfTest : {t : ℕ} → ShotTest t → ShotTest t → ShotTest t
  | _, .leaf a, .leaf b => .leaf (average a b)
  | _, .shot a b, .shot c d => .shot (halfTest a c) (halfTest b d)

private theorem half_accept {t : ℕ} (a b : ShotTest t) (p : ℝ) :
    (halfTest a b).accept p=(a.accept p+b.accept p)/2 := by
  induction a with
  | leaf a => cases b; rfl
  | shot leftChild rightChild left right =>
    cases b with
    | shot c d => simp only [halfTest,ShotTest.accept,left,right]; ring

/-- After a measurement the observer may branch on the entire ordered pair.
Each leaf supplies its own randomized acceptance probability. -/
inductive PairTest : ℕ → Type where
  | done (result : Probability) : PairTest 0
  | measure (next : Bool → Bool → PairTest t) : PairTest (t+1)

def PairTest.accept : PairTest t → (Bool→Bool→ℝ) → ℝ
  | .done result,_ => result.val
  | .measure next,p => ∑ a,∑ b,p a b*(next a b).accept p

noncomputable def PairTest.relative : PairTest t → ShotTest t
  | .done a => .leaf a
  | .measure next => .shot (halfTest (next false false).relative (next true true).relative)
      (halfTest (next false true).relative (next true false).relative)

theorem PairTest.same (test : PairTest t) (F : Formula d) (n : ℕ) :
    test.accept (fun a b => (probability F n a b:ℝ))=test.relative.accept (IsingGaugeNoise.rate F n) := by
  induction test with
  | done => rfl
  | measure next ih =>
    rw [PairTest.accept]
    simp only [Fintype.sum_bool]
    rw [ih true true,ih true false,ih false true,ih false false]
    simp only [PairTest.relative,ShotTest.accept,half_accept,pair_law,
      Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
      Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,IsingGaugeNoise.rate]
    ring

theorem ten_bit_pairs {t : ℕ} (test : PairTest t)
    (yes : 2/3 ≤ test.accept (fun a b => (probability (FirstSymbolControl.formula true 9)
      (IsingGaugeReadout.length (FirstSymbolControl.formula true 9) 10) a b:ℝ)))
    (no : test.accept (fun a b => (probability (FirstSymbolControl.formula false 9)
      (IsingGaugeReadout.length (FirstSymbolControl.formula false 9) 10) a b:ℝ)) ≤ 1/3) :
    31381059609 ≤ t :=
  IsingGaugeNoise.ten_bit_shots test.relative ((test.same _ _).symm ▸ yes) ((test.same _ _).symm ▸ no)

end PhysicalPnp.IsingJointReadout
