import PhysicalPnp.IsingVerifier
import PhysicalPnp.IsingGaugeLayout
import PhysicalPnp.SpinFlip

/-! The fixed-temperature, field-free verifier. Its answer resides in the
relative orientation of two spins in a single cell. Every individual spin is fair. -/

namespace PhysicalPnp.IsingGaugeReadout

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns problem)
open IsingGaugeGrid (Vertex Edge gauge referenceSite readAt)
open IsingGaugeLayout (base Spin Configuration)

set_option synthInstance.maxSize 256

abbrev Space (F : Formula d) (n : ℕ) := Configuration (rows F) (columns F) n
abbrev Ref (F : Formula d) (n : ℕ) : Spin (rows F) (columns F) n := .inl (.inr (referenceSite F))
abbrev Leaf (F : Formula d) (n : ℕ) : Spin (rows F) (columns F) n := .inl (.inl (IsingGrid.readBit F))

theorem same_cell (F : Formula d) (n : ℕ) :
    IsingGaugeLayout.place (problem F) (Ref F n) = IsingGaugeLayout.place (problem F) (Leaf F n) := rfl

def observed (F : Formula d) (n : ℕ) (x : Space F n) := readAt F (referenceSite F) (base x)

theorem reads_disagreement (F : Formula d) (n : ℕ) (x : Space F n) :
    observed F n x = xor (x (Leaf F n)) (x (Ref F n)) := by
  change (if x (Ref F n) then !(x (Leaf F n)) else x (Leaf F n))=_
  cases x (Leaf F n) <;> cases x (Ref F n) <;> rfl

private theorem signed_flip (s : X→Bool) (v : X × Bool) :
    (IsingGates.Lit.spin v.1 v.2).eval (SpinFlip.flip s)= !((IsingGates.Lit.spin v.1 v.2).eval s) := by
  cases v with | mk a sign => cases sign <;> rfl

theorem energy_flip (F : Formula d) (n : ℕ) (x : Space F n) :
    IsingGaugeLayout.energy F n (SpinFlip.flip x)=IsingGaugeLayout.energy F n x := by
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro l _
  let a := IsingGaugeLayout.signedPort F n e l false
  let b := IsingGaugeLayout.signedPort F n e l true
  let ev (v : Spin (rows F) (columns F) n × Bool) := (IsingGates.Lit.spin v.1 v.2).eval
  change HotChain.mismatch (ev a (SpinFlip.flip x)) (ev b (SpinFlip.flip x))=HotChain.mismatch (ev a x) (ev b x)
  exact (congrArg₂ HotChain.mismatch (signed_flip x a) (signed_flip x b)).trans (SpinFlip.mismatch _ _)

/-- The global symmetry holds at every positive real fugacity on the
actual placed lattice, including spins inside the readout paths. -/
theorem every_spin_fair (F : Formula d) (n : ℕ) (i : Spin (rows F) (columns F) n) {z : ℝ} (positive : 0<z) :
    BathCalibration.probability (fun x : Space F n => x i) (fun x => z^IsingGaugeLayout.energy F n x)=1/2 :=
  SpinFlip.half (SpinFlip.spinEquiv _) _ _ (fun _ => rfl)
    (fun x => congrArg (fun e => z^e) (energy_flip F n x)) (fun _ => pow_pos positive _)

def population (F : Formula d) (n : ℕ) :=
  BathCalibration.probability (observed F n) (fun x => (1/2:ℚ)^IsingGaugeLayout.energy F n x)

abbrev Side (F : Formula d) (b : Bool) := {s : IsingGaugeGrid.State F //
  gauge F s (referenceSite F)=false ∧ readAt F (referenceSite F) s=b}

instance (F : Formula d) (b : Bool) : Nonempty (Side F b) :=
  ⟨⟨IsingGaugeGrid.frame F false (fun _ => b),rfl,rfl⟩⟩

def ends (F : Formula d) (b : Bool) : IsingPaths.Ends (Edge F) (Side F b) :=
  fun s => IsingGaugeLayout.ends F s.val

theorem macro_eq (F : Formula d) (b : Bool) (s : Side F b) :
    IsingPaths.macroEnergy (ends F b) s=IsingGaugeGrid.energy F s.val := rfl

def ground (F : Formula d) (b : Bool) :
    {s : Side F b // IsingPaths.macroEnergy (ends F b) s=IsingGrid.offset F} ≃ IsingGrid.Ground F b :=
  (show _ ≃ IsingGaugeGrid.GroundAt F (referenceSite F) false b from
    ⟨fun s => ⟨s.val.val,s.val.property.1,s.val.property.2,s.property⟩,
      fun s => ⟨⟨s.val,s.property.1,s.property.2.1⟩,s.property.2.2⟩,fun _ => rfl,fun _ => rfl⟩).trans
      (IsingGaugeGrid.local_ground_equiv F false b)

abbrev Pinned (F : Formula d) (n : ℕ) := {x : Space F n // x (Ref F n)=false}

private def placement (F : Formula d) (n : ℕ) :
    (Σ b, Side F b × ChainDecoration.Aux (Edge F) n) ≃ Pinned F n where
  toFun z := ⟨IsingGaugeLayout.fieldEquiv _ _ n (z.2.1.val,z.2.2),z.2.1.property.1⟩
  invFun x := ⟨observed F n x.val,⟨base x.val,x.property,rfl⟩,IsingGaugeLayout.aux x.val⟩
  left_inv := by rintro ⟨b,⟨s,_,h⟩,u⟩; subst b; rfl
  right_inv x := Subtype.ext ((IsingGaugeLayout.fieldEquiv _ _ n).apply_symm_apply x.val)

private theorem split_sum (F : Formula d) (n : ℕ) (f : Pinned F n → ℚ) :
    (∑ x, f x) =
      (∑ s : Side F false × ChainDecoration.Aux (Edge F) n, f (placement F n ⟨false,s⟩))+
      (∑ s : Side F true × ChainDecoration.Aux (Edge F) n, f (placement F n ⟨true,s⟩)) := by
  rw [← (placement F n).sum_comp f,Fintype.sum_sigma,Fintype.sum_bool,add_comm]

private theorem placed_energy (F : Formula d) (n : ℕ) (b : Bool) (s : Side F b × ChainDecoration.Aux (Edge F) n) :
    IsingGaugeLayout.energy F n (placement F n ⟨b,s⟩).val = IsingPaths.microEnergy (ends F b) n s :=
  IsingGaugeLayout.layout_energy F n (s.1.val,s.2)

private theorem placed_read (F : Formula d) (n : ℕ) (b : Bool) (s : Side F b × ChainDecoration.Aux (Edge F) n) :
    observed F n (placement F n ⟨b,s⟩).val=b := s.1.property.2

/-- The two gauge orbits cancel in this normalized measurement. The physical
mass sums over every spin without a pin or an external field. -/
theorem relative_pair (F : Formula d) (n : ℕ) :
    population F n=IsingPaths.population (ends F false) (ends F true) n := by
  let mass (x : Space F n) := (1/2:ℚ)^IsingGaugeLayout.energy F n x
  have orient (x : Space F n) : observed F n (SpinFlip.flip x)=observed F n x := by
    simp only [reads_disagreement,SpinFlip.flip]
    cases x (Leaf F n) <;> cases x (Ref F n) <;> rfl
  rw [population,SpinFlip.relative SpinFlip.flip SpinFlip.flip_twice (fun x : Space F n => x (Ref F n))
    (fun _ => rfl) _ _ orient (fun x => congrArg (fun e => (1/2:ℚ)^e) (energy_flip F n x))]
  change (∑ x : Pinned F n, if observed F n x.val then mass x.val else 0)/(∑ x : Pinned F n, mass x.val)=_
  rw [split_sum F n (fun x => if observed F n x.val then mass x.val else 0),
      split_sum F n (fun x => mass x.val)]
  simp only [mass,placed_read,placed_energy,Bool.false_eq_true,if_false,if_true,Finset.sum_const_zero,zero_add]
  rfl

def length (F : Formula d) (w : ℕ) := FixedBathVerifier.length w (Fintype.card (Edge F))

def read (F : Formula d) (w : ℕ) := ReferenceReadout.decode (FixedBathWire.radix (length F w)-1)
  (ReferenceReadout.odds (population F (length F w)))

theorem read_eq (F : Formula d) (w : ℕ) : read F w=IsingPaths.read (ends F false) (ends F true) (length F w) := by
  rw [read,relative_pair]; rfl

theorem verifier_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    read (ParsimoniousCNF.verifierCNF V x w t) w = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  let F := ParsimoniousCNF.verifierCNF V x w t
  have lo (b : Bool) (s : Side F b) : IsingGrid.offset F ≤ IsingPaths.macroEnergy (ends F b) s :=
    IsingGaugeGrid.offset_le F s.val
  have off := (Fintype.card_congr (ground F false)).trans (IsingGrid.off_count F)
  have onE := (Fintype.card_congr (ground F true)).trans (IsingGrid.verifier_ground V x w t total)
  change read F w=_
  rw [read_eq,IsingPaths.read_count _ _ _ _ (lo false) (lo true) off,onE]
  exact Nat.mod_eq_of_lt (IsingVerifier.witness_lt V x w t _)

private def splitMacro (F : Formula d) : (Σ b, Side F b) ≃ {s : IsingGaugeGrid.State F // gauge F s (referenceSite F)=false} where
  toFun z := ⟨z.2.val,z.2.property.1⟩
  invFun s := ⟨readAt F (referenceSite F) s.val,s.val,s.property,rfl⟩
  left_inv := by rintro ⟨b,s,_,h⟩; subst b; rfl
  right_inv _ := rfl

theorem side_bound (F : Formula d) : Fintype.card (Side F false)+Fintype.card (Side F true) ≤ 2^Fintype.card (Vertex F) := by
  have sizes := Fintype.card_congr (splitMacro F)
  have upper := Fintype.card_subtype_le (fun s : IsingGaugeGrid.State F => gauge F s (referenceSite F)=false)
  rw [Fintype.card_sigma,Fintype.sum_bool] at sizes
  rw [Nat.add_comm,sizes]
  simpa only [IsingGaugeGrid.State,Fintype.card_fun,Fintype.card_bool] using upper

def recordBits (F : Formula d) (n : ℕ) := IsingPaths.bits (Fintype.card (Vertex F)) n (Fintype.card (Edge F))

theorem verifier_reading (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (ticks : ℤ) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let n := length F w
    let L := recordBits F n
    let h := 2*L+3
    |population F n-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      IsingPaths.readTicks n L ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w t
  rw [relative_pair,← verifier_count V x w t total,read_eq]
  exact IsingPaths.finite_read (ends F false) (ends F true) _ _ (side_bound F) ticks

noncomputable def budget (V : Machine) (s p : Polynomial ℕ) :=
  let r := PlanarVerifierReadout.resourcePolynomial V s p
  let edges := 11*r
  let lengthCap := s+1+2*edges
  5*r+lengthCap*edges+(lengthCap+1)*edges

theorem verifier_budget (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
    recordBits F (length F (s.eval x.length)) ≤ (budget V s p).eval x.length := by
  let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
  obtain ⟨verts,edges⟩ := IsingGaugeGrid.verifier_resources V s p x
  have cap := (FixedBathVerifier.calibration (s.eval x.length) (Fintype.card (Edge F))).2.2
  have len : length F (s.eval x.length) ≤ s.eval x.length+1+2*(11*r) := by
    change Fintype.card (Edge F) ≤ 11*r at edges
    unfold length
    omega
  have sum := Nat.add_le_add (Nat.add_le_add verts (Nat.mul_le_mul len edges))
    (Nat.mul_le_mul (Nat.succ_le_succ len) edges)
  simpa only [recordBits,IsingPaths.bits,budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,F,r,Nat.succ_eq_add_one] using sum

def language (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  decide (0<read (ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)) (s.eval x.length))

theorem p_equals_np_iff_relative_pair : PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
    (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p) := by
  have same (V : Machine) (s p : Polynomial ℕ) (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p=IsingVerifier.language V s p := by
    funext x
    simp only [language,IsingVerifier.language,verifier_count V x _ _ (h x),IsingVerifier.verifier_count V x _ _ (h x)]
  rw [IsingVerifier.p_equals_np_iff_ising]
  exact ⟨fun solve V s p h => (same V s p h).symm ▸ solve V s p h,fun solve V s p h => same V s p h ▸ solve V s p h⟩

end PhysicalPnp.IsingGaugeReadout
