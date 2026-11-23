import PhysicalPnp.IsingPaths
import PhysicalPnp.IsingLayout
import PhysicalPnp.FixedBathVerifier

/-! Counting the original verifier's witnesses from a signed-pair, fixed-temperature
network. The read bit sits at the free end of one ordinary equality bond. -/

namespace PhysicalPnp.IsingVerifier

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns refRow)
open FixedBathVerifier (Side)

def ends (F : Formula d) (b : Bool) : IsingPaths.Ends (IsingGrid.Edge F) (Side F b) :=
  fun s e side => (IsingGrid.endpoint F e side).eval s.val

theorem macro_eq (F : Formula d) (b : Bool) (s : Side F b) :
    IsingPaths.macroEnergy (ends F b) s = IsingGrid.energy F s.val := rfl

def length (F : Formula d) (w : ℕ) := FixedBathVerifier.length w (Fintype.card (IsingGrid.Edge F))

def read (F : Formula d) (w : ℕ) := IsingPaths.read (ends F false) (ends F true) (length F w)

theorem count (F : Formula d) (w : ℕ) :
    read F w = Fintype.card (ParsimoniousCNF.Models F) % (FixedBathWire.radix (length F w)-1) :=
  (IsingPaths.read_count (ends F false) (ends F true) _ (IsingGrid.offset F)
    (fun s => IsingGrid.offset_le F s.val) (fun s => IsingGrid.offset_le F s.val) (IsingGrid.off_count F)).trans
      (congrArg (fun k => k % (FixedBathWire.radix (length F w)-1)) (IsingGrid.on_count F))

theorem witness_lt (V : Machine) (x : Word) (w t M : ℕ) :
    Fintype.card (Thermal.AcceptingCertificates V x w t) < FixedBathWire.radix (FixedBathVerifier.length w M)-1 := by
  have bound := Fintype.card_subtype_le
    (fun c : Thermal.Certificate w => (V.run (V.initial x (Thermal.word c)) t).control = .halt true)
  change Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ _ at bound
  have size := Thermal.certificate_count w
  have calibration := (FixedBathVerifier.calibration w M).1
  omega

theorem verifier_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    read (ParsimoniousCNF.verifierCNF V x w t) w = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  rw [count,ParsimoniousCNF.model_count V x w t total]
  exact Nat.mod_eq_of_lt (witness_lt V x w t _)

private def unpin (F : Formula d) (n : ℕ) :
    (Σ b, Side F b × ChainDecoration.Aux (IsingGrid.Edge F) n) ≃ IsingLayout.Field (rows F) (columns F) n where
  toFun z := (z.2.1.val,z.2.2)
  invFun z := ⟨z.1 (IsingGrid.readBit F),⟨z.1,rfl⟩,z.2⟩
  left_inv := by rintro ⟨b,⟨s,h⟩,x⟩; subst b; rfl
  right_inv _ := rfl

def placement (F : Formula d) (n : ℕ) := (unpin F n).trans (IsingLayout.fieldEquiv (rows F) (columns F) n)

private theorem split_sum (F : Formula d) (n : ℕ) (f : IsingLayout.Configuration (rows F) (columns F) n → ℚ) :
    (∑ s, f s) =
      (∑ z : Side F false × ChainDecoration.Aux (IsingGrid.Edge F) n, f (placement F n ⟨false,z⟩))+
      (∑ z : Side F true × ChainDecoration.Aux (IsingGrid.Edge F) n, f (placement F n ⟨true,z⟩)) := by
  rw [← (placement F n).sum_comp f,Fintype.sum_sigma,Fintype.sum_bool,add_comm]

theorem placed_energy (F : Formula d) (n : ℕ) (b : Bool) (s : Side F b × ChainDecoration.Aux (IsingGrid.Edge F) n) :
    IsingLayout.energy (IsingGrid.bond F) n (placement F n ⟨b,s⟩) = IsingPaths.microEnergy (ends F b) n s :=
  IsingLayout.layout_energy _ n (s.1.val,s.2)

def lamp (F : Formula d) (n : ℕ) (s : IsingLayout.Configuration (rows F) (columns F) n) : ℚ :=
  if s (.inl (IsingGrid.readBit F)) then 1 else 0

private theorem placed_lamp (F : Formula d) (n : ℕ) (b : Bool) (s : Side F b × ChainDecoration.Aux (IsingGrid.Edge F) n) :
    lamp F n (placement F n ⟨b,s⟩) = if b then 1 else 0 := by
  change (if s.1.val (IsingGrid.readBit F) then (1:ℚ) else 0)=_
  rw [s.1.property]

def population (F : Formula d) (n : ℕ) :=
  HotSampling.thermal (IsingLayout.energy (IsingGrid.bond F) n) 2 (lamp F n)

theorem end_spin (F : Formula d) (n : ℕ) :
    population F n = IsingPaths.population (ends F false) (ends F true) n := by
  let E := IsingLayout.energy (IsingGrid.bond F) n
  let z := HotReadout.fugacity 2
  change (∑ s, z^E s*lamp F n s)/(∑ s, z^E s)=_
  rw [split_sum F n (fun s => z^E s*lamp F n s),split_sum F n (fun s => z^E s)]
  simp only [E,placed_lamp,placed_energy,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,
    Finset.sum_const_zero,zero_add]
  rfl

def recordBits (F : Formula d) (n : ℕ) :=
  IsingPaths.bits (Fintype.card (IsingGrid.Bit F)) n (Fintype.card (IsingGrid.Edge F))

theorem verifier_reading (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (ticks : ℤ) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let n := length F w
    let L := recordBits F n
    let h := 2*L+3
    |population F n-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      IsingPaths.readTicks n L ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w t
  have sizes := Fintype.card_congr (PlanarVerifierReadout.splitSectors (refRow F) (columns F))
  simp only [Fintype.card_sigma,Fintype.sum_bool,PlanarSpinGrid.State,Fintype.card_fun,Fintype.card_bool] at sizes
  rw [end_spin,← verifier_count V x w t total]
  exact IsingPaths.finite_read (ends F false) (ends F true) _ _ ((Nat.add_comm _ _).le.trans sizes.le) ticks

noncomputable def budget (V : Machine) (s p : Polynomial ℕ) :=
  let r := PlanarVerifierReadout.resourcePolynomial V s p
  let edges := 9*r
  let lengthCap := s+1+2*edges
  r+lengthCap*edges+(lengthCap+1)*edges

theorem verifier_budget (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
    recordBits F (length F (s.eval x.length)) ≤ (budget V s p).eval x.length := by
  let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
  have verts : Fintype.card (IsingGrid.Bit F) ≤ r := (PlanarVerifierReadout.verifier_resources V s p x).2.2.1
  have edges : Fintype.card (IsingGrid.Edge F) ≤ 9*r := IsingGrid.verifier_edges V s p x
  have cap := (FixedBathVerifier.calibration (s.eval x.length) (Fintype.card (IsingGrid.Edge F))).2.2
  have len : length F (s.eval x.length) ≤ s.eval x.length+1+2*(9*r) := by unfold length; omega
  have sum := Nat.add_le_add (Nat.add_le_add verts (Nat.mul_le_mul len edges))
    (Nat.mul_le_mul (Nat.succ_le_succ len) edges)
  simpa only [recordBits,IsingPaths.bits,budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,F,r,Nat.succ_eq_add_one] using sum

def language (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  decide (0 < read (ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)) (s.eval x.length))

theorem p_equals_np_iff_ising : PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
    (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p) := by
  have same (V : Machine) (s p : Polynomial ℕ) (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p=FixedBathVerifier.language V s p := by
    funext x
    simp only [language,FixedBathVerifier.language,verifier_count V x _ _ (h x),FixedBathVerifier.verifier_count V x _ _ (h x)]
  rw [FixedBathVerifier.p_equals_np_iff_fixed_bath]
  exact ⟨fun solve V s p h => (same V s p h).symm ▸ solve V s p h,fun solve V s p h => same V s p h ▸ solve V s p h⟩

end PhysicalPnp.IsingVerifier
