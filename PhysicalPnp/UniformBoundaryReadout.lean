import PhysicalPnp.GibbsPatterns
import PhysicalPnp.IsingPinnedClamps
import PhysicalPnp.IsingCertificatePins
import PhysicalPnp.FirstSymbolControl

/-! At unit fugacity, physical boundary votes induce an exactly uniform
assignment on the declared variables, including in the presence of the shared gauge. -/

namespace PhysicalPnp.UniformBoundaryReadout

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order)
open IsingPinnedFeasibility (Port gauge variablePort patchId address vote relative read)

abbrev Bits (d : ℕ) := Fin d → Bool

theorem patches_injective (F : Formula d) : Function.Injective (patchId F) := by
  intro p q h
  have same : address F p 0 = address F q 0 := by simp only [address,h]
  exact congrArg Prod.fst (IsingPinnedClamps.address_inj F (a₁:=(p,0)) (a₂:=(q,0)) same)

/-- Flip every stored spin of the chosen variable patches, leaving routed cable spins fixed. -/
def mask (F : Formula d) (u : Bits d) : IsingPatchLayout.Spin (order F) → Bool
  | .inl (p,_,_) => decide (∃ i, patchId F (variablePort i)=p ∧ u i=true)
  | .inr _ => false

def translate (F : Formula d) (u : Bits d) (x : State F) : State F := fun v => mask F u v ^^ x v

def portBit (u : Bits d) : Port d → Bool := Sum.elim (fun _ => false) u

theorem mask_address (F : Formula d) (u : Bits d) (p : Port d) (r : IsingPatchLayout.Side (order F)) :
    mask F u (address F p r)=portBit u p := by
  cases p <;> simp [mask,address,portBit,variablePort,(patches_injective F).eq_iff]

theorem translate_twice (F : Formula d) (u : Bits d) (x : State F) : translate F u (translate F u x)=x := by
  funext v
  cases h : mask F u v <;> simp [translate,h]

private theorem vote_congr (F : Formula d) (x y : State F) (p : Port d)
    (same : ∀ r, x (address F p r)=y (address F p r)) : vote F x p=vote F y p := by
  simp only [IsingPinnedFeasibility.vote_count,same]

theorem vote_translate (F : Formula d) (u : Bits d) (x : State F) (p : Port d) :
    vote F (translate F u x) p=(portBit u p ^^ vote F x p) := by
  cases bit : portBit u p with
  | false =>
    simpa only [Bool.false_xor] using vote_congr F (translate F u x) x p
      (fun r => by simp only [translate,mask_address,bit,Bool.false_xor])
  | true =>
    simp only [Bool.true_xor]
    rw [← IsingPinnedClamps.reverse_vote F x p]
    exact vote_congr F _ _ p (fun r => by simp only [translate,mask_address,bit,Bool.true_xor,SpinFlip.flip])

theorem read_translate (F : Formula d) (u : Bits d) (x : State F) (i : Fin d) :
    read F (translate F u x) i = (u i ^^ read F x i) := by
  simp only [IsingPinnedFeasibility.read,IsingPinnedFeasibility.relative,vote_translate,portBit,IsingPinnedFeasibility.gauge,variablePort,Sum.elim_inl,Sum.elim_inr,Bool.false_xor]
  cases vote F x (Sum.inl false) <;> cases u i <;> cases vote F x (Sum.inr i) <;> rfl

abbrev Fiber (F : Formula d) (v : Bits d) := {x : State F // read F x=v}
def zero (d : ℕ) : Bits d := fun _ => false

private theorem read_centered (F : Formula d) (x : State F) : read F (translate F (read F x) x)=zero d := by
  funext i
  simp [read_translate,zero]

private theorem read_from_zero (F : Formula d) (v : Bits d) (y : Fiber F (zero d)) :
    read F (translate F v y.val)=v := by
  funext i
  rw [read_translate,congrFun y.property i]
  simp [zero]

private def splitState {S A : Type*} (R : S → A) (U : A → S → S) (z : A)
    (twice : ∀ a x, U a (U a x)=x) (centered : ∀ x, R (U (R x) x)=z)
    (fromZero : ∀ a (y : {x // R x=z}), R (U a y.val)=a) : S ≃ A × {x // R x=z} where
  toFun x := (R x,⟨U (R x) x,centered x⟩)
  invFun p := U p.1 p.2.val
  left_inv x := twice _ x
  right_inv := by
    rintro ⟨a,y⟩
    apply Prod.ext (fromZero a y)
    apply Subtype.ext
    change U (R (U a y.val)) (U a y.val)=y.val
    rw [fromZero a y,twice]

/-- The physical configuration decomposes bijectively into its decoded assignment
and a configuration with every relative variable vote zero. -/
def productEquiv (F : Formula d) : State F ≃ Bits d × Fiber F (zero d) :=
  splitState (read F) (translate F) (zero d) (translate_twice F) (read_centered F) (read_from_zero F)

def fibreEquiv (F : Formula d) (v : Bits d) : Fiber F v ≃ Fiber F (zero d) where
  toFun x := (productEquiv F x.val).2
  invFun y := ⟨translate F v y.val,read_from_zero F v y⟩
  left_inv x := by apply Subtype.ext; change translate F v (translate F (read F x.val) x.val)=x.val; rw [x.property,translate_twice]
  right_inv y := by
    apply Subtype.ext
    change translate F (read F (translate F v y.val)) (translate F v y.val)=y.val
    rw [read_from_zero F v y,translate_twice]

theorem equal_fibers (F : Formula d) (a b : Bits d) : Fintype.card (Fiber F a)=Fintype.card (Fiber F b) :=
  Fintype.card_congr ((fibreEquiv F a).trans (fibreEquiv F b).symm)

private def restrictFirst {S A B : Type*} (R : S → A) (q : S ≃ A × B) (first : ∀ x, (q x).1=R x) (p : A → Prop) :
    {x : S // p (R x)} ≃ {a : A // p a} × B where
  toFun x := (⟨(q x.val).1,(first x.val).symm ▸ x.property⟩,(q x.val).2)
  invFun x := ⟨q.symm (x.1.val,x.2), by rw [← first,q.apply_symm_apply]; exact x.1.property⟩
  left_inv x := Subtype.ext (q.symm_apply_apply x.val)
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext (Subtype.ext (congrArg Prod.fst (q.apply_symm_apply (a.val,b))))
    change (q (q.symm (a.val,b))).2 = b
    exact congrArg (@Prod.snd A B) (q.apply_symm_apply (a.val,b))

private def splitEvent {S A : Type*} (R : S → A) (U : A → S → S) (z : A)
    (twice : ∀ a x, U a (U a x)=x) (centered : ∀ x, R (U (R x) x)=z)
    (fromZero : ∀ a (y : {x // R x=z}), R (U a y.val)=a) (p : A → Prop) :
    {x : S // p (R x)} ≃ {v : A // p v} × {x : S // R x=z} :=
  restrictFirst R (splitState R U z twice centered fromZero) (fun _ => rfl) p

def eventEquiv (F : Formula d) (event : Bits d → Prop) :
    {x : State F // event (read F x)} ≃ {v : Bits d // event v} × Fiber F (zero d) :=
  splitEvent (read F) (translate F) (zero d) (translate_twice F) (read_centered F) (read_from_zero F) event

theorem event_count (F : Formula d) (event : Bits d → Prop) [DecidablePred event] :
    Fintype.card {x : State F // event (read F x)} = Fintype.card {v : Bits d // event v} * Fintype.card (Fiber F (zero d)) :=
  (Fintype.card_congr (eventEquiv F event)).trans (Fintype.card_prod _ _)

theorem total_count (F : Formula d) :
    Fintype.card (State F)=2^d * Fintype.card (Fiber F (zero d)) := by
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_congr (productEquiv F)

noncomputable section

theorem uniform_fraction {V : Type*} [Fintype V] [DecidableEq V] (E : (V → Bool) → ℕ)
    (event : (V → Bool) → Prop) [DecidablePred event] :
    GibbsPatterns.probability E (1:ℝ) event =
      (Fintype.card {x : V → Bool // event x} : ℝ)/Fintype.card (V → Bool) := by
  classical
  simp [GibbsPatterns.probability,GibbsPatterns.mass,Fintype.card_subtype]

/-- Restriction to one factor of a finite product takes the uniform law to the uniform law. -/
theorem projection_ratio {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
    (R : S → A) (q : S ≃ A × B) (first : ∀ x, (q x).1=R x) (event : A → Prop) [DecidablePred event] :
    (Fintype.card {x : S // event (R x)} : ℝ)/Fintype.card S =
      (Fintype.card {a : A // event a} : ℝ)/Fintype.card A := by
  have eventCard := Fintype.card_congr (restrictFirst R q first event)
  rw [eventCard,Fintype.card_congr q,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem uniform_event (F : Formula d) (event : Bits d → Prop) [DecidablePred event] :
    GibbsPatterns.probability (IsingTwoTrackVerifier.energy F) (1:ℝ) (fun x => event (read F x)) =
      (Fintype.card {v : Bits d // event v} : ℝ)/(2:ℝ)^d := by
  have live : 0<Fintype.card (Fiber F (zero d)) := Fintype.card_pos_iff.mpr ⟨(productEquiv F (fun _ => false)).2⟩
  rw [uniform_fraction,event_count,total_count,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr live.ne')

theorem one_word (F : Formula d) (b : Bits d) :
    GibbsPatterns.probability (IsingTwoTrackVerifier.energy F) (1:ℝ) (fun x => read F x=b) = 1/(2:ℝ)^d := by
  rw [uniform_event F (fun v => v=b)]
  simp [Fintype.card_subtype]

def formulaCheck (F : Formula d) := GibbsPatterns.probability (IsingTwoTrackVerifier.energy F) (1:ℝ)
  (fun x => F.eval (read F x)=true)

theorem model_probability (F : Formula d) : formulaCheck F = (Fintype.card (ParsimoniousCNF.Models F):ℝ)/(2:ℝ)^d :=
  uniform_event F (fun a => F.eval a=true)

theorem verifier_rate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    formulaCheck (ParsimoniousCNF.verifierCNF V x w t) =
      (Fintype.card (Thermal.AcceptingCertificates V x w t):ℝ)/(2:ℝ)^(IsingCertificatePins.Vars V w t) := by
  rw [model_probability,ParsimoniousCNF.model_count V x w t total]

theorem control_variables (k : ℕ) : IsingCertificatePins.Vars FirstSymbolControl.verifier (k+1) 1 = 2*(k+1)+896 := by
  change (k+1)+((k+1)+896)=_
  omega

theorem control_rate (b : Bool) (k : ℕ) : formulaCheck (FirstSymbolControl.formula b k) =
    if b then ((2^(k+1+1)-1:ℕ):ℝ)/(2:ℝ)^(2*(k+1)+896) else 0 := by
  have h := model_probability (FirstSymbolControl.formula b k)
  change formulaCheck _ = _/(2:ℝ)^(IsingCertificatePins.Vars FirstSymbolControl.verifier (k+1) 1) at h
  rw [control_variables,FirstSymbolControl.models] at h
  cases b <;> simpa using h

theorem control_rare (k : ℕ) :
    formulaCheck (FirstSymbolControl.formula true k) < 1/(2:ℝ)^((k+1)+895) := by
  rw [control_rate,if_pos rfl]
  let w := k+1
  change ((2^(w+1)-1:ℕ):ℝ)/(2:ℝ)^(2*w+896) < 1/(2:ℝ)^(w+895)
  have numerator : ((2^(w+1)-1:ℕ):ℝ)<(2:ℝ)^(w+1) := by
    exact_mod_cast Nat.sub_lt (by positivity : 0<(2:ℕ)^(w+1)) Nat.zero_lt_one
  have cancel : (2:ℝ)^(w+1)/(2:ℝ)^(2*w+896) = 1/(2:ℝ)^(w+895) := by
    rw [show 2*w+896=(w+1)+(w+895) by omega,pow_add (2:ℝ) (w+1) (w+895)]
    simpa only [mul_one] using mul_div_mul_left (1:ℝ) ((2:ℝ)^(w+895)) (pow_pos (by norm_num : (0:ℝ)<2) (w+1)).ne'
  exact (div_lt_div_of_pos_right numerator (by positivity)).trans_eq cancel

end

end PhysicalPnp.UniformBoundaryReadout
