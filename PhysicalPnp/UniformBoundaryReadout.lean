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

end PhysicalPnp.UniformBoundaryReadout
