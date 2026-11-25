import PhysicalPnp.WiringAdaptiveProbeCapacity

/-! Each six-station block tests disjointness of two switch bits. The first
party controls source rows zero and five, the other party rows two and three.
An arbitrary scalar query on the numbered raw circuit splits additively. -/
namespace PhysicalPnp.WiringAdaptiveProbe.Disjointness

open SharingCircle (Order Reduced word rot)
open WiringProbeExchange (score)

abbrev Bits (b : ℕ) := Fin b → Bool

def base : Order 6 where
  toFun := ![2,4,0,5,1,3]
  invFun := ![2,4,0,5,1,3]
  left_inv := by decide
  right_inv := by decide

def optional (a b : Fin 6) (active : Bool) : Order 6 :=
  if active then Equiv.swap a b else Equiv.refl _

def dest (x y : Bool) : Order 6 := ((optional 0 5 x).trans (optional 2 3 y)).trans base

/-- All four reduced circuits use three distinct data positions in each row. -/
theorem proper : ∀ (x y : Bool) (i : Fin 6),
    i ≠ rot 6 i ∧ i ≠ dest x y i ∧ rot 6 i ≠ dest x y i := by decide

theorem nand : ∀ x y : Bool, (∃ a, Reduced (rot 6) (dest x y) a) ↔ ¬(x=true ∧ y=true) := by
  unfold Reduced
  decide +kernel

def number (b : ℕ) : Fin b × Fin 6 ≃ Fin (b*6) := finProdFinEquiv

def blocks (ps : Fin b → Order 6) : Order (b*6) :=
  let f : Equiv.Perm (Fin b × Fin 6) := {
    toFun := fun z => (z.1, ps z.1 z.2)
    invFun := fun z => (z.1, (ps z.1).symm z.2)
    left_inv := by rintro ⟨j,i⟩; simp
    right_inv := by rintro ⟨j,i⟩; simp }
  ((number b).symm.trans f).trans (number b)

@[simp] theorem block_at (ps : Fin b → Order 6) (j : Fin b) (i : Fin 6) :
    blocks ps (number b (j,i)) = number b (j,ps j i) := by simp [blocks]

def rail (b : ℕ) := blocks (fun _ : Fin b => rot 6)
def copies (x y : Bits b) := blocks (fun j => dest (x j) (y j))
def file (x y : Bits b) : Word := word (rail b) (copies x y)
def Separate (x y : Bits b) : Prop := ∀ j, ¬(x j=true ∧ y j=true)

theorem file_iff (x y : Bits b) : HistoryCNF.BinarySAT (file x y) ↔ Separate x y := by
  rw [file,SharingCircle.word_iff]
  constructor
  · rintro ⟨a,ok⟩ j
    apply (nand ..).mp
    exact ⟨fun i => a (number b (j,i)), fun i => by simpa [rail,copies] using ok (number b (j,i))⟩
  · intro h
    choose a good using fun j => (nand (x j) (y j)).mpr (h j)
    let model (v : Fin (b*6)) := a ((number b).symm v).1 ((number b).symm v).2
    refine ⟨model,fun v => ?_⟩
    obtain ⟨⟨j,i⟩, rfl⟩ := (number b).surjective v
    simpa [model,rail,copies] using good j i

theorem length_eq (x y u v : Bits b) : (file x y).length=(file u v).length :=
  SharingCircle.same_length ..

def west (i : Fin 6) : Bool := decide (i=0 ∨ i=5)

private theorem roles : ∀ (x y : Bool) (i : Fin 6),
    dest x y i = if west i then dest x false i else dest false y i := by decide

private def term (s : Setting) (z : Fin b × Fin 6) (target : Fin 6) : Digit :=
  let val (j : Fin b × Fin 6) := s.trial (WiringProbeExchange.DecisionCapacity.address (b*6) (number b j))
  s.weight (number b z).val * (1-(val z+val (z.1,rot 6 z.2)+val (z.1,target)))

def alice (s : Setting) (x : Bits b) : Digit :=
  ∑ z : Fin b × Fin 6, if west z.2 then term s z (dest (x z.1) false z.2) else 0

def bob (s : Setting) (y : Bits b) : Digit :=
  ∑ z : Fin b × Fin 6, if west z.2 then 0 else term s z (dest false (y z.1) z.2)

theorem split (s : Setting) (x y : Bits b) : meter (file x y) s = alice s x + bob s y := by
  simp only [meter,file,read_word,Option.getD_some]
  calc
    _ = ∑ z : Fin b × Fin 6, term s z (dest (x z.1) (y z.1) z.2) := by
      apply Eq.symm
      apply Fintype.sum_equiv (number b)
      rintro ⟨j,i⟩
      simp only [Function.comp_apply,rail,copies,block_at,term]
    _ = _ := by
      rw [alice,bob,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [roles (x z.1) (y z.1) z.2]
      cases h:west z.2 <;> simp [h]

end PhysicalPnp.WiringAdaptiveProbe.Disjointness
