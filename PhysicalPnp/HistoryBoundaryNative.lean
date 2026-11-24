import PhysicalPnp.HistoryBoundaryPreparation
import PhysicalPnp.HistoryBoundaryMonotone
import PhysicalPnp.ConeLoaderComparison

/-! Ordinary deterministic time for the existential source language of a
local verifier with increasing boundary loading, update and acceptance.
A fixed one-head program prepares the maximum certificate, then simulates
the required local observation at its polynomial deadline. -/
namespace PhysicalPnp.HistoryBoundaryNative

open HistoryBoundaryMonotone
open private at_delimiter from PhysicalPnp.HistoryBoundaryPreparation

def Verifies (L : Language) (D : LocalDevice) (s t : Polynomial ℕ) : Prop :=
  ∀x : Word,L x=true ↔ ∃w : Word,w.length≤s.eval x.length ∧
    D.read (evolve D.tick (Verification.loadPair D x w) (t.eval x.length) 0)=true

def fixedRead (D : LocalDevice) (s t : Polynomial ℕ) (b : Bool) : Language := fun x=>
  D.read (evolve D.tick (Verification.loadPair D x (List.replicate (s.eval x.length) b)) (t.eval x.length) 0)

/-- A deterministic paired local read can itself be run on a single input
when the certificate is filled by the uniform polynomial preparation. -/
theorem fixed_inP (D : LocalDevice) (s t : Polynomial ℕ) (b : Bool) : InP (fixedRead D s t b) := by
  letI : Fintype D.State := D.finiteState
  obtain ⟨M,q,run⟩:=ConeLoader.paired_machine D (Fintype.equivFin D.State) t
    (UnaryClock.polynomial_pair_deadline t)
  exact paired_pullback _ (prepares s b) M q _ (fun x=>run x _)

theorem source_eq (L : Language) (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (s t : Polynomial ℕ) (verifies : Verifies L D s t) : L=fixedRead D s t true := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [verifies x]
  constructor
  · rintro ⟨w,short,yes⟩
    exact inc.accept (ordered_evolution D inc _ _ (ordered_load D inc x w _ short) _ _) yes
  · intro yes; exact ⟨List.replicate (s.eval x.length) true,by simp,yes⟩

/-- Any source language presented by these monotone verifier hypotheses
belongs to ordinary P in the same bounded single-head machine model. -/
theorem source_inP (L : Language) (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (s t : Polynomial ℕ) (verifies : Verifies L D s t) : InP L := by
  rw [source_eq L D inc s t verifies]
  exact fixed_inP D s t true

/-- The source language of the actual native verifier file has a deterministic
polynomial decider whenever the horizon covers the segmented initial row. -/
theorem file_source_inP (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (e : D.State≃Fin k) (s t z : Polynomial ℕ)
    (width : ∀n,t.eval n=n+s.eval n+z.eval n) :
    InP (fun x=>HistoryCNF.binarySATLanguage (HistoryWriter.Logical.file D e x
      (s.eval x.length) (t.eval x.length) (z.eval x.length))) := by
  have h : (fun x=>HistoryCNF.binarySATLanguage (HistoryWriter.Logical.file D e x
      (s.eval x.length) (t.eval x.length) (z.eval x.length)))=fixedRead D s t true :=
    funext (fun x=>top_file D inc e x _ _ _ (width x.length))
  rw [h]
  exact fixed_inP D s t true

/-- The two words have the same length and each already true public bit
stays true. This distinguishes a change of raw data from witness extension. -/
def PublicBelow (x y : Word) : Prop := x.length=y.length ∧ ∀i : ℕ,x[i]?=some true → y[i]?=some true

private theorem public_load (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (x y w : Word) (bits : PublicBelow x y) (i : ℤ) :
    Verification.loadPair D x w i≤Verification.loadPair D y w i := by
  unfold Verification.loadPair
  by_cases neg : i<0
  · simp [layout,neg]
  lift i to ℕ using le_of_not_gt neg
  by_cases small : i<x.length
  · have small' : i<y.length := bits.1 ▸ small
    rw [input_mark x w ⟨i,small⟩,input_mark y w ⟨i,small'⟩]
    have yes : x[i]=true → y[i]=true := by simpa [small,small'] using bits.2 i
    cases hx : x[i] <;> cases hy : y[i] <;> simp_all [inc.pins]
  by_cases at_ : i=x.length
  · subst i
    have eq : layout x w (x.length:ℤ)=layout y w (x.length:ℤ) := by
      rw [at_delimiter,bits.1,at_delimiter]
    rw [eq]
  · rw [past_input x w i (by omega),past_input y w i (by have :=bits.1; omega),bits.1]

/-- The same conditions also impose monotonicity under public zero-to-one
changes at fixed length, even if the verifier uses a certificate. -/
theorem public_mono (L : Language) (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (s t : Polynomial ℕ) (verifies : Verifies L D s t) {x y : Word} (bits : PublicBelow x y) :
    L x=true → L y=true := by
  intro yes
  obtain ⟨w,short,hit⟩:=(verifies x).mp yes
  apply (verifies y).mpr
  refine ⟨w,bits.1 ▸ short,?_⟩
  have le:=ordered_evolution D inc _ _ (public_load D inc x y w bits) (t.eval y.length) 0
  exact inc.accept le (by simpa only [←bits.1] using hit)

def firstFalse : Language := fun x=>decide (x.head?=some false)

private def firstMachine : Machine where
  extraStates:=0
  workSymbols:=0
  transition _ m:=⟨.stay,.halt (decide (m=.inl (.bit false))),m⟩

theorem first_false_inP : InP firstFalse := by
  refine ⟨firstMachine,1,?_⟩
  intro x
  rw [Polynomial.eval_one]
  cases x with
  | nil=>rfl
  | cons b bs=>cases b <;> rfl

theorem first_false_no_verifier (D : LocalDevice) [Preorder D.State] (inc : Increasing D)
    (s t : Polynomial ℕ) : ¬Verifies firstFalse D s t := by
  intro h
  have raised : PublicBelow [false] [true] := by
    refine ⟨rfl,?_⟩
    intro i; cases i <;> simp
  exact Bool.noConfusion (public_mono firstFalse D inc s t h raised rfl)

end PhysicalPnp.HistoryBoundaryNative
