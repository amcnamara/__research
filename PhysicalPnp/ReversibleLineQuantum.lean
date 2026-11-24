import PhysicalPnp.ReversibleLineComplexity
import PhysicalPnp.QuantumCausalSweep

/-!
# Ordinary computation inside the finite tensor-product circuit model

The classical gate table permutes computational basis states by an actual
two-site unitary. The order of layers below is the reverse-time convention of
QuantumCausalCircuit. Measurement is a fixed Boolean function of the final
symbol at site zero. All remaining output sites may contain history.
-/

namespace PhysicalPnp.ReversibleLine.Quantum

open QuantumCausalCircuit (Layer totalUnit layerUnit Preserves initialRegion expectation)
open QuantumCausalFiles (cells)
open QuantumSiteAlgebra (H Op pairUnit)
open QuantumSearchRegister (mode mode_norm)
open scoped InnerProductSpace
open private total_append from PhysicalPnp.QuantumCausalSweep

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

private def left (g : Gate A) (h : g.pos+1<N) : Fin N := ⟨g.pos,by omega⟩
private def right (g : Gate A) (h : g.pos+1<N) : Fin N := ⟨g.pos+1,h⟩

omit [Fintype A] [DecidableEq A] in
private theorem edge_ne (g : Gate A) (h : g.pos+1<N) : left g h ≠ right g h := by
  intro eq
  have := congrArg Fin.val eq
  simp [left,right] at this

def asGate (g : Gate A) (h : g.pos+1<N) : QuantumCausalCircuit.Gate (cells N A) where
  sites := {left g h,right g h}
  u := pairUnit (edge_ne g h) g.table
  forward := QuantumSiteAlgebra.pairUnit_mem _ (by simp) (by simp) _ _
  backward := QuantumSiteAlgebra.pairUnit_inv_mem _ (by simp) (by simp) _ _

def asLayer (g : Gate A) (h : g.pos+1<N) : Layer (cells N A) where
  gates := [asGate g h]
  independent := by simp [QuantumCausalCircuit.parallel]
  neighbors := by
    intro e he i hi j hj
    obtain rfl := List.mem_singleton.mp he
    simp only [asGate,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [left,right]
    omega

/-- Translate every serial gate to one norm-preserving adjacent layer. -/
def layers (N : ℕ) : (cs : List (Gate A)) → Fits N cs → List (Layer (cells N A))
  | [],_ => []
  | g::gs,ok => let h := (fits_cons N g gs).mp ok
    layers N gs h.2 ++ [asLayer g h.1]

theorem layers_depth (cs : List (Gate A)) (ok : Fits N cs) :
    (layers N cs ok).length=cs.length := by
  induction cs with
  | nil => rfl
  | cons g gs ih => simp [layers,ih]

theorem layers_unitary (cs : List (Gate A)) (ok : Fits N cs) :
    ∀ l ∈ layers N cs ok, ∀ g ∈ l.gates, Preserves (H:=H (Fin N) A) (g.u:Op _ A) := by
  induction cs with
  | nil => simp [layers]
  | cons g gs ih =>
    intro l hl e he
    rcases List.mem_append.mp hl with past | now
    · exact ih _ l past e he
    · obtain rfl := List.mem_singleton.mp now
      obtain rfl := List.mem_singleton.mp he
      exact QuantumSiteAlgebra.pairUnit_norm _ _

omit [Fintype A] [DecidableEq A] in
private theorem pair_agrees {i j : Fin N} (ne : i≠j) (p : Equiv.Perm (A×A)) (x : Fin N→A) :
    QuantumSiteAlgebra.pairWord i j p x=putPair i j p x := by
  funext k
  by_cases hi : k=i
  · subst k; rw [QuantumSiteAlgebra.pairWord_left ne,put_first]
  by_cases hj : k=j
  · subst k; rw [QuantumSiteAlgebra.pairWord_right,put_second ne]
  rw [QuantumSiteAlgebra.pairWord_away hi hj,put_other hi hj]

theorem layers_basis (cs : List (Gate A)) (ok : Fits N cs) (x : Fin N→A) :
    (totalUnit (layers N cs ok):Op _ A) (mode x) = mode (finitePerm N cs ok x) := by
  induction cs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    let h := (fits_cons N g gs).mp ok
    have step : (totalUnit [asLayer g h.1]:Op _ A) (mode x) =
        mode (putPair (left g h.1) (right g h.1) g.table x) := by
      simp only [totalUnit,layerUnit,asLayer,one_mul,mul_one,asGate]
      rw [QuantumSiteAlgebra.pairUnit_mode,pair_agrees (edge_ne g h.1)]
    rw [layers,total_append,Units.val_mul,Module.End.mul_apply,step,ih]
    rfl

/-- The accepting-symbol projector, supported on a single physical site. -/
def detector (i : Fin N) (read : A→Bool) : Op (Fin N) A :=
  QuantumSiteAlgebra.site i (fun a b => if a=b then (if read a then 1 else 0) else 0)

theorem detector_local (s : Finset (Fin N)) {i : Fin N} (hi : i∈s) (read : A→Bool) :
    detector i read ∈ (cells N A).algebra s := QuantumSiteAlgebra.site_mem s hi _

theorem detector_apply (i : Fin N) (read : A→Bool) (ψ : H (Fin N) A) (x : Fin N→A) :
    detector i read ψ x = if read (x i) then ψ x else 0 := by
  rw [detector,QuantumSiteAlgebra.site_apply]
  cases h : read (x i) <;> simp [h,ite_mul]
  exact congrArg (fun y : Fin N→A => ψ y) (Function.update_eq_self i x)

theorem detector_square (i : Fin N) (read : A→Bool) :
    detector i read * detector i read = detector i read := by
  apply LinearMap.ext
  intro ψ
  ext1 x
  simp only [Module.End.mul_apply,detector_apply]
  split <;> rfl

/-- A one-site computational-basis projection has the usual Born expectation
on an arbitrary (possibly entangled) register state. -/
theorem detector_expectation (i : Fin N) (read : A→Bool) (ψ : H (Fin N) A) :
    expectation (detector i read) ψ = (‖detector i read ψ‖^2 : ℝ) := by
  have equal : ⟪ψ,detector i read ψ⟫_ℂ = ⟪detector i read ψ,detector i read ψ⟫_ℂ := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [detector_apply]
    split <;> simp
  simpa [expectation,inner_self_eq_norm_sq_to_K] using equal

theorem detector_normalization (i : Fin N) (read : A→Bool) (ψ : H (Fin N) A) :
    ‖detector i read ψ‖^2 + ‖detector i (fun a => !(read a)) ψ‖^2=‖ψ‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [detector_apply]
  cases read (x i) <;> simp

theorem detector_basis (i : Fin N) (read : A→Bool) (x : Fin N→A) :
    detector i read (mode x)=if read (x i) then mode x else 0 := by
  ext1 y
  by_cases eq : y=x
  · subst y; cases h : read (x i) <;> simp [detector_apply,h]
  · cases hx : read (x i) <;> cases hy : read (y i) <;>
      simp [detector_apply,hx,hy,mode,EuclideanSpace.single_apply,eq]

/-- Any norm-preserving nearest-neighbor parallel layers may be used by a family.
The placement of input data, ancillas, and its single read port is fixed. -/
structure Family where
  Alphabet : Type
  [finite : Fintype Alphabet]
  [symbols : DecidableEq Alphabet]
  load : Bool → Mark → Alphabet
  read : Alphabet → Bool
  width : ℕ → ℕ
  positive : ∀ n, 0<width n
  program : (n : ℕ) → List (Layer (cells (width n) Alphabet))
  unitary : ∀ n, ∀ l ∈ program n, ∀ g ∈ l.gates,
    Preserves (H:=H (Fin (width n)) Alphabet) (g.u:Op _ Alphabet)

attribute [instance] Family.finite Family.symbols

def Family.initial (F : Family) (x : Word) (i : Fin (F.width x.length)) : F.Alphabet :=
  F.load (decide (i.val=0)) (layout x [] i.val)

def Family.born (F : Family) (x : Word) : ℝ :=
  let n := x.length
  let out := (totalUnit (F.program n):Op _ F.Alphabet) (mode (F.initial x))
  ‖detector ⟨0,F.positive n⟩ F.read out‖^2

def Family.Bounded (F : Family) : Prop :=
  ∃ w d : Polynomial ℕ, ∀ n, F.width n≤w.eval n ∧ (F.program n).length≤d.eval n

def Family.Decides (F : Family) (L : Language) : Prop :=
  ∀ x, if L x then 2/3≤F.born x else F.born x≤1/3

def InQuantumLineP (L : Language) : Prop := ∃ F : Family, F.Bounded ∧ F.Decides L

def lift (F : ReversibleLine.Family) : Family where
  Alphabet := F.Alphabet
  load := F.load
  read := F.read
  width := F.width
  positive := F.positive
  program n := layers _ _ (F.fits n)
  unitary n := layers_unitary _ (F.fits n)

theorem lift_born (F : ReversibleLine.Family) (x : Word) :
    (lift F).born x = if F.out x then 1 else 0 := by
  change ‖detector ⟨0,F.positive x.length⟩ F.read
    ((totalUnit (layers _ _ (F.fits x.length)):Op _ F.Alphabet) (mode (F.initial x)))‖^2=_
  rw [layers_basis,detector_basis]
  change ‖if F.out x then _ else _‖^2=_
  cases h : F.out x <;> simp [h,mode_norm]

theorem machine_born (M : Machine) (clock : ℕ → ℕ) (x : Word) (b : Bool)
    (done : (M.run (M.initial x []) (clock x.length)).control=.halt b) :
    (lift (family M.device (fun n => clock n+clock n+1))).born x = if b then 1 else 0 := by
  rw [lift_born,machine_output M clock x b done]

theorem reversible_subset {L : Language} (h : InReversibleP L) : InQuantumLineP L := by
  obtain ⟨F,⟨w,d,bound⟩,correct⟩ := h
  refine ⟨lift F,⟨w,d,fun n => ⟨(bound n).1,?_⟩⟩,fun x => ?_⟩
  · simpa [lift,layers_depth] using (bound n).2
  · rw [lift_born,correct]
    cases L x <;> norm_num

theorem p_subset {L : Language} (h : InP L) : InQuantumLineP L :=
  reversible_subset (p_subset_reversible h)

/-- A lower bound against the full bounded-error, finite-alphabet, parallel
local model on ordinary binary SAT inputs would separate P from NP. -/
theorem raw_sat_lower_separates (lower : ¬InQuantumLineP HistoryCNF.binarySATLanguage) :
    ¬PEqualsNP := fun eq => lower (p_subset ((eq _).mpr BinarySATMembership.inNP))

/-- Explicit depth form of the separation premise, allowing arbitrary
parallelism and any length-dependent layout of polynomial width. -/
theorem superpoly_depth_separates
    (lower : ∀ F : Family, (∃ w : Polynomial ℕ, ∀ n, F.width n≤w.eval n) →
      F.Decides HistoryCNF.binarySATLanguage →
      ∀ d : Polynomial ℕ, ∃ n, d.eval n < (F.program n).length) : ¬PEqualsNP := by
  apply raw_sat_lower_separates
  rintro ⟨F,⟨w,d,res⟩,correct⟩
  obtain ⟨n,lt⟩ := lower F ⟨w,fun n => (res n).1⟩ correct d
  exact (Nat.not_lt_of_ge (res n).2) lt

end
end PhysicalPnp.ReversibleLine.Quantum
