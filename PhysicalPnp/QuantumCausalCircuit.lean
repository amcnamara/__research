import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic

/-! Exact propagation of observable support through disjoint parallel
layers. The local operator algebras for disjoint site sets commute.
Backward evolution conjugates by the actual invertible gates. On a line
a readout at cell zero after t nearest-neighbor layers belongs to the
algebra on cells 0 through t, for arbitrary parallelism at each layer. -/

namespace PhysicalPnp.QuantumCausalCircuit

variable {I R : Type*} [DecidableEq I] [Semiring R] [Algebra ℂ R]

structure Net (I R : Type*) [DecidableEq I] [Semiring R] [Algebra ℂ R] where
  algebra : Finset I→Subalgebra ℂ R
  mono : Monotone algebra
  disjoint : ∀{s t x y},Disjoint s t → x∈algebra s → y∈algebra t → Commute x y

structure Gate (N : Net I R) where
  sites : Finset I
  u : Rˣ
  forward : (u:R)∈N.algebra sites
  backward : (↑(u⁻¹):R)∈N.algebra sites

variable {N : Net I R}

def Gate.pull (g : Gate N) (a : R) := (↑(g.u⁻¹):R)*a*(g.u:R)

theorem Gate.quiet (g : Gate N) {a : R} {s : Finset I} (ha : a∈N.algebra s)
    (far : Disjoint s g.sites) : g.pull a=a := by
  have comm := N.disjoint far ha g.forward
  rw [Gate.pull,mul_assoc,comm.eq,←mul_assoc,Units.inv_mul,one_mul]

private theorem Gate.support (g : Gate N) {a : R} {s : Finset I} (ha : a∈N.algebra s) :
    g.pull a∈N.algebra (s∪g.sites) := by
  have inc : N.algebra g.sites≤N.algebra (s∪g.sites) := N.mono Finset.subset_union_right
  exact (N.algebra _).mul_mem ((N.algebra _).mul_mem (inc g.backward)
    (N.mono Finset.subset_union_left ha)) (inc g.forward)

def layer (gs : List (Gate N)) (a : R) := gs.foldr Gate.pull a

def parallel (gs : List (Gate N)) := gs.Pairwise (fun g h=>Disjoint g.sites h.sites)

private def spread : List (Gate N)→Finset I→Finset I
  | [],s=>s
  | g::gs,s=>if Disjoint s g.sites then spread gs s else spread gs s∪g.sites

private theorem mem_spread (gs : List (Gate N)) (s : Finset I) (i : I) :
    i∈spread gs s ↔ i∈s ∨ ∃g∈gs,¬Disjoint s g.sites ∧ i∈g.sites := by
  induction gs with
  | nil => simp [spread]
  | cons g gs ih =>
    by_cases far : Disjoint s g.sites
    · simp [spread,far,ih]
    · simp [spread,far,ih]; aesop

private theorem layer_support (gs : List (Gate N)) (sep : parallel gs) (s : Finset I)
    (a : R) (ha : a∈N.algebra s) : layer gs a∈N.algebra (spread gs s) := by
  induction gs with
  | nil => exact ha
  | cons g gs ih =>
    obtain ⟨away,rest⟩ := List.pairwise_cons.mp sep
    have held := ih rest
    change g.pull (layer gs a)∈_
    by_cases far : Disjoint s g.sites
    · have dis : Disjoint (spread gs s) g.sites := by
        apply Finset.disjoint_left.mpr
        intro i hi
        rcases (mem_spread gs s i).mp hi with core|⟨j,mj,_,hit⟩
        · exact Finset.disjoint_left.mp far core
        · exact Finset.disjoint_left.mp (away j mj).symm hit
      simpa only [spread,if_pos far,Gate.quiet g held dis] using held
    · simpa only [spread,if_neg far] using g.support held

def initialRegion (L t : ℕ) : Finset (Fin L) := Finset.univ.filter (fun j=>j.val≤t)

def adjacent {L : ℕ} {N : Net (Fin L) R} (g : Gate N) :=
  ∀i∈g.sites,∀j∈g.sites,i.val≤j.val+1

private theorem expands_one {L : ℕ} {N : Net (Fin L) R} (gs : List (Gate N)) (s : ℕ)
    (near : ∀g∈gs,adjacent g) : spread gs (initialRegion L s)⊆initialRegion L (s+1) := by
  intro i hi
  rcases (mem_spread gs _ i).mp hi with center|⟨g,mg,touches,hit⟩
  · simp [initialRegion] at center ⊢; omega
  · obtain ⟨j,jp,jg⟩ := Finset.not_disjoint_iff.mp touches
    have close := near g mg i hit j jg
    simp [initialRegion] at jp ⊢; omega

structure Layer {L : ℕ} (N : Net (Fin L) R) where
  gates : List (Gate N)
  independent : parallel gates
  neighbors : ∀g∈gates,adjacent g

/-- Layers are listed in reverse time order, starting beside the output. -/
def pull {L : ℕ} {N : Net (Fin L) R} (ls : List (Layer N)) (a : R) :=
  ls.foldl (fun v l=>layer l.gates v) a

theorem propagation {L : ℕ} {N : Net (Fin L) R} (ls : List (Layer N)) (k : ℕ) (a : R)
    (ha : a∈N.algebra (initialRegion L k)) : pull ls a∈N.algebra (initialRegion L (k+ls.length)) := by
  induction ls generalizing k a with
  | nil => simpa [pull] using ha
  | cons l ls ih =>
    have h := N.mono (expands_one l.gates k l.neighbors)
      (layer_support l.gates l.independent _ _ ha)
    simpa [pull,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) _ h

theorem far_commutes {L : ℕ} {N : Net (Fin L) R} (ls : List (Layer N)) (a : R)
    (origin : a∈N.algebra (initialRegion L 0)) (j : Fin L) (far : ls.length<j.val)
    (b : R) (localBit : b∈N.algebra {j}) : Commute (pull ls a) b := by
  have here : pull ls a∈N.algebra (initialRegion L ls.length) := by simpa using propagation ls 0 a origin
  apply N.disjoint _ here localBit
  simpa [Finset.disjoint_singleton_right,initialRegion] using far

end PhysicalPnp.QuantumCausalCircuit
