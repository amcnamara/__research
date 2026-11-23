import PhysicalPnp.GroundReadoutGateAdaptiveExact
import PhysicalPnp.GroundReadoutGateResolution

/-! Count the faults detected by an adaptive tree against its actual number
of queries on uniform legal critical words. Each node may send each of its
answers to a different subtree. -/

namespace PhysicalPnp.GroundReadoutAdaptiveAccounting

open GroundReadoutTernaryCube (TernaryWord Cube members)
open GroundReadoutGateSoundLower (Row Closed criticalWord)
open GroundReadoutGateCorruption (fault)
open GroundReadoutGateAdaptiveExact (Tree)
open GroundReadoutGateResolution (Resolution Uniform)

noncomputable def changes (sign : Fin b → Bool) (t : Tree b) (w : TernaryWord b)
    (free : Finset (Fin b)) : Finset (Fin b) := by
  classical exact free.filter fun i => t.run (criticalWord sign w) ≠ t.run (fault sign w i)

noncomputable def steps (sign : Fin b → Bool) (t : Tree b) (w : TernaryWord b) : ℕ :=
  (t.transcript (criticalWord sign w)).length

private noncomputable def next (R : Row b → Prop) (y n : Tree b) (x : Row b) : Tree b :=
  if Tree.answer R x then y else n

private theorem run_next (R : Row b → Prop) (cl : Closed R) (y n : Tree b) (x : Row b) :
    (Tree.query R cl y n).run x = (next R y n x).run x := by
  cases h : Tree.answer R x <;> simp [Tree.run, next, h]

private theorem steps_next (sign : Fin b → Bool) (R : Row b → Prop) (cl : Closed R)
    (y n : Tree b) (w : TernaryWord b) :
    steps sign (.query R cl y n) w = 1 + steps sign (next R y n (criticalWord sign w)) w := by
  cases h : Tree.answer R (criticalWord sign w) <;> simp [steps, Tree.transcript, next, h, Nat.add_comm]

/-- A query answered uniformly on a child cube can add detectable fault
positions only among coordinates just revealed in reaching that cube. -/
private theorem on_cell (sign : Fin b → Bool) (R : Row b → Prop) (cl : Closed R)
    (y n : Tree b) (c d : Cube b) (sub : d.free ⊆ c.free)
    (reply : @Uniform b sign R (fun x => Classical.propDecidable (R x)) d)
    (ys : ∑ w ∈ members d, (changes sign y w d.free).card ≤ 18 * ∑ w ∈ members d, steps sign y w)
    (ns : ∑ w ∈ members d, (changes sign n w d.free).card ≤ 18 * ∑ w ∈ members d, steps sign n w) :
    ∑ w ∈ members d, (changes sign (.query R cl y n) w c.free).card ≤
      (members d).card * (c.free.card - d.free.card) +
      18 * ∑ w ∈ members d, steps sign (next R y n (criticalWord sign w)) w := by
  classical
  obtain ⟨a, honest, faulty⟩ := reply
  let child := if a then y else n
  have branch (x : Row b) (h : Tree.answer R x = a) : next R y n x = child := by simp [next,child,h]
  have hw (w) (h : w ∈ members d) := branch _ (honest w h)
  have step (w) (h : w ∈ members d) :
      (changes sign (.query R cl y n) w c.free).card ≤
      (c.free.card - d.free.card) + (changes sign child w d.free).card := by
    have cover : changes sign (.query R cl y n) w c.free ⊆
        (c.free \ d.free) ∪ changes sign child w d.free := by
      intro i mem
      obtain ⟨ic, different⟩ := Finset.mem_filter.mp mem
      by_cases id : i ∈ d.free
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨id,?_⟩
        simpa only [run_next,hw w h,branch _ (faulty w h i id)] using different
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ic,id⟩)
    simpa only [Finset.card_sdiff sub] using
      (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have inductionBound : ∑ w ∈ members d, (changes sign child w d.free).card ≤
      18 * ∑ w ∈ members d, steps sign child w := by
    cases a <;> simp [child] <;> assumption
  have cost : (∑ w ∈ members d, steps sign (next R y n (criticalWord sign w)) w) =
      ∑ w ∈ members d, steps sign child w := Finset.sum_congr rfl fun w h => by rw [hw w h]
  rw [cost]
  calc
    _ ≤ ∑ w ∈ members d, ((c.free.card - d.free.card) + (changes sign child w d.free).card) :=
      Finset.sum_le_sum step
    _ = (members d).card * (c.free.card - d.free.card) + ∑ w ∈ members d, (changes sign child w d.free).card := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left inductionBound _

theorem adaptive (sign : Fin b → Bool)
    (resolve : ∀ (R : Row b → Prop), Closed R → ∀ c : Cube b,
      @Resolution b sign R (fun x => Classical.propDecidable (R x)) c)
    (t : Tree b) (c : Cube b) :
    ∑ w ∈ members c, (changes sign t w c.free).card ≤ 18 * ∑ w ∈ members c, steps sign t w := by
  classical
  induction t generalizing c with
  | leaf v => simp [changes,steps,Tree.transcript,Tree.run]
  | query R cl y n iy ino =>
    let partition := resolve R cl c
    let tail := fun w => steps sign (next R y n (criticalWord sign w)) w
    calc
      _ = ∑ d ∈ partition.parts, ∑ w ∈ members d, (changes sign (.query R cl y n) w c.free).card :=
        (partition.sum_parts _).symm
      _ ≤ ∑ d ∈ partition.parts, ((members d).card * (c.free.card - d.free.card) +
          18 * ∑ w ∈ members d, tail w) :=
        Finset.sum_le_sum fun d hd => on_cell sign R cl y n c d (partition.free_subset d hd)
          (partition.response d hd) (iy d) (ino d)
      _ = (∑ d ∈ partition.parts, (members d).card * (c.free.card - d.free.card)) +
          18 * ∑ w ∈ members c, tail w := by
        rw [Finset.sum_add_distrib, ←Finset.mul_sum, partition.sum_parts]
      _ ≤ 18*(members c).card + 18*∑ w ∈ members c, tail w := Nat.add_le_add_right partition.cost _
      _ = _ := by simp [steps_next,Finset.sum_add_distrib,tail,Nat.mul_add]

end PhysicalPnp.GroundReadoutAdaptiveAccounting
