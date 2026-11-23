import PhysicalPnp.PinBatchSearch

/-!
Each node asks a simultaneous batch of OR queries. Both the contents and
size of the next batch may depend on every previous answer. A correct
deterministic reader has a nonempty input whose actual successive batch
sizes satisfy the product lower bound.
-/

namespace PhysicalPnp.PinRoundSearch

open PinBatchSearch (answers Nested)
variable {A : Type*} [DecidableEq A]

inductive Reader (A : Type*) : ℕ → Type _ where
  | done (a : A) : Reader A 0
  | ask {k r : ℕ} (Q : Fin k → Finset A) (next : Finset (Fin k) → Reader A r) : Reader A (r+1)

def run : {r : ℕ} → Reader A r → Finset A → A
  | _, .done a, _ => a
  | _, .ask Q next, w => run (next (answers Q w)) w

def widths : {r : ℕ} → Reader A r → Finset A → List ℕ
  | _, .done _, _ => []
  | _, @Reader.ask _ k _ Q next, w => k :: widths (next (answers Q w)) w

def capacity : List ℕ → ℕ
  | [] => 1
  | k::ks => (k+1)*capacity ks

theorem widths_length (T : Reader A r) (w : Finset A) : (widths T w).length = r := by
  induction T with
  | done a => rfl
  | ask Q next ih => simp [widths, ih]

private theorem largest_cell {X Y : Type*} [DecidableEq Y] (C : Finset X) (f : X → Y)
    (nonempty : C.Nonempty) : ∃ y ∈ C.image f,
    C.card ≤ (C.image f).card * (C.filter (fun x => f x=y)).card := by
  let size (y : Y) := (C.filter (fun x => f x=y)).card
  obtain ⟨y,hy,maximal⟩ := (C.image f).exists_max_image size (nonempty.image f)
  refine ⟨y,hy,?_⟩
  calc
    C.card = ∑ i ∈ C.image f, size i := Finset.card_eq_sum_card_image f C
    _ ≤ ∑ _i ∈ C.image f, size y := Finset.sum_le_sum maximal
    _ = _ := by simp [size]

/-- Each possible first reply cuts out a subchain. Choose a largest one and
continue there. Its final witness realizes every charged batch on this path. -/
theorem chain_path (T : Reader A r) (C : Finset (Finset A)) (nonempty : C.Nonempty)
    (chain : Nested C) (distinct : Set.InjOn (run T) C) :
    ∃ w ∈ C, C.card ≤ capacity (widths T w) := by
  induction T generalizing C with
  | done a =>
    obtain ⟨w,hw⟩ := nonempty
    have sub : C ⊆ {w} := fun v hv => Finset.mem_singleton.mpr (distinct hv hw rfl)
    exact ⟨w,hw,by simpa only [Finset.card_singleton] using Finset.card_le_card sub⟩
  | @ask k r Q next ih =>
    obtain ⟨s,hs,size⟩ := largest_cell C (answers Q) nonempty
    let D := C.filter fun v => answers Q v = s
    have inside {v} (h : v ∈ D) : v ∈ C ∧ answers Q v = s := Finset.mem_filter.mp h
    have full : D.Nonempty := by
      obtain ⟨v,hv,rv⟩ := Finset.mem_image.mp hs
      exact ⟨v,Finset.mem_filter.mpr ⟨hv,rv⟩⟩
    have nested : Nested D := fun v hv w hw => chain v (inside hv).1 w (inside hw).1
    have separate : Set.InjOn (run (next s)) D := by
      intro v hv w hw same
      apply distinct (inside hv).1 (inside hw).1
      simpa only [run, (inside hv).2, (inside hw).2] using same
    obtain ⟨w,hw,deep⟩ := ih s D full nested separate
    refine ⟨w,(inside hw).1,?_⟩
    rw [widths, (inside hw).2, capacity]
    exact size.trans (Nat.mul_le_mul (PinBatchSearch.batch_chain Q C chain) deep)

theorem product_lower (T : Reader A r) (pool : Finset A) (nonempty : pool.Nonempty)
    (correct : ∀ w ⊆ pool, w.Nonempty → run T w ∈ w) :
    ∃ w ⊆ pool, w.Nonempty ∧ pool.card ≤ capacity (widths T w) := by
  obtain ⟨C,chain,inside,distinct,labels⟩ := PinBatchSearch.removal_chain (run T) pool correct
  have size : C.card = pool.card :=
    (Finset.card_image_of_injOn distinct).symm.trans (congrArg Finset.card labels)
  have pos : C.Nonempty := Finset.card_pos.mp (by rw [size]; exact Finset.card_pos.mpr nonempty)
  obtain ⟨w,hw,heavy⟩ := chain_path T C pos chain distinct
  exact ⟨w,(inside w hw).1,(inside w hw).2,size ▸ heavy⟩

end PhysicalPnp.PinRoundSearch
