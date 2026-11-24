import PhysicalPnp.ClauseSyndromeReplicaSharpBoard
import PhysicalPnp.ClauseSyndromeCutProductDirectory

/-! A single third-copy count suffices on the very same disjoint-pair board
when the physical target contains at most two terminals. The additional local
state of three copies has four terminals and cannot contribute. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Sharp

open Cut
open scoped symmDiff
open private disjoint_tail from PhysicalPnp.ClauseSyndromeCutProduct
open private scope_card from PhysicalPnp.ClauseSyndromeCutOrder

private theorem of_equal_spin (cs ds : List (Cell r)) (h : ∀ x, spin cs x = spin ds x)
    (t : Signal r) : count cs t = count ds t := by
  have eq : (2:ℤ)^r*(count cs t : ℤ) = (2:ℤ)^r*(count ds t : ℤ) := by
    rw [← spectrum,← spectrum]
    simp only [h]
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero r (by decide : (2:ℤ) ≠ 0)) eq

/-- Three copies of one switch have 7 histories for each of off, left and
right, and 6 for their combined syndrome. If options coincide, the displayed
contributions add at the same syndrome. -/
theorem three_cons (c : Cell r) (cs : List (Cell r)) (t : Signal r) :
    count (copies (c::cs) 3) t =
      7*(count (copies cs 3) t + count (copies cs 3) (c.left ∆ t) +
        count (copies cs 3) (c.right ∆ t)) +
      6*count (copies cs 3) ((c.left ∆ c.right) ∆ t) := by
  have peel := of_equal_spin (copies (c::cs) 3) (c::c::c::copies cs 3) (fun x => by
    rw [copies_spin]
    change (factor c x * spin cs x)^3 = factor c x*(factor c x*(factor c x*spin (copies cs 3) x))
    rw [copies_spin]
    ring) t
  rw [peel]
  simp only [count,symmDiff_assoc,symmDiff_left_comm,symmDiff_symmDiff_cancel_left]
  omega

/-- The same one-reading formula holds for separated boards whenever the
target omits some coordinate of each cell's double-rail syndrome. -/
theorem third_without_double (cs : List (Cell r)) (sep : Product.Separate cs) (t : Signal r)
    (miss : ∀ c ∈ cs, ¬ c.left ∆ c.right ⊆ t) :
    count (copies cs 3) t = 7^cs.length * count cs t := by
  induction cs generalizing t with
  | nil => simp [copies]
  | cons c cs ih =>
    obtain ⟨away, tail⟩ := List.pairwise_cons.mp sep
    have smaller : ∀ d ∈ cs, ¬ d.left ∆ d.right ⊆ t :=
      fun d hd => miss d (List.mem_cons_of_mem _ hd)
    have within (d : Cell r) : d.left ∆ d.right ⊆ scope d := by
      intro v hv
      rcases Finset.mem_symmDiff.mp hv with hv | hv
      · exact Finset.mem_union_left _ hv.1
      · exact Finset.mem_union_right _ hv.1
    have replay (s : Signal r) (inc : s ⊆ scope c) :
        count (copies cs 3) (s ∆ t) = 7^cs.length * count cs (s ∆ t) := by
      apply ih tail
      intro d hd all
      apply smaller d hd
      intro v hv
      have off : v ∉ s := fun hs => Finset.disjoint_left.mp (away d hd) (inc hs) (within d hv)
      simpa [Finset.mem_symmDiff,off] using all hv
    have zero : count cs ((c.left ∆ c.right) ∆ t) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      have bounded := output_subset cs _ ((positive ..).mp pos)
      apply miss c List.mem_cons_self
      intro v hv
      by_contra absent
      have outside := Finset.disjoint_left.mp (disjoint_tail c cs away) (within c hv)
      exact outside (bounded (Finset.mem_symmDiff.mpr (Or.inl ⟨hv,absent⟩)))
    rw [three_cons,ih tail t smaller,replay c.left Finset.subset_union_left,
      replay c.right Finset.subset_union_right,replay _ (within c),zero,List.length_cons,pow_succ,count]
    ring

/-- On the same board witnessing the all-target lower bound, one third-copy
reading recovers every target of size at most two by division by `7^m`. -/
theorem two_terminal_one_sample (m : ℕ) (t : Signal (m*4)) (small : t.card ≤ 2) :
    count (copies (Order.batch m) 3) t = 7^m * count (Order.batch m) t := by
  have gap (c : Cell (m*4)) (member : c ∈ Order.batch m) : ¬ c.left ∆ c.right ⊆ t := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    rw [(Order.two_edges i).2.2.symmDiff_eq_sup]
    intro inc
    have cap := Finset.card_le_card inc
    change (scope (Order.cell i)).card ≤ t.card at cap
    rw [scope_card] at cap
    omega
  simpa only [Order.batch,List.length_map,List.length_finRange] using
    third_without_double (Order.batch m) (Product.batch_separate m) t gap

theorem two_terminal_rational (m : ℕ) (t : Signal (m*4)) (small : t.card ≤ 2) :
    (count (Order.batch m) t : ℚ) =
      (1/(7:ℚ)^m) * (count (copies (Order.batch m) 3) t : ℚ) := by
  rw [two_terminal_one_sample m t small, Nat.cast_mul, Nat.cast_pow]
  change _ = (1/(7:ℚ)^m) * ((7:ℚ)^m * _)
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (7:ℚ) ≠ 0)), one_mul]

/-- The first new third-copy outcome already appears at four terminals. -/
theorem one_switch_four_terminals :
    count (Order.batch 1) Finset.univ = 0 ∧ count (copies (Order.batch 1) 3) Finset.univ = 6 := by
  decide +kernel

end PhysicalPnp.ClauseSyndrome.Replica.Sharp
