import PhysicalPnp.Frontier

/-! Every pairwise co-occurring set of variables is live at a common stage
of a linear schedule. This detects a full-width obstruction using only binary clauses. -/

namespace PhysicalPnp.Frontier.Clique

open Std.Sat
open Program

private def named {α : Type} {w : ℕ} (live : Fin w → α) (x : α) : Prop := ∃ i, live i = x

private def occurs {α : Type} (x : α) (c : CNF.Clause α) : Prop := ∃ b, (x, b) ∈ c

/-- The clause containing a pair may depend on that pair. -/
def coOccurs {α : Type} (f : CNF α) (x y : α) : Prop :=
  ∃ c ∈ f, occurs x c ∧ occurs y c

private theorem relabel_named {α : Type} {w : ℕ} (c : CNF.Clause (Fin w))
    (live : Fin w → α) {x : α} (hx : occurs x (c.relabel live)) : named live x := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨⟨i, sign⟩, _, he⟩ := List.mem_map.mp hb
  exact ⟨i, congrArg Prod.fst he⟩

private theorem emitted_name {α : Type} {w h : ℕ} (p : Program w h) (live : Fin w → α)
    (past : Fin h → α) {x : α} {c : CNF.Clause α} (hc : c ∈ p.emit live past)
    (hx : occurs x c) : named live x ∨ named past x := by
  induction p with
  | start => simp [emit] at hc
  | fresh p ih =>
    rcases ih _ _ hc with ⟨j, hj⟩ | hp
    · exact Or.inl ⟨j.succ, hj⟩
    · exact Or.inr hp
  | check p d ih =>
    rcases List.mem_cons.mp hc with rfl | htail
    · exact Or.inl (relabel_named d live hx)
    · exact ih _ _ htail
  | forget i p ih =>
    rcases ih _ _ hc with ⟨j, hj⟩ | ⟨j, hj⟩
    · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨l, rfl⟩
      · exact Or.inr ⟨0, by simpa [place] using hj⟩
      · exact Or.inl ⟨l, by simpa [place] using hj⟩
    · exact Or.inr ⟨j.succ, hj⟩

private structure Naming {α : Type} {w h : ℕ} (live : Fin w → α) (past : Fin h → α) : Prop where
  live_inj : Function.Injective live
  past_inj : Function.Injective past
  disjoint : ∀ i j, live i ≠ past j

private theorem Naming.drop {α : Type} {w h : ℕ} {live : Fin (w + 1) → α} {past : Fin h → α}
    (n : Naming live past) : Naming (Fin.tail live) past where
  live_inj := fun _ _ he => Fin.succ_inj.mp (n.live_inj he)
  past_inj := n.past_inj
  disjoint := fun i j => n.disjoint i.succ j

private theorem Naming.restore {α : Type} {w h : ℕ} {live : Fin w → α} {past : Fin (h + 1) → α}
    (n : Naming live past) (i : Fin (w + 1)) :
    Naming (place i (past 0) live) (Fin.tail past) where
  live_inj := by
    intro j l he
    rcases i.eq_self_or_eq_succAbove j with hj | ⟨a, hj⟩ <;> subst j <;>
      rcases i.eq_self_or_eq_succAbove l with hl | ⟨b, hl⟩ <;> subst l <;> simp_all [place]
    · exact (n.disjoint b 0 he.symm).elim
    · exact (n.disjoint a 0 he).elim
    · exact n.live_inj he
  past_inj := fun _ _ he => Fin.succ_inj.mp (n.past_inj he)
  disjoint := by
    intro j l he
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨a, rfl⟩
    · have hcast : past 0 = past l.succ := by simpa [place, Fin.tail] using he
      exact l.succ_ne_zero (n.past_inj hcast).symm
    · exact n.disjoint a l.succ (by simpa [place, Fin.tail] using he)

/-- Some stage of this schedule holds all names in S simultaneously. A check
leaves the live set unchanged. The set after a forget is contained in the preceding set. -/
def simultaneous {α : Type} {w h : ℕ} :
    Program w h → (Fin w → α) → (Fin h → α) → Finset α → Prop
  | .start _, live, _, s => ∀ x ∈ s, named live x
  | .fresh p, live, past, s => (∀ x ∈ s, named live x) ∨ simultaneous p (Fin.tail live) past s
  | .check p _, live, past, s => simultaneous p live past s
  | .forget i p, live, past, s => simultaneous p (place i (past 0) live) (Fin.tail past) s

private theorem live_card {α : Type} [DecidableEq α] {w : ℕ} {s : Finset α} {live : Fin w → α}
    (hs : ∀ x ∈ s, named live x) : s.card ≤ w := by
  have sub : s ⊆ Finset.univ.image live := by
    intro x hx
    obtain ⟨i, hi⟩ := hs x hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))

theorem simultaneous_card {α : Type} [DecidableEq α] {w h : ℕ} (p : Program w h)
    (live : Fin w → α) (past : Fin h → α) (s : Finset α) (hs : simultaneous p live past s) :
    s.card ≤ p.width := by
  induction p with
  | start => exact live_card hs
  | fresh p ih =>
    rcases hs with here | before
    · exact (live_card here).trans (le_max_left _ _)
    · exact (ih _ _ before).trans (le_max_right _ _)
  | check p c ih => exact ih _ _ hs
  | forget i p ih => exact ih _ _ hs

private def linked {α : Type} {w : ℕ} (live : Fin w → α) (f : CNF α) (x y : α) : Prop :=
  (named live x ∧ named live y) ∨ coOccurs f x y

private theorem tail_named {α : Type} {w : ℕ} {live : Fin (w + 1) → α} {x : α}
    (hne : live 0 ≠ x) (hx : named live x) : named (Fin.tail live) x :=
  (Fin.exists_fin_succ.mp hx).resolve_left hne

private theorem clique_bag {α : Type} [DecidableEq α] {w h : ℕ} (p : Program w h)
    (live : Fin w → α) (past : Fin h → α) (n : Naming live past) (s : Finset α)
    (edges : ∀ x ∈ s, ∀ y ∈ s, linked live (p.emit live past) x y) :
    simultaneous p live past s := by
  induction p with
  | start =>
    intro x hx
    rcases edges x hx x hx with ⟨hl, _⟩ | ⟨c, hc, _⟩
    · exact hl
    · simp [emit] at hc
  | fresh p ih =>
    by_cases newMem : live 0 ∈ s
    · left
      intro x hx
      rcases edges (live 0) newMem x hx with ⟨_, inLive⟩ | ⟨c, hc, hn, _⟩
      · exact inLive
      · rcases emitted_name p (Fin.tail live) past hc hn with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact (j.succ_ne_zero (n.live_inj hj)).elim
        · exact (n.disjoint 0 j hj.symm).elim
    · right
      apply ih _ _ n.drop
      intro x hx y hy
      rcases edges x hx y hy with ⟨lx, ly⟩ | before
      · exact Or.inl ⟨tail_named (fun he => newMem (he ▸ hx)) lx,
          tail_named (fun he => newMem (he ▸ hy)) ly⟩
      · exact Or.inr before
  | check p d ih =>
    apply ih _ _ n
    intro x hx y hy
    rcases edges x hx y hy with both | ⟨c, hc, hu, hv⟩
    · exact Or.inl both
    · rcases List.mem_cons.mp hc with rfl | before
      · exact Or.inl ⟨relabel_named d live hu, relabel_named d live hv⟩
      · exact Or.inr ⟨c, before, hu, hv⟩
  | forget i p ih =>
    apply ih _ _ (n.restore i)
    intro x hx y hy
    rcases edges x hx y hy with ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ | before
    · exact Or.inl ⟨⟨i.succAbove j, by simpa [place] using hj⟩,
        ⟨i.succAbove l, by simpa [place] using hl⟩⟩
    · exact Or.inr before

/-- Pairwise co-occurrence gives a single common live set in a closed schedule.
Including diagonal pairs ensures singleton cliques name a variable that actually occurs. -/
theorem cooccurring_share_bag {m : ℕ} (p : Program 0 m) (order : Fin m ≃ Fin m) (s : Finset (Fin m))
    (edges : ∀ x ∈ s, ∀ y ∈ s, coOccurs (p.emit Fin.elim0 order) x y) :
    simultaneous p Fin.elim0 order s := by
  apply clique_bag _ _ _ ⟨fun i => i.elim0, order.injective, fun i => i.elim0⟩
  exact fun x hx y hy => Or.inr (edges x hx y hy)

theorem width_le_variables {w h : ℕ} (p : Program w h) : p.width ≤ w + h := by
  induction p <;> simp_all [width] <;> omega

theorem dense_simultaneous {m : ℕ} (pin : Fin m) (p : Program 0 m) (order : Fin m ≃ Fin m)
    (matching : (p.emit Fin.elim0 order).Perm (Metropolis.formula pin)) :
    simultaneous p Fin.elim0 order Finset.univ := by
  apply cooccurring_share_bag
  intro u _ v _
  have hc : [(u, false), (v, true)] ∈ Metropolis.formula pin := by
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨(u, v), by simp, rfl⟩
  exact ⟨_, matching.mem_iff.mpr hc, ⟨false, by simp⟩, ⟨true, by simp⟩⟩

/-- Every ordering of the dense pinned 2-CNF needs all m variables simultaneously. -/
theorem dense_width_eq {m : ℕ} (pin : Fin m) (p : Program 0 m) (order : Fin m ≃ Fin m)
    (matching : (p.emit Fin.elim0 order).Perm (Metropolis.formula pin)) : p.width = m := by
  apply Nat.le_antisymm (by simpa using width_le_variables p)
  simpa using simultaneous_card p Fin.elim0 order Finset.univ (dense_simultaneous pin p order matching)

private theorem tabulate_leaves (w : ℕ) (row : Values w → Meter ℕ) :
    2 ^ w ≤ (Table.tabulate w row).work := by
  induction w with
  | zero => simp [Table.tabulate]
  | succ w ih =>
    have low := ih (fun x => row (Fin.cons false x))
    have high := ih (fun x => row (Fin.cons true x))
    simp only [Table.tabulate, pow_succ]
    omega

/-- Shared fresh branches can postpone allocation. A later forget materializes
at least one row per surviving assignment and pays for the drop in 2^w. -/
private theorem width_work_potential {w h : ℕ} (p : Program w h) :
    2 ^ p.width ≤ p.run.work + 2 ^ w := by
  induction p with
  | start w => simp [width]
  | @fresh w h p ih =>
    simp only [width, run]
    by_cases hmax : w + 1 ≤ p.width
    · rw [max_eq_right hmax]
      have hg : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [max_eq_left (by omega)]
      omega
  | check p c ih => simp only [width, run]; omega
  | @forget w h i p ih =>
    calc
      _ ≤ p.run.work + 2 ^ (w + 1) := ih
      _ = p.run.work + 2 ^ w + 2 ^ w := by rw [pow_succ]; omega
      _ ≤ _ := by
        simp only [run]
        apply Nat.add_le_add_right
        exact Nat.add_le_add_left (tabulate_leaves _ _) _

/-- The terminal sum pays even for branches shared by successive introductions. -/
theorem width_work_floor {w h : ℕ} (p : Program w h) : 2 ^ p.width ≤ p.count.work := by
  have ht : 2 ^ w ≤ p.run.value.total.work := by
    have eqn := Table.total_work p.run.value
    have hp : 0 < 2 ^ w := by positivity
    omega
  exact (width_work_potential p).trans (Nat.add_le_add_left ht _)

/-- The original dense 2-CNF incurs exponentially many charged operations
under every structurally matching schedule of this deterministic table counter. -/
theorem dense_work {m : ℕ} (pin : Fin m) (p : Program 0 m) (order : Fin m ≃ Fin m)
    (matching : (p.emit Fin.elim0 order).Perm (Metropolis.formula pin)) :
    2 ^ m ≤ p.count.work := by
  simpa [dense_width_eq pin p order matching] using width_work_floor p

private theorem Naming.moveHead {α : Type} {w h : ℕ} {live : Fin (w + 1) → α} {past : Fin h → α}
    (n : Naming live past) : Naming (Fin.tail live) (Fin.cons (live 0) past) where
  live_inj := n.drop.live_inj
  past_inj := by
    intro i j he
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (n.disjoint 0 j he).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (n.disjoint 0 i he.symm).elim
      | succ j => exact congrArg Fin.succ (n.past_inj he)
  disjoint := by
    intro i j
    cases j using Fin.cases with
    | zero => exact fun he => i.succ_ne_zero (n.live_inj he)
    | succ j => exact n.disjoint i.succ j

private theorem close_named {m w h : ℕ} (p : Program w h) (live : Fin w → Fin m)
    (past : Fin h → Fin m) (n : Naming live past) (covers : ∀ x, named live x ∨ named past x) :
    ∃ (q : Program 0 m) (order : Fin m ≃ Fin m),
      q.emit Fin.elim0 order = p.emit live past ∧ q.width = p.width := by
  induction w generalizing h with
  | zero =>
    have bij : Function.Bijective past := ⟨n.past_inj, fun x => (covers x).resolve_left (by
      rintro ⟨i, _⟩; exact i.elim0)⟩
    have counts : h = m := by simpa using Fintype.card_congr (Equiv.ofBijective past bij)
    subst m
    refine ⟨p, Equiv.ofBijective past bij, ?_, rfl⟩
    rw [show live = Fin.elim0 from Subsingleton.elim _ _]
    rfl
  | succ w ih =>
    have covered (x : Fin m) : named (Fin.tail live) x ∨ named (Fin.cons (live 0) past) x := by
      rcases covers x with ⟨i, hi⟩ | ⟨j, hj⟩
      · cases i using Fin.cases with
        | zero => exact Or.inr ⟨0, by simpa using hi⟩
        | succ j => exact Or.inl ⟨j, hi⟩
      · exact Or.inr ⟨j.succ, by simpa using hj⟩
    obtain ⟨q, order, joined, hwidth⟩ := ih (.forget 0 p) _ _ n.moveHead covered
    refine ⟨q, order, ?_, hwidth⟩
    simpa [emit, place, Fin.insertNth_zero'] using joined

/-- The closed-schedule conclusions apply nonvacuously to every finite CNF.
Start from the all-live executable counter and forget its remaining variables in order. -/
theorem closed_schedule_exists {m : ℕ} (f : CNF (Fin m)) :
    ∃ (p : Program 0 m) (order : Fin m ≃ Fin m), p.emit Fin.elim0 order = f ∧ p.width = m := by
  have hbase : (allLive f).width = m := by
    induction f with
    | nil => rfl
    | cons c f ih => exact ih
  obtain ⟨p, order, joined, hwidth⟩ := close_named (allLive f) id Fin.elim0
    ⟨Function.injective_id, fun i => i.elim0, fun _ j => j.elim0⟩ (fun x => Or.inl ⟨x, rfl⟩)
  exact ⟨p, order, joined.trans (allLive_emit f), hwidth.trans hbase⟩

end PhysicalPnp.Frontier.Clique
