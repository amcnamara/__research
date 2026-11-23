import PhysicalPnp.PinRoundSearch

/-!
Partition a known nonempty pool into k+1 blocks, query the first k, and
continue inside one known-nonempty block. Repeating this mixed-radix search
attains the product bound for prescribed widths. The budget theorem also
covers readers with branch-dependent batch sizes and a worst-case total
budget enforced only on nonempty inputs.

Assadi, Chakrabarty and Khanna give the nonempty single-element recovery
problem, the partition construction (Lemma 4.1) and the OR-query per-round
lower bound (Appendix A, Theorem 11), https://arxiv.org/abs/2007.06098.
-/

namespace PhysicalPnp.PinRoundSearch

open PinBatchSearch (answers mem_answers pick)
variable {A : Type*} [DecidableEq A]

def Grid : List ℕ → Type
  | [] => Unit
  | k::ks => Fin (k+1) × Grid ks

def gridFintype : (ks : List ℕ) → Fintype (Grid ks)
  | [] => inferInstanceAs (Fintype Unit)
  | k::ks =>
    letI : Fintype (Grid ks) := gridFintype ks
    inferInstanceAs (Fintype (Fin (k+1) × Grid ks))

attribute [instance] gridFintype

def groups (k : ℕ) (ks : List ℕ) (code : Grid (k::ks) → A) (i : Fin k) :=
  Finset.univ.image (fun y : Grid ks => code (i.castSucc,y))

def partitionSearch : (ks : List ℕ) → (Grid ks → A) → Reader A ks.length
  | [], code => .done (code ())
  | k::ks, code => .ask (groups k ks code) (fun a =>
      partitionSearch ks (fun y => code (pick k a,y)))

private theorem pick_live (P : Fin (k+1) → Prop) (live : ∃ i, P i) (s : Finset (Fin k))
    (answers_live : ∀ i, i ∈ s ↔ P i.castSucc) : P (pick k s) := by
  unfold pick
  split
  · exact (answers_live _).mp (Finset.min'_mem _ _)
  · rename_i none
    obtain ⟨i,hi⟩ := live
    by_cases eq : i = Fin.last k
    · exact eq ▸ hi
    · obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last eq
      exact (none ⟨j,(answers_live j).mpr hi⟩).elim

theorem partition_correct (ks : List ℕ) :
    ∀ (code : Grid ks → A) (w : Finset A), (∃ x, code x ∈ w) →
      run (partitionSearch ks code) w ∈ w := by
  induction ks with
  | nil =>
    rintro code w ⟨x,hx⟩
    cases x
    exact hx
  | cons k ks ih =>
    rintro code w ⟨⟨i,x⟩,hx⟩
    let P (j : Fin (k+1)) := ∃ y : Grid ks, code (j,y) ∈ w
    have live (j : Fin k) : j ∈ answers (groups k ks code) w ↔ P j.castSucc := by
      rw [mem_answers]
      constructor
      · rintro ⟨a,ha⟩
        obtain ⟨ha,part⟩ := Finset.mem_inter.mp ha
        obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp part
        exact ⟨y,ha⟩
      · rintro ⟨y,hy⟩
        exact ⟨_,Finset.mem_inter.mpr ⟨hy,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩⟩
    exact ih _ w (pick_live P ⟨i,x,hx⟩ _ live)

theorem partition_widths (ks : List ℕ) (code : Grid ks → A) (w : Finset A) :
    widths (partitionSearch ks code) w = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [partitionSearch, widths, ih]

def rank : (ks : List ℕ) → Grid ks → Fin (capacity ks)
  | [], _ => ⟨0,by decide⟩
  | _::ks, (i,x) => finProdFinEquiv (i, rank ks x)

def unrank : (ks : List ℕ) → Fin (capacity ks) → Grid ks
  | [], _ => ()
  | _::ks, j => ((finProdFinEquiv.symm j).1, unrank ks (finProdFinEquiv.symm j).2)

theorem rank_unrank (ks : List ℕ) (j : Fin (capacity ks)) : rank ks (unrank ks j) = j := by
  induction ks with
  | nil => exact @Subsingleton.elim (Fin 1) inferInstance _ _
  | cons k ks ih =>
    change finProdFinEquiv ((finProdFinEquiv.symm j).1, rank ks (unrank ks (finProdFinEquiv.symm j).2)) = j
    rw [ih]
    exact finProdFinEquiv.apply_symm_apply _

/-- Unused cells of an oversized grid repeat label zero. -/
def label (n : ℕ) (ks : List ℕ) (x : Grid ks) : Fin (n+1) :=
  if h : (rank ks x).val < n+1 then ⟨_,h⟩ else 0

theorem label_onto (n : ℕ) (ks : List ℕ) (enough : n+1 ≤ capacity ks) :
    Function.Surjective (label n ks) := by
  intro a
  let j : Fin (capacity ks) := ⟨a.val,a.isLt.trans_le enough⟩
  exact ⟨unrank ks j,by simp [label,rank_unrank,j]⟩

theorem full_correct (ks : List ℕ) (n : ℕ) (enough : n+1 ≤ capacity ks)
    (w : Finset (Fin (n+1))) (nonempty : w.Nonempty) :
    run (partitionSearch ks (label n ks)) w ∈ w := by
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨x,hx⟩ := label_onto n ks enough a
  exact partition_correct ks _ w ⟨x,hx ▸ ha⟩

/-- Exact decision criterion for the optimal number of oracle experiments
when both the number of rounds and a total query budget are fixed. -/
theorem budget_iff (n rounds total : ℕ) :
    (∃ T : Reader (Fin (n+1)) rounds,
      (∀ w, w.Nonempty → run T w ∈ w) ∧
      (∀ w, w.Nonempty → (widths T w).sum ≤ total)) ↔
    ∃ ks : List ℕ, ks.length = rounds ∧ ks.sum ≤ total ∧ n+1 ≤ capacity ks := by
  constructor
  · rintro ⟨T,correct,budget⟩
    obtain ⟨w,_,hw,limit⟩ := product_lower T Finset.univ Finset.univ_nonempty (fun w _ => correct w)
    exact ⟨widths T w, widths_length T w, budget w hw, by simpa using limit⟩
  · rintro ⟨ks,rfl,budget,enough⟩
    exact ⟨partitionSearch ks (label n ks), full_correct ks n enough,
      fun w _ => by simpa only [partition_widths] using budget⟩

theorem uniform_capacity (k r : ℕ) : capacity (List.replicate r k) = (k+1)^r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, capacity, ih, pow_succ, Nat.mul_comm]

end PhysicalPnp.PinRoundSearch
