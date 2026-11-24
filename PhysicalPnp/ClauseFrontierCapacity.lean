import PhysicalPnp.ClauseFrontierCubes

/-! A narrow CNF accepting no two strings at Hamming distance one misses
at least one of the 2^k choices at each successive block of k free sites.
The blocks can depend on every bit fixed so far. This bounds even frontiers
whose alternatives have been formed by exact disjunction. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat
open scoped BigOperators
variable {α : Type*} [DecidableEq α] [Fintype α]

def scope (c : CNF.Clause α) : Finset α := (c.map Prod.fst).toFinset

def pinnedHit (p : Finset α) (base : α → Bool) (c : CNF.Clause α) : Prop :=
  ∃ l ∈ c, l.1 ∉ p ∧ base l.1 = l.2

/-- A long original row is harmless if a pinned literal has already satisfied it. -/
def thinOn (F : CNF α) (p : Finset α) (base : α → Bool) (k : ℕ) : Prop :=
  ∀ c ∈ F, pinnedHit p base c ∨ (scope c ∩ p).card ≤ k

omit [Fintype α] in
theorem thinOn_mono (F : CNF α) (p q : Finset α) (base next : α → Bool) (k : ℕ)
    (old : thinOn F p base k) (sub : q ⊆ p) (agree : off p next base) :
    thinOn F q next k := by
  intro c mem
  rcases old c mem with ⟨l,hc,out,hit⟩ | small
  · exact Or.inl ⟨l,hc,fun h => out (sub h),(agree l.1 out).trans hit⟩
  · exact Or.inr ((Finset.card_le_card (show scope c ∩ q ⊆ scope c ∩ p from fun _ h =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,sub (Finset.mem_inter.mp h).2⟩)).trans small)

def isolated (F : CNF α) : Prop :=
  ∀ x i, F.eval x = true → F.eval (flip i x) = false

private theorem forbidden (F : CNF α) (p : Finset α) (base : α → Bool) (k : ℕ)
    (positive : 0 < k) (room : k ≤ p.card) (narrow : thinOn F p base k) (apart : isolated F) :
    ∃ (B : Finset α) (_ : B ⊆ p) (_ : B.card = k) (bad : B → Bool),
      ∀ x ∈ selected p base (CNF.eval · F), (fun j : B => x j) ≠ bad := by
  obtain ⟨i,ip⟩ := Finset.card_pos.mp (positive.trans_le room)
  have badBase : ∃ z, off p z base ∧ F.eval z = false := by
    cases h : F.eval base with
    | false => exact ⟨base,fun _ _ => rfl,h⟩
    | true => exact ⟨flip i base,flip_off _ _ _ _ ip (fun _ _ => rfl),apart base i h⟩
  obtain ⟨z,agree,miss⟩ := badBase
  obtain ⟨c,hc,no⟩ : ∃ c ∈ F, c.eval z = false := by simpa [CNF.eval,List.all_eq_false] using miss
  have noPinned : ¬pinnedHit p base c := by
    rintro ⟨l,lc,out,hit⟩
    have yes : c.eval z = true := List.any_eq_true.mpr ⟨l,lc,beq_iff_eq.mpr ((agree _ out).trans hit)⟩
    simp [no] at yes
  obtain ⟨B,span,Bp,sz⟩ := Finset.exists_subsuperset_card_eq (show scope c ∩ p ⊆ p from Finset.inter_subset_right)
    ((narrow c hc).resolve_left noPinned) room
  refine ⟨B,Bp,sz,fun j => z j,?_⟩
  intro x hx eq
  obtain ⟨outside,sat⟩ := (mem_selected ..).mp hx
  obtain ⟨l,lc,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp sat c hc)
  have same : x l.1 = z l.1 := by
    by_cases inside : l.1 ∈ p
    · have inScope : l.1 ∈ scope c := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,lc,rfl⟩)
      exact congrFun eq ⟨l.1,span (Finset.mem_inter.mpr ⟨inScope,inside⟩)⟩
    · exact (outside _ inside).trans (agree _ inside).symm
  have hit : c.eval z = true := List.any_eq_true.mpr ⟨l,lc,by simpa [←same] using yes⟩
  simp [no] at hit

theorem isolated_capacity (F : CNF α) (p : Finset α) (base : α → Bool) (k t : ℕ)
    (positive : 0 < k) (size : p.card = k*t) (narrow : thinOn F p base k) (apart : isolated F) :
    (selected p base (CNF.eval · F)).card ≤ (2^k-1)^t := by
  induction t generalizing p base with
  | zero =>
    exact (Finset.card_le_card (Finset.filter_subset ..)).trans
      (by simp [cube_card p base,size])
  | succ t ih =>
    have room : k ≤ p.card := by rw [size,Nat.mul_succ]; omega
    obtain ⟨B,Bp,sz,bad,forbid⟩ := forbidden F p base k positive room narrow apart
    let rest := p \ B
    let options := (Finset.univ : Finset (B → Bool)).erase bad
    let part (u : B → Bool) := selected rest (fill B base u) (CNF.eval · F)
    have restSize : rest.card = k*t := by
      simp only [rest,Finset.card_sdiff Bp,sz,size,Nat.mul_succ,Nat.add_sub_cancel]
    have good (u : B → Bool) : (part u).card ≤ (2^k-1)^t := by
      apply ih rest (fill B base u) restSize
      apply thinOn_mono _ p rest base _ k narrow Finset.sdiff_subset
      intro i out
      have outB : i ∉ B := fun h => out (Bp h)
      simp [fill,outB]
    have cover : selected p base (CNF.eval · F) ⊆ options.biUnion part := by
      intro x hx
      obtain ⟨outside,hit⟩ := (mem_selected ..).mp hx
      let u : B → Bool := fun j => x j
      have ok : u ∈ options := Finset.mem_erase.mpr ⟨forbid x hx,Finset.mem_univ _⟩
      refine Finset.mem_biUnion.mpr ⟨u,ok,(mem_selected ..).mpr ⟨?_,hit⟩⟩
      intro i no
      by_cases h : i ∈ B
      · simp [fill,h,u]
      · have out : i ∉ p := fun inside => no (Finset.mem_sdiff.mpr ⟨inside,h⟩)
        simpa [fill,h] using outside _ out
    calc
      _ ≤ (options.biUnion part).card := Finset.card_le_card cover
      _ ≤ ∑ u ∈ options, (part u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ options, (2^k-1)^t := Finset.sum_le_sum (fun u _ => good u)
      _ = _ := by
        simp [options,Finset.card_erase_of_mem,sz,pow_succ,mul_comm]

/-- Every member of an exact union computing a parity bit inherits isolation.
The number of alternatives must cover exactly half of the subcube. -/
theorem cover_capacity (fs : List (CNF α)) (p : Finset α) (base : α → Bool) (k t : ℕ)
    (positive : 0 < k) (blocks : 0 < t) (size : p.card = k*t)
    (narrow : ∀ F ∈ fs, thinOn F p base k) (test : (α → Bool) → Bool)
    (toggle : ∀ x i, test (flip i x) = !test x)
    (exactUnion : ∀ x, fs.any (CNF.eval x) = test x) :
    2^(k*t) ≤ 2 * fs.length * (2^k-1)^t := by
  have accepts (F : CNF α) (mem : F ∈ fs) (x : α → Bool) (yes : F.eval x = true) :
      test x = true := (exactUnion x) ▸ List.any_eq_true.mpr ⟨F,mem,yes⟩
  have cap (F : CNF α) (mem : F ∈ fs) : (selected p base (CNF.eval · F)).card ≤ (2^k-1)^t := by
    apply isolated_capacity _ _ _ _ _ positive size (narrow F mem)
    intro x i hit
    apply Bool.eq_false_iff.mpr
    intro next
    have yes := accepts _ mem x hit
    have no := accepts _ mem _ next
    simp [toggle,yes] at no
  have union : selected p base test ⊆ fs.toFinset.biUnion (fun F => selected p base (CNF.eval · F)) := by
    intro x hx
    obtain ⟨outside,hit⟩ := (mem_selected ..).mp hx
    obtain ⟨F,mem,ok⟩ := List.any_eq_true.mp ((exactUnion x).trans hit)
    exact Finset.mem_biUnion.mpr ⟨F,List.mem_toFinset.mpr mem,(mem_selected ..).mpr ⟨outside,ok⟩⟩
  obtain ⟨i,ip⟩ := Finset.card_pos.mp (size ▸ Nat.mul_pos positive blocks)
  have count : (selected p base test).card ≤ fs.length * (2^k-1)^t := calc
    _ ≤ _ := (Finset.card_le_card union).trans Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ fs.toFinset, (2^k-1)^t := Finset.sum_le_sum
      (fun F mem => cap _ (List.mem_toFinset.mp mem))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((2^k-1)^t) fs.toFinset_card_le
  rw [←size,←balanced p base test i ip (fun x => toggle x i),Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 count

end PhysicalPnp.ClauseFrontier
