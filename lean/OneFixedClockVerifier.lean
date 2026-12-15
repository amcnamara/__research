import Std.Tactic

/-!
A length assignment can stay at one header forever. On the unbounded
branch preserve disagreement on that very header and make the envelope
of payload sizes eventually smaller than every positive power. On the
other branch locate an actual final agreement interval.

The bounded simulations and conversion of a stable interval into a
decider for the source problem are machine arguments outside this file.
-/
namespace HeaderDelay

abbrev Word := List Bool

structure Trial where
  uses : Nat → Word → Prop
  slice : Nat → Word → Bool
  decider : Nat → Word → Bool
  look : Nat → Nat → Nat → Bool
  reliable : ∀ i a n, look i a n = true →
    ∃ x, a ≤ x.length ∧ x.length ≤ n ∧ uses i x ∧ slice i x ≠ decider i x
  complete : ∀ i a x, a ≤ x.length → uses i x → slice i x ≠ decider i x →
    ∀ n, ∃ t, n ≤ t ∧ look i a t = true

namespace Trial
variable (T : Trial)

def atLength (T : Trial) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let t := T.atLength n
    if T.look t.1 t.2 n then (t.1+1,n+1) else t

def idx (n : Nat) := (T.atLength n).1

def accepts (x : Word) := T.slice (T.idx x.length) x

def Progress := ∀ i, ∃ n, i ≤ T.idx n

def Stopped := ∃ i a, (∀ n, a ≤ n → T.atLength n = (i,a)) ∧
  ∀ x, a ≤ x.length → T.uses i x → T.accepts x = T.decider i x

theorem invariant (n : Nat) :
    (T.atLength n).2 ≤ n ∧
    (∀ m, (T.atLength n).2 ≤ m → m ≤ n → T.idx m = T.idx n) ∧
    ∀ i, i < T.idx n → ∃ x, T.idx x.length = i ∧ T.uses i x ∧
      T.accepts x ≠ T.decider i x := by
  induction n with
  | zero =>
    simp only [idx,atLength,Nat.le_refl,true_and]
    exact ⟨fun m _ le => by rw [show m = 0 by omega,atLength],
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨start,stable,done⟩ := ih
    by_cases h : T.look (T.atLength n).1 (T.atLength n).2 n = true
    · have move : T.atLength (n+1) = (T.idx n+1,n+1) := by
        rw [atLength]; simp [h,idx]
      rw [move, show T.idx (n+1) = T.idx n+1 from congrArg Prod.fst move]
      refine ⟨Nat.le_refl _, fun m lo hi => ?_, fun i hi => ?_⟩
      · rw [Nat.le_antisymm hi lo]
        exact congrArg Prod.fst move
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with eq | lt
        · subst i
          obtain ⟨x,lo,hiX,ok,err⟩ := T.reliable _ _ _ h
          have eq := stable _ lo hiX
          exact ⟨x,eq,ok,by unfold accepts; rw [eq]; exact err⟩
        · exact done i lt
    · have wait : T.atLength (n+1) = T.atLength n := by
        rw [atLength]; simp [h]
      rw [wait, show T.idx (n+1) = T.idx n from congrArg Prod.fst wait]
      refine ⟨by omega,fun m lo hi => ?_,done⟩
      rcases Nat.eq_or_lt_of_le hi with eq | lt
      · rw [eq]
        exact congrArg Prod.fst wait
      · exact stable m lo (by omega)

theorem later (n m : Nat) (le : n ≤ m) :
    T.atLength m = T.atLength n ∨ T.idx n < T.idx m := by
  induction m with
  | zero => exact .inl (by rw [show n = 0 by omega])
  | succ m ih =>
    by_cases h : n ≤ m
    · obtain eq | lt := ih h
      · simp only [idx, atLength]
        rw [eq]
        split <;> simp
      · have : (T.atLength m).1 ≤ (T.atLength (m+1)).1 := by
          rw [atLength]
          split <;> simp
        exact .inr (Nat.lt_of_lt_of_le lt this)
    · exact .inl (by rw [show n = m+1 by omega])

theorem own_error (run : T.Progress) (i : Nat) :
    ∃ x, T.idx x.length = i ∧ T.uses i x ∧ T.accepts x ≠ T.decider i x := by
  obtain ⟨n,hi⟩ := run (i+1)
  exact (T.invariant n).2.2 _ hi

theorem progress_or_stopped : T.Progress ∨ T.Stopped := by
  by_cases stop : T.Stopped
  · exact .inr stop
  left
  intro i
  induction i with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,high⟩ := ih
    let a := (T.atLength n).2
    by_cases success : ∃ t, n ≤ t ∧ T.look (T.idx n) a t = true
    · obtain ⟨t,le,yes⟩ := success
      rcases T.later n t le with e | lt
      · refine ⟨t+1,?_⟩
        unfold idx
        rw [atLength,e]
        change i+1 ≤ (if T.look (T.idx n) a t then (T.idx n+1,t+1) else T.atLength n).1
        simp [yes,high]
      · exact ⟨t,by omega⟩
    exfalso
    apply stop
    have idle : ∀ m, a ≤ m → T.atLength m = (T.idx n,a) := by
      intro m hm
      by_cases le : m ≤ n
      · obtain eq | lt := T.later m n le
        · exact eq.symm
        · have := (T.invariant n).2.1 m hm le
          omega
      have : ∀ t, n ≤ t → T.atLength t = (T.idx n,a) := by
        intro t ht
        induction t with
        | zero => rw [show 0 = n by omega]; rfl
        | succ t ih =>
          by_cases st0 : t < n
          · rw [show t+1 = n by omega]; rfl
          have st : n ≤ t := by omega
          rw [atLength,ih st]
          have no : T.look (T.idx n) a t ≠ true := fun e => success ⟨t,st,e⟩
          simp [no]
      exact this m (by omega)
    refine ⟨T.idx n,a,idle,?_⟩
    intro x hx valid
    unfold accepts idx
    rw [idle _ hx]
    by_cases same : T.slice (T.idx n) x = T.decider (T.idx n) x
    · exact same
    exact (success (T.complete _ _ x hx valid same n)).elim

/-- The root width uses the index actually assigned at the input length. -/
def Width (m : Nat → Nat) (d : Nat) : Prop :=
  ∀ n, (m n)^(T.idx n + d + 2) ≤ n ∧ n < (m n+1)^(T.idx n+d+2)

def LowEnvelope (m : Nat → Nat) : Prop :=
  ∀ q : Nat, ∃ a, ∀ n, a ≤ n → ∀ j, j ≤ n → (m j)^q ≤ n

theorem envelope {m : Nat → Nat} {d : Nat} (h : T.Width m d) :
    T.Progress ↔ LowEnvelope m := by
  constructor
  · intro run q
    obtain ⟨a,ha⟩ := run q
    refine ⟨a^q,?_⟩
    intro n hn j hj
    have bound := (h j).1
    by_cases zero : m j = 0
    · exact Nat.le_trans (Nat.pow_le_pow_left (show m j ≤ a by omega) q) hn
    have pos : 0 < m j := by omega
    by_cases small : j ≤ a
    · have small' : m j ≤ a := by
        have le := Nat.pow_le_pow_right pos (show 1 ≤ T.idx j + d + 2 by omega)
        rw [Nat.pow_one] at le
        omega
      exact Nat.le_trans (Nat.pow_le_pow_left small' q) hn
    have up : T.idx a ≤ T.idx j := by
      obtain e | lt := T.later a j (by omega)
      · exact Nat.le_of_eq (congrArg Prod.fst e.symm)
      · omega
    exact Nat.le_trans (Nat.pow_le_pow_right pos (by omega : q ≤ T.idx j + d + 2)) (Nat.le_trans bound hj)
  · intro low
    obtain run | stop := T.progress_or_stopped
    · exact run
    obtain ⟨i,a,stable,_⟩ := stop
    let e := i+d+2
    obtain ⟨b,hb⟩ := low (e+1)
    let x := a+b+2
    have big : x ≤ x^e := by
      have h1 := Nat.pow_le_pow_right (show 0 < x by unfold x; omega)
        (show 1 ≤ e by unfold e; omega)
      simpa using h1
    have lo : a ≤ x^e := by unfold x at *; omega
    have lo' : b ≤ x^e := by unfold x at *; omega
    have lt := (h (x^e)).2
    have hi : T.idx (x^e) = i := congrArg Prod.fst (stable (x^e) lo)
    rw [hi] at lt
    have root : x ≤ m (x^e) := by
      by_cases yes : x ≤ m (x^e)
      · exact yes
      have le := Nat.pow_le_pow_left (show m (x^e)+1 ≤ x by omega) e
      exact (Nat.not_le_of_lt lt le).elim
    have jump : x^e < x^(e+1) :=
      (Nat.pow_lt_pow_iff_right (by unfold x; omega)).mpr (Nat.lt_succ_self e)
    exact (Nat.not_le_of_lt jump (Nat.le_trans (Nat.pow_le_pow_left root (e+1))
      (hb (x^e) lo' _ (Nat.le_refl _)))).elim

end Trial
end HeaderDelay

#print axioms HeaderDelay.Trial.own_error
#print axioms HeaderDelay.Trial.progress_or_stopped
#print axioms HeaderDelay.Trial.envelope
