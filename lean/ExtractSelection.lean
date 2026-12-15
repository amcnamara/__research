import ExtractLoopList

/-! Compiling left-to-right early return by bounded tests. All components
of the returned witness must come from the same first successful attempt. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


def sees {A : Type} (p : A → Prop) (o : Option A) := ∃ a, o = some a ∧ p a

theorem sees_none {A : Type} (o : Option A) : ¬ sees (fun _ => True) o ↔ o = none := by
  cases o <;> simp [sees]

theorem sees_test {A : Type} (p : A → Prop) (f : A → Bool) (y : A) :
    sees p (test f y) ↔ f y = true ∧ p y := by
  unfold test
  split <;> simp_all [sees]

theorem ordered_pick {A B : Type} {n : ℕ} (p : A → Prop) (f : B → Option A)
    (a : Fin n → B) :
    sees p (first f (List.ofFn a)) ↔
      ∃ i, sees p (f (a i)) ∧ ∀ j, j < i → ¬ sees (fun _ => True) (f (a j)) := by
  induction n with
  | zero => simp [sees,first]
  | succ n ih =>
    rw [List.ofFn_succ, first, Fin.exists_fin_succ]
    simp only [Fin.forall_fin_succ,Fin.not_lt_zero,Fin.succ_lt_succ_iff]
    have h (i : Fin n) : 0 < i.succ := Nat.succ_pos _
    simp only [h, sees_none]
    cases e : f (a 0) with
    | none =>
      simp only [false_implies,forall_const,true_implies,true_and]
      have H := ih (fun i => a i.succ)
      simp_rw [sees_none] at H
      simpa [sees] using H
    | some y => simp [sees]

theorem take_first {A B : X → Type} {m : X → ℕ}
    {p : ∀ x, A x → Prop} {f : ∀ x, B x → Option (A x)} {a : ∀ x, Fin (m x) → B x}
    (hm : Has r m)
    (hh : Knows (bind r m) fun u => sees (p u.1) (f u.1 (a u.1 u.2)))
    (before : Knows (bind (bind r m) (fun u => m u.1)) fun v =>
      sees (fun _ => True) (f v.1.1 (a v.1.1 v.2))) :
    Knows r (fun x => sees (p x) (first (f x) (List.ofFn (a x)))) := by
  simp_rw [ordered_pick]
  apply hm.ex
  apply hh.and
  apply hm.up.all
  exact (Idx.arg.lt Idx.arg.up).imp before.not

abbrev Response (C : Machine.Code) (e : ℕ) (b : Env) (K : ℕ)
    (i : Fin (reps e (count b.n K))) :=
  (solver C.reader b.matrix K e).once (((Layout.all e _).get b.stream 0) i)

variable {K : X → ℕ}

theorem yes_flag (C : Machine.Code) (e : ℕ) (hK : Has r K)
    {i : ∀ x, Fin (reps e (count (r x).n (K x)))} (hi : Idx r i) :
    Knows r fun x => sees (fun _ => True) (Response C e (r x) (K x) (i x)) := by
  have hn := (Has.size r).count hK
  have hm := (hn.samples e).entries hK
  unfold Response Search.once
  apply take_first (a := fun x => (menuCode (ell e (count (r x).n (K x))) (K x)).symm) hm
  · simp only [sees_test,and_true]
    exact trial_accept C e hK.up hi.up Idx.arg
  · simp only [sees_test,and_true]
    exact trial_accept C e hK.up.up hi.up.up Idx.arg

theorem yes_bit (C : Machine.Code) (e : ℕ) (hK : Has r K)
    {i : ∀ x, Fin (reps e (count (r x).n (K x)))} (hi : Idx r i)
    {s : ∀ x, Fin (r x).n} (hs : Idx r s) :
    Knows r fun x => sees (fun y => y (s x) = 1) (Response C e (r x) (K x) (i x)) := by
  have hn := (Has.size r).count hK
  have hm := (hn.samples e).entries hK
  unfold Response Search.once
  apply take_first (a := fun x => (menuCode (ell e (count (r x).n (K x))) (K x)).symm) hm
  · simp only [sees_test]
    exact (trial_accept C e hK.up hi.up Idx.arg).and
      ((trial_bit C e hK.up hi.up Idx.arg hs.up).eq (.const 1))
  · simp only [sees_test,and_true]
    exact trial_accept C e hK.up.up hi.up.up Idx.arg

#print axioms yes_bit

def computed (C : Machine.Code) (c e : ℕ) (b : Env) :=
  search C.reader c e b.matrix b.stream

theorem present (C : Machine.Code) (c e : ℕ) (r : X → Env) :
    Knows r fun x => sees (fun _ => True) (computed C c e (r x)) := by
  have hk := (Has.size r).limit c e
  have hn := ((Has.size r).count hk).reps e
  exact take_first (r := r)
    (p := fun _ _ => True) (B := fun x => Fin (reps e (count (r x).n (limit c e (r x).n))))
    (a := fun _ j => j) (f := fun x => Response C e (r x) (limit c e (r x).n)) hn
    (yes_flag C e hk.up Idx.arg) (yes_flag C e hk.up.up Idx.arg)

theorem output_bit (C : Machine.Code) (c e : ℕ)
    {s : ∀ x, Fin (r x).n} (hs : Idx r s) :
    Knows r fun x => sees (fun y => y (s x)=1) (computed C c e (r x)) := by
  have hk := (Has.size r).limit c e
  have hn := ((Has.size r).count hk).reps e
  exact take_first (r := r)
    (p := fun x y => y (s x)=1)
    (B := fun x => Fin (reps e (count (r x).n (limit c e (r x).n))))
    (a := fun _ j => j) (f := fun x => Response C e (r x) (limit c e (r x).n)) hn
    (yes_bit C e hk.up Idx.arg hs.up) (yes_flag C e hk.up.up Idx.arg)

#print axioms present
#print axioms output_bit

end Loop
end
end PublicExtraction
