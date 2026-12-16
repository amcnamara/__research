import SafeFindPlan

namespace SafeFind

open Bound

variable {A B : Type} [Wire A] [Wire B]

def writing (x : Bound) := (x+1)*(x+1)

theorem writing_eval (x : Bound) (n : ℕ) :
    (writing x).eval n = fillPrice (x.eval n) := rfl

omit [Wire A] in
theorem sum_cost (l : List A) (t : A → ℕ) (r : ℕ) (h : ∀ a ∈ l, t a ≤ r) :
    (l.map t).sum ≤ l.length * r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (t a)]
    exact Nat.add_le_add (ih h.2) h.1

theorem Plan.polynomial {f : A → B} {t : A → ℕ} (cert : Plan f t) :
    ∃ b : Bound, ∀ a, t a + wt (f a) ≤ b.eval (wt a) := by
  induction cert with
  | base c =>
    exact ⟨writing (writing arg)+writing arg,
      fun a => Nat.add_le_add_left (c.output a) _⟩
  | lit b => exact ⟨fix (wt b+1+wt b), fun _ => le_rfl⟩
  | @seq _ _ _ _ _ _ f g t u _ _ P Q =>
    obtain ⟨p,hp⟩ := P
    obtain ⟨q,hq⟩ := Q
    refine ⟨p + q.subst p + 1, ?_⟩
    intro a
    simp only [add_eval,eval_subst,one_eval]
    have := hp a
    have := (hq (f a)).trans (q.mono (show wt (f a) ≤ p.eval (wt a) from
      (Nat.le_add_left _ _).trans (hp a)))
    omega
  | pair _ _ P Q =>
    obtain ⟨p,hp⟩ := P
    obtain ⟨q,hq⟩ := Q
    refine ⟨p+q+1, ?_⟩
    intro a
    simp only [wt_pair,add_eval,one_eval]
    have := hp a
    have := hq a
    omega
  | test _ _ _ P Q R =>
    obtain ⟨p,hp⟩ := P
    obtain ⟨q,hq⟩ := Q
    obtain ⟨r,hr⟩ := R
    refine ⟨p+q+r+1, ?_⟩
    intro a
    simp only [add_eval,one_eval]
    have := hp a
    have := hq a
    have := hr a
    split <;> omega
  | @batch A B C _ _ _ f t _ P =>
    obtain ⟨p,hp⟩ := P
    refine ⟨writing (writing arg) + arg*p + arg*(p+1), ?_⟩
    rintro ⟨a,l⟩
    let m := wt a + wt l
    have sm : ∀ x ∈ l, t (a,x) + wt (f (a,x)) ≤ p.eval m := by
      intro x hx
      have h := wt_le_of_mem hx
      exact (hp (a,x)).trans (p.mono (Nat.add_le_add_left ((Nat.le_succ (wt x)).trans h) (wt a)))
    have len : l.length ≤ m := (length_le_wt l).trans (Nat.le_add_left _ _)
    have work := sum_cost l (fun x => t (a,x)) (p.eval m) (by
      intro x hx
      exact (Nat.le_add_right _ _).trans (sm x hx))
    have bits := wt_map_le l (fun x => f (a,x)) (p.eval m) (by
      intro x hx
      exact (Nat.le_add_left _ _).trans (sm x hx))
    exact Nat.add_le_add
      (Nat.add_le_add_left (work.trans (Nat.mul_le_mul_right _ len)) _)
      (bits.trans (Nat.mul_le_mul_right _ len))
  | @loop A B _ _ n s f r t u _ _ _ fit P Q R =>
    obtain ⟨p,hp⟩ := P
    obtain ⟨q,hq⟩ := Q
    obtain ⟨b,hb⟩ := fit
    obtain ⟨k,hk⟩ := R
    refine ⟨p + q + p*(k.subst (arg+(p+b))) + 1 + b, ?_⟩
    intro a
    have budget : r a + n a ≤ p.eval (wt a) := hp a
    have stepbound : rounds n s f u a ≤
        p.eval (wt a)*k.eval (wt a + (p.eval (wt a) + b.eval (wt a))) := by
      unfold rounds
      apply le_trans _ (Nat.mul_le_mul_right _
        (show (List.range (n a)).length ≤ p.eval (wt a) by rw [List.length_range]; omega))
      apply sum_cost
      intro i hi
      have I := List.mem_range.mp hi
      refine (Nat.le_add_right _ _).trans ((hk _).trans (k.mono ?_))
      simp only [wt_pair,wt_num]
      have := hb a i I.le
      omega
    simp only [add_eval,mul_eval,eval_subst,arg_eval,one_eval]
    have := hq a
    have := hb a (n a) le_rfl
    omega

theorem Prog.size {f : A → B} (h : Prog f) : Limited (fun a => wt (f a)) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨c,hc⟩ := p.polynomial
  exact ⟨c,fun a => (Nat.le_add_left _ _).trans (hc a)⟩

#print axioms Plan.polynomial

end SafeFind
