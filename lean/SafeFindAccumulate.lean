import SafeFindRepeat

/-! A stream carries no decoding table. Each loop pops one list
marker, then combines the next value with an accumulator on the
first backup. Temporary use of both backups respects their tails. -/
namespace SafeFind.Stacks
open Bound
variable {A B C : Type} [Wire A] [Wire B] [Wire C]

def Step (b : Cmd) (f : B × C → C) (u : Bound) :=
  ∀ x y m, wt x ≤ m → wt y ≤ m → wt (f (x,y)) ≤ m →
    ∀ z l r, Runs b (serialize x++z,saved (serialize y) l,r)
      (z,saved (serialize (f (x,y))) l,r) (u.eval m)

theorem fold_body {f : B × C → C} (h : Has f) : ∃ b u, Step b f u := by
  obtain ⟨c,t,h⟩ := h
  obtain ⟨d,p,g⟩ := stash_right B
  obtain ⟨e,q,j⟩ := stash_left C
  obtain ⟨v,g1⟩ := lengthBound B
  obtain ⟨w,g2⟩ := lengthBound C
  refine ⟨.seq (.seq (.seq (.seq d (unpack .left)) (unpack .right)) c) e,
    p+q+3*v+3*w+t.subst (arg+arg)+6,?_⟩
  intro x y m hx hy hxy z l r
  have t1 := g x z (saved (serialize y) l) r
  have t2 := t1.thenDo (unleft _ _ _ _)
  have t3 := t2.thenDo (unright _ _ _ _)
  have t4 := h (x,y) z l r
  rw [put_pair,List.append_assoc,wt_pair] at t4
  apply ((t3.thenDo t4).thenDo (j _ _ _ _)).slow
  have ha := (g1 x).trans (v.mono hx)
  have hb := (g2 y).trans (w.mono hy)
  have hc := p.mono hx
  have hd := q.mono hxy
  have he := t.mono (Nat.add_le_add hx hy)
  simp only [add_eval,mul_eval,eval_subst,arg_eval]
  change _ ≤ p.eval m+q.eval m+3*v.eval m+3*w.eval m+t.eval (m+m)+6
  omega

def reduce (f : B × C → C) (y : C) (l : List B) :=
  l.foldl (fun y x => f (x,y)) y

theorem step_many {b : Cmd} {f : B × C → C} {u : Bound} {m : ℕ}
    (h : Step b f u) (s : C) (v : List B) (size : wt v ≤ m)
    (cap : ∀ i, wt (reduce f s (v.take i)) ≤ m) (z l r : Bits) :
    Runs (.spin .data b) (serialize v++z,saved (serialize s) l,r)
      (z,saved (serialize (reduce f s v)) l,r) (v.length*(u.eval m+1)+1) := by
  induction v generalizing s with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact stop .data _ (z,saved (serialize s) l,r)
  | cons x v ih =>
    rw [wt_cons] at size
    have first := h x s m (by omega) (cap 0) (cap 1) (serialize v++z) l r
    have last := ih (f (x,s)) (by omega) (fun i => cap (i+1))
    rw [put_cons,List.cons_append,List.append_assoc]
    exact (more first last).slow (by rw [List.length_cons,Nat.succ_mul]; omega)

namespace Has

theorem fold {v : A → List B} {s : A → C} {f : B × C → C}
    (xs : Has v) (start : Has s) (step : Has f)
    (cap : ∃ p : Bound, ∀ a j, wt (reduce f (s a) ((v a).take j)) ≤ p.eval (wt a)) :
    Has (fun a => reduce f (s a) (v a)) := by
  obtain ⟨p,hp⟩ := cap
  obtain ⟨d,q,init⟩ := start.pair xs
  obtain ⟨b,t,h⟩ := fold_body step
  obtain ⟨e,w,save⟩ := stash_left C
  obtain ⟨u,len⟩ := lengthBound C
  obtain ⟨r,hv⟩ := xs.bounded
  refine ⟨.seq (.seq (.seq d e) (.spin .data b)) (unpack .left),
    q+w.subst p+r*(t.subst (r+p)+1)+3*u.subst p+5,?_⟩
  intro a z l y
  have head := init a z l y
  rw [put_pair,List.append_assoc] at head
  have v1 := hv a
  have rate : (v a).length ≤ r.eval (wt a) := (length_le_wt _).trans v1
  have v2 : wt (s a) ≤ p.eval (wt a) := hp a 0
  have v3 : wt (reduce f (s a) (v a)) ≤ p.eval (wt a) := by
    simpa only [List.take_length] using hp a (v a).length
  have t1 := head.thenDo (save _ _ _ _)
  have t2 := t1.thenDo (step_many (m:=(r+p).eval (wt a)) h _ _
    (v1.trans (Nat.le_add_right _ _)) (fun i => (hp a i).trans (Nat.le_add_left _ _)) z l y)
  apply (t2.thenDo (unleft _ _ _ _)).slow
  have upper := Nat.mul_le_mul_right (t.eval (r.eval (wt a)+p.eval (wt a))+1) rate
  have wo := w.mono v2
  have co := (len _).trans (u.mono v3)
  simp only [add_eval,mul_eval,eval_subst]
  change _ ≤ q.eval (wt a) + w.eval (p.eval (wt a)) +
    r.eval (wt a)*(t.eval (r.eval (wt a)+p.eval (wt a))+1)+3*u.eval (p.eval (wt a))+5
  omega

#print axioms fold
end Has
end SafeFind.Stacks
