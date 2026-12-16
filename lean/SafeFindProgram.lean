import SafeFindStash

/-! A compiled unary operation may start above an arbitrary unused
suffix and arbitrary scratch contents. It leaves all three intact. -/
namespace SafeFind.Stacks
open Bound

def Works (c : Cmd) (x y : Bits) (n : ℕ) :=
  ∀ z l r, Runs c (x++z,l,r) (y++z,l,r) n

def Has {A B : Type} [Wire A] [Wire B] (f : A → B) : Prop :=
  ∃ c : Cmd, ∃ p : Bound, ∀ a, Works c (serialize a) (serialize (f a)) (p.eval (wt a))

variable {A B C : Type} [Wire A] [Wire B] [Wire C]
    {c d : Cmd} {x y w : Bits} {n m : ℕ} {f : A → B}

theorem Works.slow (h : Works c x y n) (b : n≤m) : Works c x y m :=
  fun _ _ _ => (h ..).slow b

theorem Works.seq (h : Works c x y n) (g : Works d y w m) :
    Works (.seq c d) x w (n+m+1) := fun z l r => (h z l r).thenDo (g z l r)

theorem Works.rest (h : Works c x y n) (w : Bits) :
    Works c (x++w) (y++w) n := by
  intro z l r
  rw [List.append_assoc,List.append_assoc]
  exact h _ _ _

theorem pop_size (i : Port) (x y : Memory) (b : Bool) (h : pop i x=some (b,y)) :
    y.1.length ≤ x.1.length := by
  cases i <;> simp only [pop,Option.map_eq_some_iff,Prod.mk.injEq] at h <;>
    obtain ⟨_,_,_,rfl⟩ := h <;> simp

theorem tick_size (s : State) : (tick s).2.1.length ≤ s.2.1.length+1 := by
  rcases s with ⟨_|⟨p,t⟩,m⟩
  · exact Nat.le_succ _
  cases p with
  | skip | seq => exact Nat.le_succ _
  | put i b => cases i <;> simp [tick,push]
  | read i _ _ | spin i _ =>
    rw [tick]
    cases h : pop i m with
    | none => exact Nat.le_succ _
    | some y =>
      obtain ⟨b,y⟩ := y
      cases b <;> exact (pop_size _ _ _ _ h).trans (Nat.le_succ _)

theorem run_size (s : State) (n : ℕ) : (run n s).2.1.length ≤ s.2.1.length+n := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    apply (ih _).trans
    have := tick_size s
    omega

theorem Works.size (h : Works c x y n) : y.length ≤ x.length+n := by
  have e := run_size ([c],x++[],[],[]) n
  rw [(h [] [] []).done] at e
  simpa using e

theorem Has.bounded (h : Has f) : ∃ p : Bound, ∀ x, wt (f x) ≤ p.eval (wt x) := by
  obtain ⟨c,q,h⟩ := h
  obtain ⟨p,w⟩ := lengthBound A
  exact ⟨p+q,fun a => (inputBound _).trans ((h a).size.trans
    (Nat.add_le_add_right (w a) _))⟩

namespace Has

theorem ext {g : A → B} (h : Has f) (e : ∀ a, f a=g a) : Has g := funext e ▸ h

theorem same : Has (fun a : A => a) := ⟨.skip,1,fun _ _ _ _ => idle _⟩

theorem seq {g : B → C} (p : Has f) (q : Has g) : Has (fun a => g (f a)) := by
  obtain ⟨r,w⟩ := p.bounded
  obtain ⟨x,u,h⟩ := p
  obtain ⟨y,t,k⟩ := q
  refine ⟨.seq x y,u + t.subst r + 1,fun a => ((h a).seq (k (f a))).slow ?_⟩
  rw [add_eval,add_eval,eval_subst]
  exact Nat.add_le_add_right (Nat.add_le_add_left (t.mono (w a)) _) _

def print : Bits → Cmd
  | [] => .skip
  | b::w => .seq (print w) (.put .data b)

theorem prints (w : Bits) : Works (print w) [] w (2*w.length+1) := by
  induction w with
  | nil => exact fun _ _ _ => idle _
  | cons b w ih =>
    intro z l r
    exact ((ih z l r).thenDo (record .data b _)).slow (by simp; omega)

theorem lit {b : B} : Has (fun _ : A => b) := by
  obtain ⟨c,p,h⟩ := discard A
  refine ⟨.seq c (print (serialize b)),p + fix (2*(serialize b).length+1) + 1,?_⟩
  intro a z l r
  exact (h a z l r).thenDo (prints _ z l r)

end Has
end SafeFind.Stacks
