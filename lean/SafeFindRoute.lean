import SafeFindProgram

namespace SafeFind.Stacks.Has
open Bound
variable {A B C : Type} [Wire A] [Wire B] [Wire C]
    {f : A → B} {g : A → C}

theorem left : Has (Prod.fst : A × B → A) := by
  obtain ⟨a,t,h⟩ := stash_left A
  obtain ⟨b,u,g⟩ := discard B
  obtain ⟨p,m⟩ := lengthBound A
  refine ⟨.seq (.seq a b) (unpack .left), t+u+3*p+3,?_⟩
  rintro ⟨x,y⟩ z l r
  rw [put_pair,List.append_assoc]
  apply (((h x _ _ _).thenDo (g y _ _ _)).thenDo (unleft _ _ _ _)).slow
  change _ ≤ t.eval (wt x+wt y) + u.eval (wt x+wt y) + 3*p.eval (wt x+wt y) + 3
  have := t.mono (Nat.le_add_right (wt x) (wt y))
  have := u.mono (Nat.le_add_left (wt y) (wt x))
  have := (m x).trans (p.mono (Nat.le_add_right (wt x) (wt y)))
  omega

theorem right : Has (Prod.snd : A × B → B) := by
  obtain ⟨c,p,h⟩ := discard A
  refine ⟨c,p,?_⟩
  rintro ⟨x,y⟩ z l r
  rw [put_pair,List.append_assoc]
  exact (h x _ _ _).slow (p.mono (Nat.le_add_right _ _))

theorem first (s : Has f) : Has (fun p : A × C => (f p.1,p.2)) := by
  obtain ⟨c,p,h⟩ := s
  refine ⟨c,p,?_⟩
  rintro ⟨x,y⟩
  exact ((h x).rest _).slow (p.mono (Nat.le_add_right _ _))

theorem second (s : Has f) : Has (fun p : C × A => (p.1,f p.2)) := by
  obtain ⟨a,t,h⟩ := stash_left C
  obtain ⟨b,u,g⟩ := s
  obtain ⟨p,m⟩ := lengthBound C
  refine ⟨.seq (.seq a b) (unpack .left),t+u+3*p+3,?_⟩
  rintro ⟨x,y⟩ z l r
  rw [put_pair,put_pair,List.append_assoc,List.append_assoc]
  apply (((h x _ _ _).thenDo (g y _ _ _)).thenDo (unleft _ _ _ _)).slow
  change _ ≤ t.eval (wt x+wt y) + u.eval (wt x+wt y) + 3*p.eval (wt x+wt y) + 3
  have := t.mono (Nat.le_add_right (wt x) (wt y))
  have := u.mono (Nat.le_add_left (wt y) (wt x))
  have := (m x).trans (p.mono (Nat.le_add_right (wt x) (wt y)))
  omega

theorem copy : Has (fun x : A => (x,x)) := by
  obtain ⟨a,t,h⟩ := stash_both A
  obtain ⟨p,m⟩ := lengthBound A
  refine ⟨.seq (.seq a (unpack .left)) (unpack .right),t+6*p+4,?_⟩
  intro x z l r
  rw [put_pair,List.append_assoc]
  apply (((h x _ _ _).thenDo (unleft _ _ _ _)).thenDo (unright _ _ _ _)).slow
  change _ ≤ t.eval (wt x) + 6*p.eval (wt x) + 4
  have := m x
  omega

theorem pair (s : Has f) (t : Has g) : Has (fun x => (f x,g x)) :=
  (copy.seq s.first).seq t.second

theorem test {e : A → Bool} {g : A → B} (h : Has e) (s : Has f) (t : Has g) :
    Has (fun a => if e a then f a else g a) := by
  have route : Has (fun x : Bool × A => if x.1 then f x.2 else g x.2) := by
    obtain ⟨p,r,a⟩ := s
    obtain ⟨q,u,b⟩ := t
    refine ⟨.read .data p q,r+u+1,?_⟩
    rintro ⟨c,x⟩ z l w
    have j := r.mono (Nat.le_add_left (wt x) 1)
    have k := u.mono (Nat.le_add_left (wt x) 1)
    rw [wt_pair,wt_flag,add_eval,add_eval,one_eval]
    cases c
    · exact (zero .data p (b x z l w)).slow (by omega)
    · exact (one .data q (a x z l w)).slow (by omega)
  exact (h.pair same).seq route

#print axioms pair
#print axioms test
end SafeFind.Stacks.Has
