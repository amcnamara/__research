import SafeFindEnumerate
import SafeFindTableCost

namespace SafeFind
open Bound

theorem space_down (n : ℕ) (t : Table) (k : ℕ) :
    wt (down n t k) ≤ wt t + 1 + k * (n*(n*5+1)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [down_succ,wt_cons,Nat.succ_mul]
    have z := Nat.sub_le n (k+1)
    have size := (wt_hide (n-(k+1)) ((down n t k).headD [])).trans
      (Nat.mul_le_mul z (Nat.add_le_add_right (Nat.mul_le_mul_right 5 z) 1))
    omega

theorem push_fit : Fits Prod.fst start push := by
  refine ⟨arg + 1 + arg*(arg*(arg * fix 5 + 1) + 1), ?_⟩
  rintro ⟨n,t⟩ i (hi : i ≤ n)
  let m := wt (n,t)
  have u : n ≤ m := Nat.le_add_right _ _
  have v : wt t ≤ m := Nat.le_add_left _ _
  exact (space_down n t i).trans
    (Nat.add_le_add (Nat.add_le_add_right v 1)
      (Nat.mul_le_mul (hi.trans u) (Nat.add_le_add_right (Nat.mul_le_mul u
        (Nat.add_le_add_right (Nat.mul_le_mul_right 5 u) 1)) 1)))

theorem stack_code : Prog (fun p : Projection => stack p.1 p.2) := by
  refine Prog.loop (n:=Prod.fst) (s:=start) (f:=push) ?_ ?_ ?_ push_fit
  · find_prog
  · unfold start
    find_prog
  · unfold push
    find_prog

theorem space_up (p : Extension) (k : ℕ) :
    wt (advance seed next p k) ≤ p.2.1 * (2*k+1) := by
  have length : (advance seed next p k).length ≤ p.2.1 := by
    cases k with
    | zero => simp [advance,seed]
    | succ k => simp [advance,next,grow]
  apply le_trans _ (Nat.mul_le_mul_right (2*k+1) length)
  apply wt_le_of_all
  intro a ha
  rw [wt_word]
  cases k with
  | zero =>
    have : a = [] := by simpa [advance,seed] using List.mem_of_mem_take ha
    simp [this]
  | succ k =>
    have h := (check_iff ..).mp (List.mem_filter.mp (List.mem_of_mem_take ha)).2
    rw [h.1]

theorem next_fit : Fits Prod.fst seed next := by
  refine ⟨arg * (fix 2 * arg + 1),?_⟩
  intro p k hk
  have u : p.2.1 ≤ wt p := by
    rcases p with ⟨n,c,d⟩
    simp [wt_pair]
    omega
  have v : p.1 ≤ wt p := Nat.le_add_right _ _
  exact (space_up p k).trans (Nat.mul_le_mul u
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hk.trans v)) 1))

theorem children.program {X : Type} [Wire X]
    {x1 : X → List Word}
    (hx1 : Prog x1) :
    Prog (fun a => children (x1 a)) := by
  refine Prog.seq (g:=fun p : List Word => children p) ?_ hx1
  unfold children
  find_prog

theorem possible.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Table} {x3 : X → List Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => possible (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Table × List Word => possible p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold possible
  find_prog

theorem grow.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Table} {x4 : X → List Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => grow (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Table × List Word => grow p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold grow
  find_prog

theorem up_code : Prog up := by
  refine Prog.loop (n:=Prod.fst) (s:=seed) (f:=next) ?_ ?_ ?_ next_fit
  · find_prog
  · unfold seed
    find_prog
  · unfold next
    find_prog

theorem enumeration_code : Prog (fun p : ℕ × ℕ × Table => enumerate p.1 p.2.1 p.2.2) := by
  refine Prog.seq (f:=fun p : ℕ × ℕ × Table => (p.1,p.2.1,stack p.1 p.2.2)) up_code ?_
  exact Prog.pair (Prog.left Prog.same)
    (Prog.pair (Prog.left (Prog.right Prog.same))
      (Prog.seq (f:=fun p : ℕ × ℕ × Table => (p.1,p.2.2)) stack_code
        (Prog.pair (Prog.left Prog.same) (Prog.right (Prog.right Prog.same)))))

theorem enumerate.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Table}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => enumerate (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Table => enumerate p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  exact enumeration_code

#print axioms enumeration_code

end SafeFind
