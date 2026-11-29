import RobustGate

/-! Local damage certified on the 156 distinct quartets of the side-thirteen hub. -/
namespace RobustLift

theorem total_const (xs : List α) (k : Nat) : total (fun _ => k) xs = k*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,Nat.mul_add,Nat.add_comm]

theorem total_erase [DecidableEq α] (f : α → Nat) (xs : List α) (x : α) (hx : x ∈ xs) :
    total f xs = f x + total f (xs.erase x) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    by_cases eq : x=y
    · subst y; simp [total]
    · have mem := (List.mem_cons.mp hx).resolve_left eq
      rw [List.erase_cons_tail (by simpa using Ne.symm eq)]
      simp only [total]; rw [ih mem]; omega

private theorem keep_different [DecidableEq α] (xs : List α) (x y : α) (diff : y≠x) (hy : y ∈ xs) :
    y ∈ xs.erase x := by
  induction xs with
  | nil => cases hy
  | cons a xs ih =>
    by_cases hit : a=x
    · subst a; rw [List.erase_cons_head]
      exact (List.mem_cons.mp hy).resolve_left diff
    · rw [List.erase_cons_tail (by simpa using hit)]
      rcases List.mem_cons.mp hy with eq|hm
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (ih hm)

theorem subset_total [DecidableEq α] (f : α → Nat) (xs ys : List α) (unique : xs.Nodup)
    (included : ∀ x ∈ xs, x ∈ ys) : total f xs ≤ total f ys := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have le := ih (ys.erase x) rest (fun y hy => keep_different ys x y (fun e => fresh (by simpa [e] using hy))
      (included y (by simp [hy])))
    rw [total_erase f ys x (included x (by simp))]
    exact Nat.add_le_add_left le _

private def has (s : Triple Nat) (i : Nat) : Bool := s.1==i || s.2.1==i || s.2.2==i

private theorem group_consistent (w : Nat → Twin) (s : Triple Nat)
    (cheap : cost .clean (triple w s)<2) (i : Nat) (hi : has s i=true) :
    slope (w i)=slope (w s.1) := by
  have mix := (clean_cost (triple w s)).2
  have ab : slope (w s.1)=slope (w s.2.1) := by
    apply Decidable.byContradiction; intro h
    have := mix (Or.inl h); omega
  have bc : slope (w s.2.1)=slope (w s.2.2) := by
    apply Decidable.byContradiction; intro h
    have := mix (Or.inr h); omega
  simp only [has,Bool.or_eq_true,beq_iff_eq] at hi
  rcases hi with (h|h)|h <;> subst i
  · rfl
  · exact ab.symm
  · exact (ab.trans bc).symm

/-- The unique clean scope through two specified vertices on different shores and coordinates. -/
private def through (u v : Nat) : Triple Nat :=
  let x := u%13
  let y := v%13
  let a := if u/13=0 then x else if u/13=1 then (2*x+13-y)%13 else (2*y+13-x)%13
  let b := if u/13=0 then (if v/13=1 then y else (7*(x+y))%13) else if u/13=1 then x else y
  (a,13+b,26+(2*b+13-a)%13)

private abbrev Path := Nat × Triple Nat × Triple Nat

private def paths (p : Nat) : List Path :=
  let shore := if p/13=2 then 1 else 2
  (((List.range 13).filter (fun k => k != 0 && k != p%13)).take 11).map fun k =>
    let v := 13*shore+k
    (v,through 0 v,through p v)

private def pool (b : Path) := if b.2.1=b.2.2 then [b.2.1] else [b.2.1,b.2.2]

private theorem stroll (b : Path) : b.2.1 ∈ pool b ∧ b.2.2 ∈ pool b := by
  unfold pool; split <;> simp_all

private def realScope (s : Triple Nat) : Bool :=
  let a := s.1
  let b := s.2.1-13
  decide (a<13 ∧ b<13 ∧ a≠b ∧ s=(a,13+b,26+(2*b+13-a)%13))

private theorem scope_mem (s : Triple Nat) (h : realScope s=true) : s ∈ cleanScopes 13 := by
  obtain ⟨ha,hb,hab,form⟩ := of_decide_eq_true h
  apply List.mem_flatMap.mpr
  refine ⟨s.1,List.mem_range.mpr ha,List.mem_map.mpr ⟨s.2.1-13,?_,form.symm⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb,by simpa using hab⟩

private def pathOK (p : Nat) (b : Path) : Bool :=
  (has b.2.1 0 && has b.2.1 b.1) && (has b.2.2 p && has b.2.2 b.1)

private def certifies (p : Nat) : Bool :=
  let ps := paths p
  let es := ps.flatMap pool
  (ps.length == 11 && decide es.Nodup) && (ps.all (pathOK p) && es.all realScope)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem paths_checked : ∀ i : Fin 38, certifies (i.val+1)=true := by decide

private theorem path_charge (w : Nat → Twin) (p : Nat) (different : slope (w p)≠slope (w 0))
    (b : Path) (ok : pathOK p b=true) : 2 ≤ total (fun s => cost .clean (triple w s)) (pool b) := by
  let c := fun s => cost .clean (triple w s)
  obtain ⟨⟨al,av⟩,⟨br,bv⟩⟩ := (by simpa only [pathOK,Bool.and_eq_true] using ok :
    (has b.2.1 0=true ∧ has b.2.1 b.1=true) ∧ (has b.2.2 p=true ∧ has b.2.2 b.1=true))
  have ha := term_le _ c _ (stroll b).1
  have hb := term_le _ c _ (stroll b).2
  apply Decidable.byContradiction; intro small
  change ¬2 ≤ total c (pool b) at small
  have ca : c b.2.1 < 2 := by omega
  have cb : c b.2.2 < 2 := by omega
  exact different (((group_consistent w _ cb _ br).trans (group_consistent w _ cb _ bv).symm).trans
    ((group_consistent w _ ca _ av).trans (group_consistent w _ ca _ al).symm))

/-- Eleven edge-disjoint two-hop witnesses, hence at least 22 literal errors in a mixed hub. -/
theorem mixed_hub_charge (w : Nat → Twin) (p : Fin 39) (different : slope (w p.val)≠slope (w 0)) :
    22 ≤ cleanCharge 13 w := by
  have pn : p.val ≠ 0 := fun h => different (by rw [h])
  have bound := p.isLt
  have test := paths_checked ⟨p.val-1,by omega⟩
  have idx : p.val-1+1=p.val := by omega
  change certifies (p.val-1+1)=true at test
  rw [idx] at test
  let ps := paths p.val
  let es := ps.flatMap pool
  let c := fun s => cost .clean (triple w s)
  obtain ⟨⟨hn,hu⟩,⟨hp,hs⟩⟩ := (by
    simpa only [certifies,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using test :
    (ps.length=11 ∧ es.Nodup) ∧ (ps.all (pathOK p.val)=true ∧ es.all realScope=true))
  have pay := total_le ps (fun _ => 2) (fun b => total c (pool b)) (fun b hb =>
    path_charge w p.val different b (List.all_eq_true.mp hp b hb))
  rw [total_const,hn,←total_flatMap] at pay
  exact Nat.le_trans pay (subset_total c es (cleanScopes 13) hu (fun s hm =>
    scope_mem s (List.all_eq_true.mp hs s hm)))

set_option maxRecDepth 12000 in
theorem clean_hub_section : ∀ d : Bool, cleanCharge 13 (fun _ => pair false d)=0 := by decide

end RobustLift
