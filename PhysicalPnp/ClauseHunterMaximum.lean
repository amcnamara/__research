import PhysicalPnp.ClauseHunterTree

/-! At each weight threshold, the low edges selected by Prim exhibit distinct
classes separated by cuts containing no high edge. Any competing rooted
forest can use at most one fewer high edge than vertices in each such class.
Summing the threshold comparisons proves maximum total weight. -/
namespace PhysicalPnp.ClauseHunter

variable [DecidableEq V]

private def sites (seen todo : List V) := (seen++todo).toFinset

private theorem advance {todo seen : List V} {a : V} (ha : a∈todo) :
    (a::seen++todo.erase a).Perm (seen++todo) :=
  List.perm_middle.symm.trans ((List.perm_cons_erase ha).symm.append_left seen)

private theorem phase_count {w : V→V→ℕ} (sym : ∀x y,w x y=w y x) (k : ℕ)
    {seen todo edges} (run : PrimRun w seen todo edges) (root : seen≠[]) (nd : (seen++todo).Nodup) :
    ∃ c : V→ℕ, (∀x∈seen,c x=0) ∧
      (∀x∈sites seen todo,∀y∈sites seen todo,k<w x y → c x=c y) ∧
      1+edges.countP (fun e=>decide (w e.1 e.2≤k)) ≤ ((sites seen todo).image c).card := by
  induction run with
  | done seen =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ root
    refine ⟨fun _=>0,by simp,by simp,Finset.card_pos.mpr ⟨0,?_⟩⟩
    exact Finset.mem_image.mpr ⟨x,by simp [sites,hx],rfl⟩
  | @step seen todo a p es ha hp best next ih =>
    have perm := advance (seen:=seen) ha
    have same : sites (a::seen) (todo.erase a) = sites seen todo := by ext; exact List.mem_toFinset.trans (perm.mem_iff.trans List.mem_toFinset.symm)
    obtain ⟨c,zero,connected,count⟩ := ih (by simp) (perm.nodup_iff.mpr nd)
    rw [same] at connected count
    have zero_seen (v) (hv : v∈seen) : c v=0 := zero v (List.mem_cons_of_mem _ hv)
    by_cases low : w a p ≤ k
    · let U := sites seen todo
      let d := fun v => if v∈seen then 0 else c v+1
      have fresh : a∉seen := fun had => (List.disjoint_left.mp (List.nodup_append.mp nd).2.2) had ha
      have cross (v) (hv : v∈U) (absent : v∉seen) (u) (hu : u∈seen) : w v u≤k := by
        have t : v∈todo := by simpa [U,sites,absent] using hv
        exact (best v t u hu).trans low
      have sub : insert 0 ((U.image c).image Nat.succ) ⊆ U.image d := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|more
        · exact Finset.mem_image.mpr ⟨p,by simp [U,sites,hp],by simp [d,hp]⟩
        · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp more
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
          by_cases earlier : x∈seen
          · exact Finset.mem_image.mpr ⟨a,by simp [U,sites,ha],by simp [d,fresh,zero a List.mem_cons_self,zero_seen x earlier]⟩
          · exact Finset.mem_image.mpr ⟨x,hx,by simp [d,earlier]⟩
      have sizes := Finset.card_le_card sub
      rw [Finset.card_insert_of_not_mem (by simp),Finset.card_image_of_injective _ Nat.succ_injective] at sizes
      refine ⟨d,fun x hx=>by simp [d,hx],?_,?_⟩
      · intro x hx y hy high
        by_cases xs : x∈seen <;> by_cases ys : y∈seen
        · simp [d,xs,ys]
        · exact False.elim ((Nat.not_lt_of_ge (cross y hy ys x xs)) ((sym x y) ▸ high))
        · exact False.elim ((Nat.not_lt_of_ge (cross x hx xs y ys)) high)
        · simp [d,xs,ys,connected x hx y hy high]
      · simp only [List.countP_cons,low,decide_true,if_true]
        change _ ≤ (U.image d).card
        change _ ≤ (U.image c).card at count
        omega
    · refine ⟨c,zero_seen,connected,?_⟩
      simpa only [List.countP_cons,low,decide_false,Bool.false_eq_true,if_false,Nat.add_zero] using count

/-- Weight at a root is zero. Forests may have any number of roots. -/
def weight (w : V→V→ℕ) (l : Link V) := l.2.elim 0 (w l.1)

private theorem forest_high (w : V→V→ℕ) (k : ℕ) (c : V→ℕ) (ls : List (Link V)) (legal : Legal ls)
    (same : ∀x∈ls.map Prod.fst, ∀y∈ls.map Prod.fst, k<w x y → c x=c y) :
    ls.countP (fun e=>decide (k < weight w e)) +
      ((ls.map Prod.fst).toFinset.image c).card ≤ ls.length := by
  induction ls with
  | nil => simp
  | cons e ls ih =>
    obtain ⟨a,p⟩ := e
    have tail := ih legal.2 (fun x hx y hy=>same x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    let classes := (ls.map Prod.fst).toFinset.image c
    have size : (insert (c a) classes).card ≤ classes.card+1 := Finset.card_insert_le _ _
    have change_set : (((a,p)::ls).map Prod.fst).toFinset.image c = insert (c a) classes := by simp [classes]
    rw [change_set,List.countP_cons,List.length_cons]
    change _ + classes.card ≤ _ at tail
    by_cases high : k<weight w (a,p)
    · cases p with
      | none => simp [weight] at high
      | some p =>
        have present := legal.1 p rfl
        have eq := same a List.mem_cons_self p (List.mem_cons_of_mem _ present) high
        have mem : c a ∈ classes := Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr present,eq.symm⟩
        rw [Finset.insert_eq_of_mem mem]
        simp only [high,decide_true,if_true]
        omega
    · simp only [high,decide_false,Bool.false_eq_true,if_false,Nat.add_zero]
      omega

omit [DecidableEq V] in
private theorem attach_high (w : V→V→ℕ) (k : ℕ) (ls : List (Link V)) (es : List (Edge V)) :
    (attach ls es).countP (fun e=>decide (k<weight w e)) =
      ls.countP (fun e=>decide (k<weight w e)) + es.countP (fun e=>decide (k<w e.1 e.2)) := by
  induction es generalizing ls with
  | nil => simp [attach]
  | cons e es ih =>
    change (attach ((e.1,some e.2)::ls) es).countP _ = _
    rw [ih]
    simp only [List.countP_cons,weight,Option.elim_some]
    omega

private theorem grow_size {w : V→V→ℕ} {seen todo es} (run : PrimRun w seen todo es) :
    es.length=todo.length := by
  induction run with
  | done => rfl
  | step outside _ _ _ ih =>
    rw [List.length_erase_of_mem outside] at ih
    have := List.length_pos_of_mem outside
    simp only [List.length_cons]; omega

omit [DecidableEq V] in
private theorem split_high (w : V→V→ℕ) (k : ℕ) (es : List (Edge V)) :
    es.countP (fun e=>decide (k<w e.1 e.2)) + es.countP (fun e=>decide (w e.1 e.2≤k))=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : w e.1 e.2≤k
    · simp only [List.countP_cons,h,not_lt_of_ge h,decide_true,decide_false,Bool.false_eq_true,
        if_false,if_true,List.length_cons]; omega
    · have h' := Nat.lt_of_not_ge h
      simp only [List.countP_cons,h,h',decide_true,decide_false,Bool.false_eq_true,
        if_false,if_true,List.length_cons]; omega

/-- Against every rooted forest on the same distinct vertices, Prim selects
at least as many edges above each public threshold. -/
theorem threshold_maximum (w : V→V→ℕ) (sym : ∀x y,w x y=w y x) (vs : List V) (nd : vs.Nodup)
    (ls : List (Link V)) (legal : Legal ls) (order : (ls.map Prod.fst).Perm vs) (k : ℕ) :
    ls.countP (fun e=>decide (k<weight w e)) ≤ (tree w vs).countP (fun e=>decide (k<weight w e)) := by
  cases vs with
  | nil =>
    have empty : ls=[] := List.length_eq_zero_iff.mp (by simpa using order.length_eq)
    simp [empty,tree]
  | cons r rs =>
    let es := grow w rs.length [r] rs
    have run : PrimRun w [r] rs es := grow_run w rs.length [r] rs (by simp) le_rfl
    obtain ⟨c,_,same,classes⟩ := phase_count sym k run (by simp) nd
    have setEq : (ls.map Prod.fst).toFinset = sites [r] rs := by
      ext x; exact List.mem_toFinset.trans (order.mem_iff.trans List.mem_toFinset.symm)
    have earlier (x) (hx : x∈ls.map Prod.fst) : x∈sites [r] rs := setEq ▸ List.mem_toFinset.mpr hx
    have rival := forest_high w k c ls legal (fun x hx y hy=>same x (earlier x hx) y (earlier y hy))
    rw [setEq] at rival
    have len : ls.length=rs.length+1 := by simpa using order.length_eq
    have num := (split_high w k es).trans (grow_size run)
    change _≤(attach [(r,none)] es).countP _
    rw [attach_high]
    simp only [List.countP_cons,weight,Option.elim_none,Nat.not_lt_zero,decide_false,Bool.false_eq_true,
      if_false,List.countP_nil,Nat.zero_add]
    change ls.countP (fun e=>decide (k<weight w e)) ≤ _
    omega

private theorem layers (f : A→ℕ) (xs : List A) (M : ℕ) (cap : ∀x∈xs, f x≤M) :
    (xs.map f).sum = ∑ k ∈ Finset.range M, xs.countP (fun x=>decide (k<f x)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have bound := cap a List.mem_cons_self
    have rangeEq : (Finset.range M).filter (· < f a) = Finset.range (f a) := by
      ext j; simp only [Finset.mem_filter,Finset.mem_range]; omega
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,Finset.sum_add_distrib,
      Finset.sum_boole,rangeEq,Finset.card_range,Nat.cast_id]
    rw [ih (fun x hx=>cap x (List.mem_cons_of_mem _ hx)),Nat.add_comm]

/-- The executable tree attains maximum total intersection weight. The
comparison permits disconnected forests and arbitrary orders of the rows. -/
theorem maximum (w : V→V→ℕ) (sym : ∀x y,w x y=w y x) (vs : List V) (nd : vs.Nodup)
    (ls : List (Link V)) (legal : Legal ls) (order : (ls.map Prod.fst).Perm vs) :
    (ls.map (weight w)).sum ≤ ((tree w vs).map (weight w)).sum := by
  let M := (ls.map (weight w)).sum+((tree w vs).map (weight w)).sum
  have inside (v : List (Link V)) (sum : (v.map (weight w)).sum≤M) :
      ∀a∈v, weight w a≤M := fun a h=> (List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map.mpr ⟨a,h,rfl⟩)).trans sum
  rw [layers (weight w) ls M (inside _ (Nat.le_add_right ..)),
      layers (weight w) (tree w vs) M (inside _ (Nat.le_add_left ..))]
  exact Finset.sum_le_sum fun k _=>threshold_maximum w sym vs nd ls legal order k

end PhysicalPnp.ClauseHunter
