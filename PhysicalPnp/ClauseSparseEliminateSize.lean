import PhysicalPnp.ClauseSparseEliminate

/-! Charge each clause header and each literal separately. Resolution
appends the two residual rows once, so it never copies the occurrence
of another literal. All occurrences of the pivot disappear. -/
namespace PhysicalPnp.ClauseSparseEliminate
open Std.Sat (CNF)
variable {α : Type*}

def rowCost (w : α × Bool → ℕ) (c : CNF.Clause α) := (c.map w).sum
def charge (h : ℕ) (w : α × Bool → ℕ) (F : CNF α) := (F.map (fun c => h + rowCost w c)).sum

@[simp] theorem row_append (w : α × Bool → ℕ) (c d : CNF.Clause α) :
    rowCost w (c++d) = rowCost w c + rowCost w d := by simp [rowCost]
@[simp] theorem charge_nil (h : ℕ) (w : α × Bool → ℕ) : charge h w [] = 0 := rfl
@[simp] theorem charge_cons (h : ℕ) (w : α × Bool → ℕ) (c : CNF.Clause α) (F : CNF α) :
    charge h w (c::F) = h + rowCost w c + charge h w F := rfl

variable [DecidableEq α]

def without (u : α) (w : α × Bool → ℕ) (l : α × Bool) : ℕ := if l.1=u then 0 else w l

theorem strip_cost (u : α) (w : α × Bool → ℕ) (c : CNF.Clause α) :
    rowCost w (strip u c) = rowCost (without u w) c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    by_cases eq : l.1=u <;> simp [strip,rowCost,without,eq] at ih ⊢ <;> omega

theorem bins_cost (F : CNF α) (u : α) (h : ℕ) (w : α × Bool → ℕ) :
    charge h w (bins u F).kept + charge h w (bins u F).positive + charge h w (bins u F).negative ≤
      charge h (without u w) F := by
  induction F with
  | nil => simp [bins,empty]
  | cons c F ih =>
    change charge h w (insert u c (bins u F)).kept + charge h w (insert u c (bins u F)).positive +
      charge h w (insert u c (bins u F)).negative ≤ h + rowCost (without u w) c + charge h (without u w) F
    cases hp : c.contains (u,true) <;> cases hn : c.contains (u,false) <;>
      simp only [insert,hp,hn,charge_cons,strip_cost] <;> omega

omit [DecidableEq α] in
theorem resolve_cost (cs ps ns out : CNF α) (ok : resolve cs ps ns = some out) (h : ℕ) (w : α × Bool → ℕ) :
    charge h w out ≤ charge h w cs + charge h w ps + charge h w ns := by
  cases ps with
  | nil => simp [resolve] at ok; subst out; simp
  | cons p ps =>
    cases ns with
    | nil => simp [resolve] at ok; subst out; simp
    | cons n ns =>
      cases ps <;> cases ns <;> simp [resolve] at ok
      subst out
      simp only [charge_cons,charge_nil,row_append]
      omega

theorem stripped_bound {F : CNF α} {u : α} {m : Move α} (hit : step F u = some m)
    (h : ℕ) (w : α × Bool → ℕ) : charge h w m.residual ≤ charge h (without u w) F :=
  (resolve_cost _ _ _ _ (expanded hit).1 h w).trans (bins_cost F u h w)

omit [DecidableEq α] in
theorem charge_mono (h : ℕ) (w v : α × Bool → ℕ) (smaller : ∀ l,w l≤v l) (F : CNF α) :
    charge h w F ≤ charge h v F := by
  have row (c : CNF.Clause α) : rowCost w c ≤ rowCost v c := by
    induction c with
    | nil => rfl
    | cons l c ih => exact Nat.add_le_add (smaller l) ih
  induction F with
  | nil => rfl
  | cons c F ih => exact Nat.add_le_add (Nat.add_le_add_left (row c) h) ih

theorem size_bound {F : CNF α} {u : α} {m : Move α} (hit : step F u = some m)
    (h : ℕ) (w : α × Bool → ℕ) : charge h w m.residual ≤ charge h w F :=
  (stripped_bound hit h w).trans (charge_mono h _ w (fun l => by unfold without; split <;> omega) F)

omit [DecidableEq α] in
theorem records_eq (F : CNF α) : charge 1 (fun _ => 1) F = LocalCNF.records F := by
  simp [charge, rowCost, LocalCNF.records]

theorem records_le {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) :
    LocalCNF.records m.residual ≤ LocalCNF.records F := by
  simpa only [records_eq] using size_bound hit 1 (fun _ => 1)

def weight (l t : α × Bool) : ℕ := if t=l then 1 else 0
def occurrences (F : CNF α) (u : α) (b : Bool) : ℕ := charge 0 (weight (u,b)) F
def rowCount (F : CNF α) (u : α) (b : Bool) : ℕ := F.countP (fun c => c.contains (u,b))

theorem occurrences_le {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) (v : α) (b : Bool) :
    occurrences m.residual v b ≤ occurrences F v b := size_bound hit _ _

theorem gone {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) (b : Bool) :
    occurrences m.residual u b = 0 := by
  have h := stripped_bound hit 0 (weight (u,b))
  have zero : without u (weight (u,b)) = fun _ => 0 := by
    funext l
    obtain ⟨v,s⟩ := l
    by_cases eq : v=u <;> simp [without,weight,eq]
  rw [zero] at h
  simpa [occurrences,charge,rowCost] using h

theorem rowCount_le (F : CNF α) (u : α) (b : Bool) : rowCount F u b ≤ occurrences F u b := by
  have row (c : CNF.Clause α) : (if c.contains (u,b) then 1 else 0) ≤ rowCost (weight (u,b)) c := by
    induction c with
    | nil => simp [rowCost]
    | cons l c ih =>
      by_cases eq : l=(u,b)
      · subst l; simp [List.contains_cons, weight, rowCost]
      · simp [List.contains_cons, weight, rowCost, eq, Ne.symm eq] at ih ⊢; omega
  induction F with
  | nil => rfl
  | cons c F ih =>
    have bound := row c
    change _ ≤ 0 + rowCost (weight (u,b)) c + occurrences F u b
    simp only [rowCount,List.countP_cons] at ih ⊢
    cases hit : c.contains (u,b) <;> simp only [hit, if_true, if_false, Bool.false_eq_true] at bound ⊢ <;> omega

theorem bin_counts (F : CNF α) (u : α) :
    (bins u F).positive.length ≤ rowCount F u true ∧ (bins u F).negative.length ≤ rowCount F u false := by
  induction F with
  | nil => simp [bins, empty, rowCount]
  | cons c F ih =>
    change (insert u c (bins u F)).positive.length ≤ _ ∧ (insert u c (bins u F)).negative.length ≤ _
    simp only [rowCount,List.countP_cons] at ih ⊢
    cases hp : c.contains (u,true) <;> cases hn : c.contains (u,false) <;>
      simp only [insert,hp,hn,if_true,if_false,Bool.false_eq_true,List.length_cons] <;> omega

omit [DecidableEq α] in
private theorem resolve_some (cs ps ns : CNF α) (p : ps.length ≤ 1) (n : ns.length ≤ 1) :
    ∃ out, resolve cs ps ns = some out := by
  cases ps with
  | nil => exact ⟨cs,by simp [resolve]⟩
  | cons p ps =>
    cases ns with
    | nil => exact ⟨cs,by simp [resolve]⟩
    | cons n ns =>
      cases ps <;> cases ns <;> simp_all [resolve]

/-- The eligibility test counts clauses rather than requiring distinct literals within each row. -/
theorem available (F : CNF α) (u : α) (hp : rowCount F u true ≤ 1) (hn : rowCount F u false ≤ 1) :
    ∃ m, step F u = some m := by
  obtain ⟨p,n⟩ := bin_counts F u
  obtain ⟨out,ok⟩ := resolve_some (bins u F).kept _ _ (p.trans hp) (n.trans hn)
  exact ⟨⟨out,(bins u F).positive⟩,by simp [step,ok]⟩

theorem available_pure (F : CNF α) (u : α) (b : Bool) (absent : rowCount F u b=0) :
    ∃ m, step F u=some m := by
  obtain ⟨p,n⟩ := bin_counts F u
  cases b
  · have eq : (bins u F).negative=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (absent ▸ n))
    refine ⟨⟨(bins u F).kept, (bins u F).positive⟩, ?_⟩
    simp only [step,eq]
    cases (bins u F).positive <;> simp [resolve]
  · have eq : (bins u F).positive=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (absent ▸ p))
    exact ⟨⟨(bins u F).kept, []⟩, by simp [step,eq,resolve]⟩

omit [DecidableEq α] in
private theorem charge_add (w v : α × Bool → ℕ) (F : CNF α) :
    charge 0 (fun l => w l+v l) F = charge 0 w F + charge 0 v F := by
  have row (c : CNF.Clause α) : rowCost (fun l => w l+v l) c = rowCost w c+rowCost v c := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      change w l+v l+rowCost _ c = w l+rowCost w c+(v l+rowCost v c)
      omega
  induction F with
  | nil => rfl
  | cons c F ih => simp only [charge_cons,Nat.zero_add,row,ih]; omega

theorem literal_saving {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) :
    charge 0 (fun _ => 1) m.residual + charge 0 (fun l => if l.1=u then 1 else 0) F ≤
      charge 0 (fun _ => 1) F := by
  have eq : (fun l : α × Bool => without u (fun _ => 1) l + (if l.1=u then 1 else 0)) = fun _ => 1 := by
    funext l; by_cases h : l.1=u <;> simp [without,h]
  calc
    _ ≤ _ := Nat.add_le_add_right (stripped_bound hit 0 (fun _ => 1)) _
    _ = _ := by rw [← charge_add,eq]

end PhysicalPnp.ClauseSparseEliminate
