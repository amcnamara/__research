import PhysicalPnp.WarmCavityMaterialize

/-! Counts for the original deletion-list implementation. The copy charge
allows a fresh materialized graph for every child, even without structural
sharing between the child graphs. -/

namespace PhysicalPnp.WarmCavityMaterialize

open WarmCavityGraph (Term Graph Node Port Role classify freeze)
open WarmCavityMessages (Weights)

theorem scan_layout [DecidableEq V] (a : ALU R) (v : V) (G : Graph V) :
    (scan a v G).value.core = (WarmCavityGraph.remove v G).core ∧
    (scan a v G).value.ports = (WarmCavityGraph.remove v G).ports := by
  induction G with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨c,p⟩ := ih
    cases z : classify v t <;> simp only [scan,WarmCavityGraph.remove,z,WarmCavityGraph.insert,c,p,and_self]

theorem scan_ticks [DecidableEq V] (a : ALU R) (v : V) (G : Graph V) :
    (scan a v G).ticks = 16*G.length+4 := by
  induction G with
  | nil => rfl
  | cons t ts ih => simp only [scan,ih,List.length_cons]; omega

theorem copy_ticks (G : Graph V) : (copy G).ticks = 4*G.length+1 := by
  induction G with | nil => rfl | cons t ts ih => simp only [copy,ih,List.length_cons]; omega

theorem attached_ticks (G : Graph V) (ps : List (Port V)) :
    (attached G ps).ticks = 8*ps.length+4*G.length+1 := by
  induction ps with
  | nil => simp [attached,copy_ticks]
  | cons p ps ih => simp only [attached,ih,List.length_cons]; omega

theorem branch_ticks (G : Graph V) (ps : List (Port V)) :
    (makeChildren G ps).ticks ≤ 1+24*ps.length*(G.length+ps.length+1) := by
  induction ps generalizing G with
  | nil => simp [makeChildren]
  | cons p ps ih =>
    have h := ih (freeze p true::G)
    simp only [makeChildren,attached_ticks,List.length_cons] at h ⊢
    nlinarith

theorem collect_ticks (a : ALU R) (child : Node V → Work (R×R)) (ps : List (Bool × Node V)) :
    (collect a child ps).ticks = 4+20*ps.length+(ps.map (fun e => (child e.2).ticks)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [collect,ih,List.length_cons,List.map_cons,List.sum_cons]; omega

private theorem map_sum_le (L : List A) (f : A → ℕ) (B : ℕ) (h : ∀ x∈L,f x≤B) :
    (L.map f).sum ≤ L.length*B := by
  have lim := List.sum_le_card_nsmul (L.map f) B (by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
    exact h v hv)
  simpa using lim

/-- Includes constructing all child records, traversal, and message arithmetic.
Scalar endpoint, record, and integer operations receive their bit price later. -/
theorem visit_budget [DecidableEq V] (a : ALU R) (d m : ℕ) (u : Node V)
    (size : u.1.length ≤ m) (degree : ∀ v, WarmCavityGraph.degree u.1 v ≤ 4) :
    (run a d u).ticks ≤ 200*(m+5)*5^d := by
  induction d generalizing u with
  | zero => simp only [run,pow_zero,Nat.mul_one]; omega
  | succ d ih =>
    obtain ⟨core,ports⟩ := scan_layout a u.2 u.1
    let f := WarmCavityGraph.remove u.2 u.1
    have sums := WarmCavityGraph.core_ports_length u.1 u.2
    change f.core.length+f.ports.length ≤ u.1.length at sums
    have four : f.ports.length ≤ 4 := (WarmCavityGraph.ports_degree u.2 u.1).le.trans (degree u.2)
    have b := branch_ticks f.core f.ports
    have b0 : 24*f.ports.length*(f.core.length+f.ports.length+1) ≤ 24*4*(m+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ four) (by omega)
    have kids := map_sum_le (WarmCavityGraph.children u) (fun e => (run a d e.2).ticks)
      (200*(m+5)*5^d) (fun e he => ih _ ((WarmCavityGraph.child_length u e he).le.trans size)
        (fun v => (WarmCavityGraph.child_degree u v e he).trans (degree v)))
    have len : (WarmCavityGraph.children u).length = f.ports.length := WarmCavityGraph.branches_length ..
    have lower : 1 ≤ 5^d := Nat.one_le_pow _ _ (by decide)
    have ample : 200*(m+5) ≤ 200*(m+5)*5^d := Nat.le_mul_of_pos_right _ lower
    simp only [run,scan_ticks,core,ports,collect_ticks,children_value]
    change 16*u.1.length+4+(makeChildren f.core f.ports).ticks+
      (4+20*(WarmCavityGraph.children u).length+
      ((WarmCavityGraph.children u).map (fun e => (run a d e.2).ticks)).sum)+8 ≤ _
    rw [len] at kids ⊢
    have total := kids.trans (Nat.mul_le_mul_right _ four)
    rw [pow_succ,← Nat.mul_assoc]
    omega

private def Valid [DecidableEq V] (m : ℕ) (u : Node V) :=
  (∀ v, WarmCavityGraph.degree u.1 v ≤ 4) ∧ WarmCavityGraph.Small u.1 ∧ u.1.length ≤ m

private theorem valid_child [DecidableEq V] {m : ℕ} {u : Node V} (h : Valid m u)
    (e : Bool × Node V) (he : e∈WarmCavityGraph.children u) : Valid m e.2 :=
  ⟨fun v => (WarmCavityGraph.child_degree u v e he).trans (h.1 v),
    WarmCavityGraph.child_small u e he h.2.1,(WarmCavityGraph.child_length u e he).le.trans h.2.2⟩

private def validTree (V : Type*) [DecidableEq V] (m : ℕ) : WarmCavityMessages.Tree {u : Node V // Valid m u} :=
  ⟨fun u => (WarmCavityGraph.children u.val).attach.map
    (fun e => (e.val.1,⟨e.val.2,valid_child u.property e.val e.property⟩)),fun u => WarmCavityGraph.unary u.val⟩

private theorem valid_eval [DecidableEq V] (m d : ℕ) (u : {u : Node V // Valid m u}) :
    WarmCavityMessages.eval (WarmCavityGraph.tree V) d u.val = WarmCavityMessages.eval (validTree V m) d u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    change _ * ((WarmCavityGraph.children u.val).map (fun e =>
      WarmCavityMessages.send e.1 (WarmCavityMessages.eval (WarmCavityGraph.tree V) d e.2))).prod =
      WarmCavityGraph.unary u.val * (((validTree V m).children u).map (fun e =>
        WarmCavityMessages.send e.1 (WarmCavityMessages.eval (validTree V m) d e.2))).prod
    rw [← List.attach_map_val (l:=WarmCavityGraph.children u.val)
      (f:=fun e => WarmCavityMessages.send e.1 (WarmCavityMessages.eval (WarmCavityGraph.tree V) d e.2))]
    change _ * _ = _ * (((WarmCavityGraph.children u.val).attach.map
      (fun e => (e.val.1,⟨e.val.2,valid_child u.property e.val e.property⟩))).map
      (fun e => WarmCavityMessages.send e.1 (WarmCavityMessages.eval (validTree V m) d e.2))).prod
    rw [List.map_map]
    congr 2
    apply List.map_congr_left
    intro e _
    exact congrArg (WarmCavityMessages.send e.val.1) (ih ⟨e.val.2,valid_child u.property e.val e.property⟩)

theorem native_weight_bound [DecidableEq V] (m d : ℕ) (u : Node V) (size : u.1.length ≤ m)
    (degree : ∀ v,WarmCavityGraph.degree u.1 v ≤ 4) (small : WarmCavityGraph.Small u.1) :
    WarmCavityMessages.Bounded (2^((2*m+12)*5^d)) (run native d u).value := by
  let root : {v : Node V // Valid m v} := ⟨u,degree,small,size⟩
  rw [run_eq,valid_eval m d root]
  apply WarmCavityMessages.weight_bound
  · intro v
    simpa [validTree,WarmCavityGraph.children,WarmCavityGraph.ports_degree] using v.property.1 v.val.2
  · intro v
    have h := WarmCavityGraph.unary_bound v.val v.property.2.1
    have cap : 4^v.val.1.length ≤ (2:ℕ)^(2*m) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_right (by decide) v.property.2.2
    exact ⟨h.1.trans cap,h.2.trans cap⟩

end PhysicalPnp.WarmCavityMaterialize
