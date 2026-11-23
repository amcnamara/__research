import PhysicalPnp.WarmCavityGraph

/-! Bounded-degree graphs retain the same occurrence-degree bound after every
deletion. The signed tree evaluator therefore approximates their exact Gibbs
marginal odds with a uniform logarithmic error at every truncation depth. -/

namespace PhysicalPnp.WarmCavityGraph

def incidence [DecidableEq V] (v : V) (t : Term V) : ℕ :=
  match classify v t with
  | .port _ => 1
  | _ => 0

def degree [DecidableEq V] (G : Graph V) (v : V) := (G.map (incidence v)).sum

@[simp] theorem field_incidence [DecidableEq V] (v i : V) (h : Unary) :
    incidence v (.field i h) = 0 := by
  by_cases hit : i=v <;> simp [incidence,classify,hit]

theorem ports_degree [DecidableEq V] (v : V) (G : Graph V) :
    (remove v G).ports.length = degree G v := by
  induction G with
  | nil => rfl
  | cons t ts ih =>
    cases e : classify v t <;>
      simp only [remove,e,insert,degree,List.map_cons,List.sum_cons,incidence,List.length_cons,ih] <;> omega

private theorem keep_eq [DecidableEq V] {v : V} {t u : Term V} (h : classify v t = .keep u) : u=t := by
  cases t with
  | field i f =>
    by_cases hit : i=v <;> simp [classify,hit] at h
    exact h.symm
  | bond i j s =>
    by_cases hit : i=v <;> by_cases hit' : j=v <;> simp [classify,hit,hit'] at h
    exact h.symm

theorem core_degree [DecidableEq V] (v : V) (G : Graph V) (w : V) :
    degree (remove v G).core w ≤ degree G w := by
  induction G with
  | nil => rfl
  | cons t ts ih =>
    change degree (insert (classify v t) (remove v ts)).core w ≤ incidence w t + degree ts w
    cases e : classify v t with
    | keep u =>
      rw [keep_eq e]
      exact Nat.add_le_add_left ih _
    | localField f => exact ih.trans (Nat.le_add_left ..)
    | port p => exact ih.trans (Nat.le_add_left ..)

@[simp] theorem freeze_degree [DecidableEq V] (e : Port V) (b : Bool) (G : Graph V) (v : V) :
    degree (freeze e b :: G) v = degree G v := by simp [degree,freeze]

@[simp] theorem absorb_degree [DecidableEq V] (ps : List (Port V)) (b : Bool) (G : Graph V) (v : V) :
    degree (absorb ps b G) v = degree G v := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (freeze_degree p b (absorb ps b G) v).trans ih

private theorem branch_degrees [DecidableEq V] (G : Graph V) (ps : List (Port V)) (w : V)
    (e : Bool × Node V) (mem : e ∈ branches G ps) : degree e.2.1 w = degree G w := by
  induction ps generalizing G with
  | nil => simp [branches] at mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact absorb_degree ..
    · exact (ih _ h).trans (freeze_degree ..)

theorem child_degree [DecidableEq V] (u : Node V) (w : V) (e : Bool × Node V) (mem : e∈children u) :
    degree e.2.1 w ≤ degree u.1 w :=
  (branch_degrees _ _ _ _ mem).le.trans (core_degree ..)

abbrev BoundedNode (V : Type*) [DecidableEq V] := {u : Node V // ∀ w, degree u.1 w ≤ 4}

def boundedChildren [DecidableEq V] (u : BoundedNode V) : List (Bool × BoundedNode V) :=
  (children u.val).attach.map (fun e => (e.val.1,⟨e.val.2,fun w => (child_degree _ w _ e.property).trans (u.property w)⟩))

def boundedTree (V : Type*) [DecidableEq V] : WarmCavityMessages.Tree (BoundedNode V) :=
  ⟨boundedChildren,fun u => unary u.val⟩

theorem branching [DecidableEq V] (u : BoundedNode V) : (boundedChildren u).length ≤ 4 := by
  simpa [boundedChildren,children,ports_degree] using u.property u.val.2

/-- The checked evaluator is a recursion over finite lists of graph records and integer pairs. -/
def evaluate [DecidableEq V] (G : Graph V) (small : ∀ w, degree G w ≤ 4) (v : V) (depth : ℕ) :=
  WarmCavityMessages.eval (boundedTree V) depth ⟨(G,v),small⟩

private theorem map_children [DecidableEq V] (u : BoundedNode V) (f : Bool × Node V → A) :
    (boundedChildren u).map (fun e => f (e.1,e.2.val)) = (children u.val).map f := by
  simp only [boundedChildren,List.map_map]
  exact List.attach_map_val (f:=f)

theorem bounded_recursion [Fintype V] [DecidableEq V] (u : BoundedNode V) :
    odds u.val.1 u.val.2 = WarmCavityMessages.aggregate
      (WarmCavityMessages.odds (unary u.val)) (boundedChildren u) (fun v => odds v.val.1 v.val.2) := by
  unfold WarmCavityMessages.aggregate
  rw [map_children u (fun e => WarmCavityMessages.factor e.1 (odds e.2.1 e.2.2))]
  exact recursion u.val

private theorem cast_factor (s : Bool) (q : ℚ) :
    ((WarmCavityMessages.factor s q : ℚ):ℝ) = WarmCavityMessages.factor s (q:ℝ) := by
  cases s <;> simp [WarmCavityMessages.factor]

private theorem cast_product [Fintype V] [DecidableEq V] (L : List (Bool × Node V)) :
    (((L.map (fun e => WarmCavityMessages.factor e.1 (odds e.2.1 e.2.2))).prod : ℚ):ℝ) =
      (L.map (fun e => WarmCavityMessages.factor e.1 (odds e.2.1 e.2.2 : ℝ))).prod := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih,cast_factor]

private theorem real_recursion [Fintype V] [DecidableEq V] (u : BoundedNode V) :
    (odds u.val.1 u.val.2 : ℝ) = WarmCavityMessages.aggregate
      (WarmCavityMessages.odds (unary u.val)) (boundedChildren u) (fun v => (odds v.val.1 v.val.2 : ℝ)) := by
  have eq := congrArg (fun r : ℚ => (r:ℝ)) (recursion u.val)
  simp only [WarmCavityMessages.aggregate,Rat.cast_mul,WarmCavityMessages.odds,Rat.cast_div,
    Rat.cast_natCast,cast_product] at eq
  unfold WarmCavityMessages.aggregate
  rw [map_children u (fun e => WarmCavityMessages.factor e.1 (odds e.2.1 e.2.2:ℝ))]
  exact eq

theorem approximation [Fintype V] [DecidableEq V] (G : Graph V) (small : ∀ w, degree G w ≤ 4)
    (v : V) (d : ℕ) :
    |Real.log (WarmCavityMessages.odds (evaluate G small v (d+1))) - Real.log (odds G v : ℝ)| ≤
      4*(4/7)^d :=
  WarmCavityMessages.log_error (boundedTree V) branching
    (fun u => ⟨(remove u.val.2 u.val.1).field.off_pos,(remove u.val.2 u.val.1).field.on_pos⟩)
    (fun u => (odds u.val.1 u.val.2 : ℝ)) (fun u => by change (0:ℝ) < (odds u.val.1 u.val.2:ℝ); exact_mod_cast odds_pos u.val.1 u.val.2)
    real_recursion d ⟨(G,v),small⟩

end PhysicalPnp.WarmCavityGraph
