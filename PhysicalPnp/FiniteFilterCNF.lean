import PhysicalPnp.ParsimoniousCNF

/-! A deterministic finite-state filter on an assignment can be attached to its
CNF. Positive reachability flags suffice for an existential decision. -/

namespace PhysicalPnp.FiniteFilterCNF

open Std.Sat LocalCNF

structure Filter (d m : ℕ) where
  start : Fin m
  next : Fin d → Fin m → Bool → Fin m
  accept : Fin m → Bool

def path (M : Filter d m) (a : Fin d → Bool) : Fin (d+1) → Fin m :=
  Fin.induction M.start (fun i q => M.next i q (a i))

@[simp] theorem path_zero (M : Filter d m) (a : Fin d → Bool) : path M a 0 = M.start := rfl

@[simp] theorem path_succ (M : Filter d m) (a : Fin d → Bool) (i : Fin d) :
    path M a i.succ = M.next i (path M a i.castSucc) (a i) := rfl

def verdict (M : Filter d m) (a : Fin d → Bool) := M.accept (path M a (Fin.last d))

abbrev Var (d m : ℕ) := Fin d ⊕ (Fin (d+1) × Fin m)

def tag (r : Fin (d+1)) (q : Fin m) : Var d m := .inr (r,q)

def transitions (M : Filter d m) : CNF (Var d m) :=
  each fun i : Fin d => each fun q : Fin m =>
    [[(tag i.castSucc q,false), (.inl i,true), (tag i.succ (M.next i q false),true)],
     [(tag i.castSucc q,false), (.inl i,false), (tag i.succ (M.next i q true),true)]]

def terminal (M : Filter d m) : CNF (Var d m) := each fun q : Fin m =>
  if M.accept q then [] else [[(tag (Fin.last d) q,false)]]

theorem rules (M : Filter d m) (a : Var d m → Bool) :
    (transitions M).eval a = true ↔ ∀ i q, a (tag i.castSucc q) = true →
      a (tag i.succ (M.next i q (a (.inl i)))) = true := by
  simp only [transitions, eval_each]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro q
  cases h : a (.inl i) <;> cases g : a (tag i.castSucc q) <;>
    simp [CNF.eval_cons, CNF.Clause.eval_cons, h, g]

private theorem end_test (M : Filter d m) (a : Var d m → Bool) :
    (terminal M).eval a = true ↔ ∀ q, a (tag (Fin.last d) q) = true → M.accept q = true := by
  simp only [terminal, eval_each]
  apply forall_congr'
  intro q
  cases h : M.accept q <;> cases g : a (tag (Fin.last d) q) <;>
    simp [CNF.eval_cons, CNF.Clause.eval_cons, h, g]

def named (f : CNF (Fin d)) (M : Filter d m) : CNF (Var d m) :=
  f.relabel Sum.inl ++ [[(tag 0 M.start,true)]] ++ transitions M ++ terminal M

private theorem named_spec (f : CNF (Fin d)) (M : Filter d m) (a : Var d m → Bool) :
    (named f M).eval a = true ↔
      ((f.eval (a ∘ Sum.inl) = true ∧ a (tag 0 M.start) = true) ∧
       ∀ i q, a (tag i.castSucc q) = true → a (tag i.succ (M.next i q (a (.inl i)))) = true) ∧
      ∀ q, a (tag (Fin.last d) q) = true → M.accept q = true := by
  simp only [named, CNF.eval_append, Bool.and_eq_true, rules, end_test, CNF.eval_relabel,
    CNF.eval_cons, CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false, CNF.eval_nil,
    Bool.and_true, beq_iff_eq]

def extend (M : Filter d m) (a : Fin d → Bool) : Var d m → Bool :=
  Sum.elim a fun (r,q) => decide (q = path M a r)

theorem project (f : CNF (Fin d)) (M : Filter d m) (a : Var d m → Bool)
    (valid : (named f M).eval a = true) :
    f.eval (a ∘ Sum.inl) = true ∧ verdict M (a ∘ Sum.inl) = true := by
  obtain ⟨⟨⟨base,first⟩,step⟩,last⟩ := (named_spec f M a).mp valid
  have forced (i : Fin (d+1)) : a (tag i (path M (a ∘ Sum.inl) i)) = true := by
    induction i using Fin.induction with
    | zero => exact first
    | succ i ih => exact step i _ ih
  exact ⟨base,last _ (forced _)⟩

theorem lift (f : CNF (Fin d)) (M : Filter d m) (a : Fin d → Bool)
    (base : f.eval a = true) (ok : verdict M a = true) : (named f M).eval (extend M a) = true := by
  apply (named_spec ..).mpr
  refine ⟨⟨⟨base,by simp [extend,tag]⟩,?_⟩,?_⟩
  · intro i q flagged
    have eq : q = path M a i.castSucc := of_decide_eq_true flagged
    simp [extend,tag,eq]
  · intro q flagged
    have eq : q = path M a (Fin.last d) := of_decide_eq_true flagged
    exact eq ▸ ok

def numbering (d m : ℕ) : Var d m ≃ Fin (d+(d+1)*m) :=
  ((Equiv.refl (Fin d)).sumCongr finProdFinEquiv).trans finSumFinEquiv

def formula (f : CNF (Fin d)) (M : Filter d m) : CNF (Fin (d+(d+1)*m)) :=
  (named f M).relabel (numbering d m)

theorem satisfiable (f : CNF (Fin d)) (M : Filter d m) :
    (∃ a, (formula f M).eval a = true) ↔ ∃ a, f.eval a = true ∧ verdict M a = true := by
  constructor
  · rintro ⟨a,h⟩
    rw [formula, CNF.eval_relabel] at h
    exact ⟨_,project f M _ h⟩
  · rintro ⟨a,base,ok⟩
    refine ⟨extend M a ∘ (numbering d m).symm,?_⟩
    simpa [formula, Function.comp_def] using lift f M a base ok

theorem transition_records (M : Filter d m) : records (transitions M) ≤ d*(m*8) := by
  apply records_each
  intro i
  apply records_each
  intro q
  rfl

theorem record_bound (f : CNF (Fin d)) (M : Filter d m) :
    records (formula f M) ≤ records f + 2 + d*(m*8) + m*2 := by
  have stop : records (terminal M) ≤ m*2 := by
    apply records_each
    intro q
    cases h : M.accept q <;> simp [h,records]
  simp only [formula,named,records_relabel,records_append]
  exact Nat.add_le_add (Nat.add_le_add_left (transition_records M) _) stop

end PhysicalPnp.FiniteFilterCNF
