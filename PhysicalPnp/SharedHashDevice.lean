import PhysicalPnp.PhysicalHashQueries
import PhysicalPnp.IsingPinnedClamps

/-! One fixed CNF carries the complete bank of modular prefix computations.
Each experiment addresses a terminal flag and, optionally, one source bit. -/

namespace PhysicalPnp.SharedHashDevice

open Std.Sat LocalCNF
open FiniteFilterCNF (Filter path tag)
open PinHashSearch (Test hash accepts bitTest responses)
open IsingPinnedFeasibility (Matches)

private def mutex (d m : ℕ) : CNF (FiniteFilterCNF.Var d m) :=
  each fun q : Fin m => each fun r : Fin m =>
    if q < r then [[(tag (Fin.last d) q,false), (tag (Fin.last d) r,false)]] else []

private theorem mutex_spec (y : FiniteFilterCNF.Var d m → Bool) :
    (mutex d m).eval y = true ↔ ∀ q r : Fin m, q < r →
      y (tag (Fin.last d) q) = true → y (tag (Fin.last d) r) = false := by
  simp only [mutex, eval_each]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro r
  by_cases h : q < r
  · cases hq : y (tag (Fin.last d) q) <;> cases hr : y (tag (Fin.last d) r) <;>
      simp [h, hq, hr, CNF.eval_cons, CNF.Clause.eval_cons]
  · simp [h]

/-- The reached state must be marked. Exclusivity is only required at the last layer. -/
def track (M : Filter d m) : CNF (FiniteFilterCNF.Var d m) :=
  [[(tag 0 M.start,true)]] ++ FiniteFilterCNF.transitions M ++ mutex d m

private theorem track_spec (M : Filter d m) (y : FiniteFilterCNF.Var d m → Bool) :
    (track M).eval y = true ↔
      (y (tag 0 M.start) = true ∧
        ∀ i q, y (tag i.castSucc q) = true → y (tag i.succ (M.next i q (y (.inl i)))) = true) ∧
      ∀ q r : Fin m, q < r → y (tag (Fin.last d) q) = true → y (tag (Fin.last d) r) = false := by
  simp only [track, CNF.eval_append, Bool.and_eq_true, FiniteFilterCNF.rules, mutex_spec,
    CNF.eval_cons, CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false, CNF.eval_nil,
    Bool.and_true, beq_iff_eq]

theorem last_flag (M : Filter d m) (y : FiniteFilterCNF.Var d m → Bool)
    (ok : (track M).eval y = true) (q : Fin m) :
    y (tag (Fin.last d) q) = true ↔ q = path M (y ∘ Sum.inl) (Fin.last d) := by
  obtain ⟨⟨first,step⟩,unique⟩ := (track_spec M y).mp ok
  have reached (i : Fin (d+1)) : y (tag i (path M (y ∘ Sum.inl) i)) = true := by
    induction i using Fin.induction with
    | zero => exact first
    | succ i ih => exact step i _ ih
  constructor
  · intro marked
    by_contra ne
    rcases lt_or_gt_of_ne ne with less|more
    · exact Bool.noConfusion ((reached (Fin.last d)).symm.trans (unique _ _ less marked))
    · exact Bool.noConfusion (marked.symm.trans (unique _ _ more (reached _)))
  · rintro rfl
    exact reached _

theorem track_extend (M : Filter d m) (x : Fin d → Bool) :
    (track M).eval (FiniteFilterCNF.extend M x) = true := by
  apply (track_spec M _).mpr
  refine ⟨⟨by simp [FiniteFilterCNF.extend,tag],?_⟩,?_⟩
  · intro i q marked
    have h : q = path M x i.castSucc := of_decide_eq_true marked
    simp [FiniteFilterCNF.extend,tag,h]
  · intro q r less marked
    have h : q = path M x (Fin.last d) := of_decide_eq_true marked
    exact decide_eq_false (fun e => less.ne (h.trans e.symm))

theorem track_records (M : Filter d m) : records (track M) ≤ 2+d*(m*8)+m*(m*3) := by
  have last : records (mutex d m) ≤ m*(m*3) := by
    apply records_each
    intro q
    apply records_each
    intro r
    by_cases h : q < r <;> simp [h,records]
  simp only [track, records_append]
  exact Nat.add_le_add (Nat.add_le_add_left (FiniteFilterCNF.transition_records M) 2) last

abbrev Var (d p : ℕ) := Fin d ⊕ (Fin p × (Fin (d+1) × Fin p))
def arity (d p : ℕ) := d + p*((d+1)*p)

def numbering (d p : ℕ) : Var d p ≃ Fin (arity d p) :=
  ((Equiv.refl (Fin d)).sumCongr (((Equiv.refl (Fin p)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

def includeTrack (point : Fin p) : FiniteFilterCNF.Var d p → Var d p :=
  Sum.map id (fun v => (point,v))

def machine (d : ℕ) {p : ℕ} [NeZero p] (point : Fin p) : Filter d p :=
  PhysicalHashQueries.accumulator d (ZMod.finEquiv p point) 0

def named (p : ℕ) [NeZero p] (F : CNF (Fin d)) : CNF (Var d p) :=
  F.relabel Sum.inl ++ each fun a : Fin p => (track (machine d a)).relabel (includeTrack a)

def formula (p : ℕ) [NeZero p] (F : CNF (Fin d)) : CNF (Fin (arity d p)) :=
  (named p F).relabel (numbering d p)

private theorem named_spec {p : ℕ} [NeZero p] (F : CNF (Fin d)) (y : Var d p → Bool) :
    (named p F).eval y = true ↔ F.eval (y ∘ Sum.inl) = true ∧
      ∀ a : Fin p, (track (machine d a)).eval (y ∘ includeTrack a) = true := by
  simp only [named,CNF.eval_append,Bool.and_eq_true,eval_each,CNF.eval_relabel]

def extend {p : ℕ} [NeZero p] (x : Fin d → Bool) : Var d p → Bool :=
  Sum.elim x fun v => decide (v.2.2 = path (machine d v.1) x v.2.1)

theorem named_extend {p : ℕ} [NeZero p] (F : CNF (Fin d)) (x : Fin d → Bool) (ok : F.eval x = true) :
    (named p F).eval (extend x) = true := by
  apply (named_spec F _).mpr
  refine ⟨ok,fun a => ?_⟩
  have agree : extend x ∘ includeTrack a = FiniteFilterCNF.extend (machine d a) x := by
    funext v
    cases v <;> rfl
  rw [agree]
  exact track_extend _ _

theorem description (p : ℕ) [NeZero p] (F : CNF (Fin d)) :
    records (formula p F) ≤ records F + p*(2 + d*(p*8) + p*(p*3)) := by
  simp only [formula,named,records_relabel,records_append]
  apply Nat.add_le_add_left
  apply records_each
  intro point
  rw [records_relabel]
  exact track_records _

end PhysicalPnp.SharedHashDevice
