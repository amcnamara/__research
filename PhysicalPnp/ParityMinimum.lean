import PhysicalPnp.ParityMinimumCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every reachable syndrome receives a genuine selection of minimum total
weight. The result may be read in input order. Repeated and zero columns and
zero weights require no special hypothesis. -/
namespace PhysicalPnp.ParityMinimum

private theorem cancel (u v : Bits k) : add u (add u v)=v := by
  funext i
  cases a : u i <;> cases b : v i <;> simp [add,a,b]

theorem syndrome_cons (c : Fin (t+1)→Bits k) (b : Bool) (e : Bits t) :
    syndrome c (Fin.cons b e) =
      if b then add (c 0) (syndrome (Fin.tail c) e) else syndrome (Fin.tail c) e := by
  simp [syndrome]

private theorem cost_split (w : Fin (t+1)→ℕ) (e : Bits (t+1)) :
    cost w e=(if e 0 then w 0 else 0)+cost (Fin.tail w) (Fin.tail e) := by
  rw [cost,Fin.sum_univ_succ]
  rfl

theorem cost_cons (w : Fin (t+1)→ℕ) (b : Bool) (e : Bits t) :
    cost w (Fin.cons b e)=(if b then w 0 else 0)+cost (Fin.tail w) e := by simp [cost_split]

private theorem base_eq (c : Fin 0→Bits k) (w : Fin 0→ℕ) (s : Bits k) :
    decode c w s=if s=zero k then some ⟨0,[],rfl⟩ else none := lookup_base s

theorem step (c : Fin (t+1)→Bits k) (w : Fin (t+1)→ℕ) (s : Bits k) :
    decode c w s=better ((decode (Fin.tail c) (Fin.tail w) s).map (Result.prefix false (w 0)))
      ((decode (Fin.tail c) (Fin.tail w) (add (c 0) s)).map (Result.prefix true (w 0))) :=
  lookup_next _ _ _ _

private theorem member (a b : Option (Result t)) (r : Result t) (h : better a b=some r) :
    a=some r ∨ b=some r := by
  cases a with
  | none => cases b <;> exact Or.inr h
  | some a =>
    cases b with
    | none => exact Or.inl h
    | some b =>
      change (if a.cost≤b.cost then some a else some b)=some r at h
      split at h
      · exact Or.inl h
      · exact Or.inr h

private theorem left (a : Result t) (b : Option (Result t)) :
    ∃ r,better (some a) b=some r ∧ r.cost≤a.cost := by
  cases b with
  | none => exact ⟨a,rfl,le_rfl⟩
  | some b =>
    by_cases h : a.cost≤b.cost
    · exact ⟨a,by simp [better,h],le_rfl⟩
    · exact ⟨b,by simp [better,h],by omega⟩

private theorem right (a : Option (Result t)) (b : Result t) :
    ∃ r,better a (some b)=some r ∧ r.cost≤b.cost := by
  cases a with
  | none => exact ⟨b,rfl,le_rfl⟩
  | some a =>
    by_cases h : a.cost≤b.cost
    · exact ⟨a,by simp [better,h],h⟩
    · exact ⟨b,by simp [better,h],le_rfl⟩

theorem sound (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (r : Result t)
    (hit : decode column weight target=some r) :
    syndrome column r.read=target ∧ r.cost=cost weight r.read := by
  induction t generalizing target with
  | zero =>
    rw [base_eq] at hit
    split at hit
    next eq =>
      obtain rfl := Option.some.inj hit
      exact ⟨eq.symm,by simp [cost]⟩
    next => contradiction
  | succ t ih =>
    rw [step] at hit
    rcases member _ _ r hit with h|h
    · obtain ⟨q,previous,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨syn,price⟩ := ih _ _ _ _ previous
      rw [Result.read_prefix,syndrome_cons,cost_cons]
      simp [Result.prefix,syn,price]
    · obtain ⟨q,previous,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨syn,price⟩ := ih _ _ _ _ previous
      rw [Result.read_prefix,syndrome_cons,cost_cons]
      simp [Result.prefix,syn,price,cancel]

private theorem attained (column : Fin t→Bits k) (weight : Fin t→ℕ) (e : Bits t) :
    ∃r,decode column weight (syndrome column e)=some r ∧ r.cost≤cost weight e := by
  induction t with
  | zero => exact ⟨⟨0,[],rfl⟩,by simp [syndrome,base_eq],by simp [cost]⟩
  | succ t ih =>
    obtain ⟨q,previous,bound⟩ := ih (Fin.tail column) (Fin.tail weight) (Fin.tail e)
    rw [cost_split,syndrome,step]
    cases h : e 0 with
    | false =>
      simp only [Bool.false_eq_true,if_false,previous,Option.map_some,zero_add]
      obtain ⟨r,hit,le⟩ := left (q.prefix false _) _
      exact ⟨r,hit,le.trans (by simpa [Result.prefix] using bound)⟩
    | true =>
      simp only [if_true,cancel,previous,Option.map_some]
      obtain ⟨r,hit,le⟩ := right _ (q.prefix true _)
      exact ⟨r,hit,le.trans (by simpa [Result.prefix] using Nat.add_le_add_left bound (weight 0))⟩

theorem complete (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k)
    (e : Bits t) (feasible : syndrome column e=target) :
    ∃r,decode column weight target=some r := by
  obtain ⟨r,hit,_⟩ := attained column weight e
  exact ⟨r,feasible ▸ hit⟩

theorem optimal (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (r : Result t)
    (hit : decode column weight target=some r) (e : Bits t) (feasible : syndrome column e=target) :
    r.cost≤cost weight e := by
  obtain ⟨q,previous,le⟩ := attained column weight e
  rw [feasible,hit] at previous
  exact (Option.some.inj previous).symm ▸ le

theorem none_iff (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) :
    decode column weight target=none ↔ ¬∃e,syndrome column e=target := by
  constructor
  · rintro h ⟨e,ok⟩
    obtain ⟨r,hit⟩ := complete column weight target e ok
    rw [h] at hit
    contradiction
  · intro absent
    cases hit : decode column weight target with
    | none => rfl
    | some r => exact (absent ⟨r.read,(sound column weight target r hit).1⟩).elim

/-- All stored costs are sums of nonnegative input weights, giving a word
width controlled by the sum of weights even when an individual weight is large. -/
theorem cost_bound (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (r : Result t)
    (hit : decode column weight target=some r) : r.cost≤∑i,weight i := by
  rw [(sound column weight target r hit).2,cost]
  exact Finset.sum_le_sum (fun i _=>by split <;> simp)

end PhysicalPnp.ParityMinimum
