import SupportBudgetWeight
import SupportBudgetSplit

/-!
If both outputs must use the original depth, a longest path to the retained
one must coexist with every boundary arrival. Measure this path in the
rewired graph, without idle layers from the original certificate.
-/

namespace CompactFusion.Budget.Net

open ProofTree
open scoped Classical
noncomputable section

variable {n : ℕ} (C : Net n)

def span (i : C.I) : ℕ :=
  match _op : C.G.node i with
  | .source => 0
  | .meet a b => max (span a) (span b) + 1
  | .join a b => max (span a) (span b) + 1
termination_by C.G.depth i
decreasing_by
  · exact (C.G.andGate _op).1
  · exact (C.G.andGate _op).2.1
  · exact (C.G.orGate _op).1
  · exact (C.G.orGate _op).2.1

theorem span_pin {i} (op : C.G.node i = .source) : C.span i = 0 := by
  rw [span]
  split <;> simp_all

theorem span_meet {i a b} (op : C.G.node i = .meet a b) :
    C.span i = max (C.span a) (C.span b) + 1 := by
  rw [span]
  split <;> simp_all

theorem span_join {i a b} (op : C.G.node i = .join a b) :
    C.span i = max (C.span a) (C.span b) + 1 := by
  rw [span]
  split <;> simp_all

theorem span_le : ∀ i, C.span i ≤ C.G.depth i := by
  refine C.descend ?_
  intro i ih
  cases op : C.G.node i with
  | source => rw [C.span_pin op]; exact Nat.zero_le _
  | meet a b =>
    obtain ⟨da,db,_⟩ := C.G.andGate op
    rw [C.span_meet op]
    exact Nat.succ_le_of_lt (max_lt (lt_of_le_of_lt (ih _ da) da)
      (lt_of_le_of_lt (ih _ db) db))
  | join a b =>
    obtain ⟨da,db,_⟩ := C.G.orGate op
    rw [C.span_join op]
    exact Nat.succ_le_of_lt (max_lt (lt_of_le_of_lt (ih _ da) da)
      (lt_of_le_of_lt (ih _ db) db))

def tight : Net n where
  I := C.I
  finite := C.finite
  G :=
    { C.G with
      depth := C.span
      andGate := by
        intro i a b op
        rw [C.span_meet op]
        exact ⟨by omega,by omega,(C.G.andGate op).2.2⟩
      orGate := by
        intro i a b op
        rw [C.span_join op]
        exact ⟨by omega,by omega,(C.G.orGate op).2.2⟩ }
  signed i op := ⟨C.span_pin op,(C.signed _ op).2⟩

theorem tight_visits (g : C.I) (p : C.I → Bool) (i : C.I) :
    C.tight.Visits g p i ↔ C.Visits g p i := by
  constructor
  · exact Visits.rec (C := C.tight) (g := g) (takeLeft := p)
      (motive := fun j _ => C.Visits g p j)
      .root (fun _ o h => .both₁ h o) (fun _ o h => .both₂ h o)
      (fun _ o e h => .left h o e) (fun _ o e h => .right h o e)
  · exact Visits.rec (C := C) (g := g) (takeLeft := p)
      (motive := fun j _ => C.tight.Visits g p j)
      .root (fun _ o h => .both₁ h o) (fun _ o h => .both₂ h o)
      (fun _ o e h => .left h o e) (fun _ o e h => .right h o e)

theorem tight_support (H : Word n → Prop) (g : C.I) (x : Word n) :
    C.tight.Supported H g x ↔ C.Supported H g x := by
  constructor
  · rintro ⟨p,t⟩
    exact ⟨p,fun i h => t i ((C.tight_visits _ _ _).mpr h)⟩
  · rintro ⟨p,t⟩
    exact ⟨p,fun i h => t i ((C.tight_visits _ _ _).mp h)⟩

variable (Y : Word n → Prop) (B : Finset C.I) (dark : C.Dark Y B)

def slots (i : C.I) :=
  if C.warm Y i then (C.reduced Y B dark).span (C.wire Y B dark i) + 1 else 0

theorem meet_slots {i a b : C.I} (k : C.kept Y B i) (op : C.G.node i = .meet a b) :
    C.slots Y B dark i ≤ C.slots Y B dark a + C.slots Y B dark b := by
  have info := C.wire_node Y B dark (i := i) (by simp [plan,op])
  rw [op,rewire] at info
  obtain ⟨l,r⟩ := C.warm_and Y op k.1
  simp only [slots,if_pos k.1,if_pos l,if_pos r,(C.reduced Y B dark).span_meet info]
  omega

theorem join_slots {i a b : C.I} (k : C.kept Y B i) (op : C.G.node i = .join a b) :
    C.slots Y B dark i ≤ C.slots Y B dark a + C.slots Y B dark b := by
  obtain ⟨l,r⟩ := C.routed Y B dark k op
  cases h : C.plan Y B i with
  | none =>
    obtain ⟨u,v⟩ := C.plan_off Y B op h
    have info := C.wire_node Y B dark h
    rw [op,rewire] at info
    simp only [slots,if_pos k.1,if_pos (l.mp u).1,if_pos (r.mp v).1,
      (C.reduced Y B dark).span_join info]
    omega
  | some p =>
    obtain ⟨j,t⟩ := p
    obtain ⟨pair,_,v⟩ := C.plan_on Y B dark h
    rcases pair with p|p <;> rw [op] at p <;> cases p
    · rw [slots,if_pos k.1,C.wire_on Y B dark h]
      exact le_add_left (by rw [slots,if_pos (r.mp v).1])
    · rw [slots,if_pos k.1,C.wire_on Y B dark h]
      exact le_add_right (by rw [slots,if_pos (l.mp v).1])

theorem power_room {a b d : ℕ} (ad : a < d) (bd : b < d) :
    2 ^ a + 2 ^ b ≤ 2 ^ d := by
  have s := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ad)
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt bd)
  rw [pow_succ] at s t
  omega

theorem room :
    ∀ i, C.border Y i ⊆ B →
    mass C.G.depth (C.border Y i) + C.slots Y B dark i ≤ 2 ^ C.G.depth i := by
  refine C.descend ?_
  intro i ih subset
  by_cases h : C.warm Y i
  · have k : C.kept Y B i := ⟨h,subset⟩
    have fork {a b} (fr : C.border Y i = C.border Y a ∪ C.border Y b)
        (da : C.G.depth a < C.G.depth i) (db : C.G.depth b < C.G.depth i)
        (p : C.slots Y B dark i ≤ C.slots Y B dark a + C.slots Y B dark b) :
        mass C.G.depth (C.border Y i) + C.slots Y B dark i ≤ 2 ^ C.G.depth i := by
      rw [fr] at subset ⊢
      obtain ⟨la,lb⟩ := Finset.union_subset_iff.mp subset
      have r := mass_union C.G.depth (C.border Y a) (C.border Y b)
      have l := ih a da la
      have u := ih b db lb
      have e := power_room da db
      omega
    cases op : C.G.node i with
    | source =>
      have info := C.wire_node Y B dark (i := i) (by simp [plan,op])
      rw [op,rewire] at info
      simp [C.source_border Y h op,mass,slots,h,(C.reduced Y B dark).span_pin info,
        (C.signed i op).1]
    | meet a b =>
      obtain ⟨da,db,_⟩ := C.G.andGate op
      exact fork (C.meet_border Y h op) da db (C.meet_slots Y B dark k op)
    | join a b =>
      obtain ⟨da,db,_⟩ := C.G.orGate op
      exact fork (C.join_border Y h op) da db (C.join_slots Y B dark k op)
  · simp [C.cold Y h,mass,slots,h]

#print axioms room

end
end CompactFusion.Budget.Net
