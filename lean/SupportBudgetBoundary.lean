import SupportBudgetExtensions

/-!
The boundary consists of distinct first nonlive names. We pay for it by
bypassing every live OR with a boundary child. This includes such an OR even
when its other uses do not belong to a supported proof of the output.
-/

namespace CompactFusion.Budget.Net

open ProofTree
open scoped Classical
noncomputable section

variable {n : ℕ} (C : Net n)

theorem descend {M : C.I → Prop} (step : ∀ i, (∀ j, C.G.depth j < C.G.depth i → M j) → M i)
    (i : C.I) : M i := by
  suffices aux : ∀ k j, C.G.depth j < k → M j from aux _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i h
    exact step i (fun j d => ih j (by omega))

variable (Y : Word n → Prop)

def warm (i : C.I) := somewhere Y (C.G.val i)

theorem warm_and {i a b : C.I} (op : C.G.node i = .meet a b)
    (h : C.warm Y i) : C.warm Y a ∧ C.warm Y b := by
  obtain ⟨y,hy,t⟩ := h
  obtain ⟨s,u⟩ := ((C.G.andGate op).2.2 y).mp t
  exact ⟨⟨y,hy,s⟩,y,hy,u⟩

theorem warm_or {i a b : C.I} (op : C.G.node i = .join a b)
    (h : C.warm Y i) : C.warm Y a ∨ C.warm Y b := by
  obtain ⟨y,hy,t⟩ := h
  rcases ((C.G.orGate op).2.2 y).mp t with l|r
  · exact .inl ⟨y,hy,l⟩
  · exact .inr ⟨y,hy,r⟩

def border (i : C.I) : Finset C.I :=
  if C.warm Y i then
    match _op : C.G.node i with
    | .source => ∅
    | .meet a b => border a ∪ border b
    | .join a b => border a ∪ border b
  else {i}
termination_by C.G.depth i
decreasing_by
  · exact (C.G.andGate _op).1
  · exact (C.G.andGate _op).2.1
  · exact (C.G.orGate _op).1
  · exact (C.G.orGate _op).2.1

theorem cold {i : C.I} (h : ¬C.warm Y i) : C.border Y i = {i} := by
  rw [border, if_neg h]

theorem source_border {i : C.I} (h : C.warm Y i) (op : C.G.node i = .source) :
    C.border Y i = ∅ := by
  rw [border, if_pos h]
  split <;> simp_all

theorem meet_border {i a b : C.I} (h : C.warm Y i) (op : C.G.node i = .meet a b) :
    C.border Y i = C.border Y a ∪ C.border Y b := by
  rw [border, if_pos h]
  split <;> simp_all

theorem join_border {i a b : C.I} (h : C.warm Y i) (op : C.G.node i = .join a b) :
    C.border Y i = C.border Y a ∪ C.border Y b := by
  rw [border, if_pos h]
  split <;> simp_all

/-- An induction over the useful part of the DAG, stopping at the first
nonlive names. The two premises in the last case may overlap arbitrarily. -/
theorem trace {M : C.I → Prop} (dead : ∀ i, ¬C.warm Y i → M i)
    (pin : ∀ i, C.warm Y i → C.G.node i = .source → M i)
    (fork : ∀ i a b, C.warm Y i → C.border Y i = C.border Y a ∪ C.border Y b →
      C.G.depth a < C.G.depth i → C.G.depth b < C.G.depth i → M a → M b → M i) :
    ∀ i, M i := by
  refine C.descend ?_
  intro i ih
  by_cases h : C.warm Y i
  · cases op : C.G.node i with
    | source => exact pin i h op
    | meet a b =>
      obtain ⟨da,db,_⟩ := C.G.andGate op
      exact fork i a b h (C.meet_border Y h op) da db (ih _ da) (ih _ db)
    | join a b =>
      obtain ⟨da,db,_⟩ := C.G.orGate op
      exact fork i a b h (C.join_border Y h op) da db (ih _ da) (ih _ db)
  · exact dead i h

def Dark (B : Finset C.I) := ∀ i ∈ B, ¬ C.warm Y i

theorem border_dark : ∀ g, C.Dark Y (C.border Y g) := by
  refine C.trace Y ?_ ?_ ?_
  · intro i h
    simpa [Dark,C.cold Y h] using h
  · intro i h op
    simp [Dark,C.source_border Y h op]
  · intro i a b _ e _ _ la lb j hj
    rw [e,Finset.mem_union] at hj
    exact hj.elim (la j) (lb j)

variable (B : Finset C.I)

def kept (i : C.I) := C.warm Y i ∧ C.border Y i ⊆ B

theorem retained {i : C.I} (h : C.border Y i ⊆ B) : C.kept Y B i ∨ i ∈ B := by
  by_cases e : C.warm Y i
  · exact .inl ⟨e,h⟩
  · exact .inr (h (by simp [C.cold Y e]))

theorem upper (dark : C.Dark Y B) :
    Upper C.G Y (C.kept Y B) (fun i => i ∈ B) where
  ok _ k := k.1
  empty i h := dark i h
  meet i a b hi op := by
    obtain ⟨ha,hb⟩ := C.warm_and Y op hi.1
    have h := hi.2
    rw [C.meet_border Y hi.1 op,Finset.union_subset_iff] at h
    exact ⟨⟨ha,h.1⟩,hb,h.2⟩
  join i a b hi op := by
    have h := hi.2
    rw [C.join_border Y hi.1 op,Finset.union_subset_iff] at h
    exact ⟨C.retained Y B h.1,C.retained Y B h.2⟩

def cut (i j : C.I) := C.warm Y i ∧ j ∈ B

theorem routed (dark : C.Dark Y B) {i a b : C.I}
    (hi : C.kept Y B i) (op : C.G.node i = .join a b) :
    (¬C.cut Y B i a ↔ C.kept Y B a) ∧ (¬C.cut Y B i b ↔ C.kept Y B b) := by
  have leg (j) (h : C.kept Y B j ∨ j ∈ B) : ¬C.cut Y B i j ↔ C.kept Y B j :=
    ⟨fun k => h.resolve_right (fun b => k ⟨hi.1,b⟩), fun q r => dark j r.2 q.1⟩
  obtain ⟨l,r⟩ := (C.upper Y B dark).join i a b hi op
  exact ⟨leg a l,leg b r⟩

/-- A bypass stores the omitted child's name and the surviving wire in that
order. No assumptions on whether the two ports refer to distinct names. -/
def plan (i : C.I) : Option (C.I × C.I) :=
  match C.G.node i with
  | .join a b =>
    if C.cut Y B i a then some (a,b)
    else if C.cut Y B i b then some (b,a) else none
  | _ => none

theorem plan_off {i a b : C.I} (op : C.G.node i = .join a b) (h : C.plan Y B i = none) :
    ¬ C.cut Y B i a ∧ ¬ C.cut Y B i b := by
  by_cases s : C.cut Y B i a <;> simp_all [plan]

theorem plan_on (dark : C.Dark Y B) {i j k : C.I} (h : C.plan Y B i = some (j,k)) :
    (C.G.node i = .join j k ∨ C.G.node i = .join k j) ∧ C.cut Y B i j ∧
      ¬ C.cut Y B i k := by
  have other {a b} (op : C.G.node i = .join a b)
      (l : C.cut Y B i a) (r : C.cut Y B i b) : False :=
    (C.warm_or Y op l.1).elim (dark a l.2) (dark b r.2)
  cases op : C.G.node i with
  | source | meet => simp [plan,op] at h
  | join a b =>
    by_cases s : C.cut Y B i a
    · simp [plan,op,s] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.inl rfl,s,other op s⟩
    by_cases t : C.cut Y B i b
    · simp [plan,op,s,t] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.inr rfl,t,s⟩
    simp [plan,op,s,t] at h

theorem earlier (dark : C.Dark Y B) {i j k : C.I} (h : C.plan Y B i = some (j,k)) :
    C.G.depth k < C.G.depth i := by
  rcases (C.plan_on Y B dark h).1 with l|r
  · exact (C.G.orGate l).2.1
  · exact (C.G.orGate r).1

def bypass : Finset C.I := Finset.univ.filter fun i => C.plan Y B i ≠ none

def omitted (i : C.I) := ((C.plan Y B i).getD (i,i)).1

theorem pay (dark : C.Dark Y B) {i a b : C.I} (h : C.warm Y i)
    (op : C.G.node i = .join a b) :
    (a ∈ B → a ∈ (C.bypass Y B).image (C.omitted Y B)) ∧
    (b ∈ B → b ∈ (C.bypass Y B).image (C.omitted Y B)) := by
  constructor
  · intro ha
    have e : C.plan Y B i = some (a,b) := by simp [plan,op,cut,h,ha]
    exact Finset.mem_image.mpr ⟨i,by simp [bypass,e],by simp [omitted,e]⟩
  · intro hb
    have ha : a ∉ B :=
      fun t => (C.warm_or Y op h).elim (dark a t) (dark b hb)
    have e : C.plan Y B i = some (b,a) := by simp [plan,op,cut,h,ha,hb]
    exact Finset.mem_image.mpr ⟨i,by simp [bypass,e],by simp [omitted,e]⟩

theorem funding (g : C.I) (hg : C.warm Y g) :
    (C.border Y g).card ≤ (C.bypass Y (C.border Y g)).card := by
  let T := C.border Y g
  have dk := C.border_dark Y g
  let U := (C.bypass Y T).image (C.omitted Y T)
  have step : ∀ i, C.kept Y T i → C.border Y i ⊆ U := by
    refine C.descend ?_
    intro i ih hi
    cases op : C.G.node i with
    | source => simp [C.source_border Y hi.1 op]
    | meet a b =>
      obtain ⟨da,db,_⟩ := C.G.andGate op
      obtain ⟨pa,pb⟩ := (C.upper Y T dk).meet i a b hi op
      rw [C.meet_border Y hi.1 op, Finset.union_subset_iff]
      exact ⟨ih a da pa,ih b db pb⟩
    | join a b =>
      have branch {j} (d : C.G.depth j < C.G.depth i) (part : C.kept Y T j ∨ j ∈ T)
          (payj : j ∈ T → j ∈ U) : C.border Y j ⊆ U := by
        rcases part with good|bad
        · exact ih j d good
        · rw [C.cold Y (dk j bad), Finset.singleton_subset_iff]
          exact payj bad
      obtain ⟨da,db,_⟩ := C.G.orGate op
      obtain ⟨pa,pb⟩ := (C.upper Y T dk).join i a b hi op
      obtain ⟨sa,sb⟩ := C.pay Y T dk hi.1 op
      rw [C.join_border Y hi.1 op, Finset.union_subset_iff]
      exact ⟨branch da pa sa,branch db pb sb⟩
  exact (Finset.card_le_card (step g ⟨hg,Finset.Subset.refl _⟩)).trans Finset.card_image_le

#print axioms funding

end
end CompactFusion.Budget.Net
