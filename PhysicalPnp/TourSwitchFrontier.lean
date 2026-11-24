import PhysicalPnp.TourSwitchCutParity
import Mathlib.Data.Finset.Powerset

/-! A switch group lists its sources and the two routed targets in each row.
Names are never reassigned while they are live. The distinguished vertex zero
always has color false, so only successor names occupy the frontier. -/
namespace PhysicalPnp.TourSwitchFrontier

abbrev Region (n : ℕ) := Finset (Fin n)
abbrev Row (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

structure Group (n : ℕ) where
  rows : List (Row n)
  deriving DecidableEq

def tint (a : Region n) : Fin (n+1) → Bool :=
  Fin.cases false (fun i=>decide (i∈a))

def Group.touches (g : Group n) (i : Fin n) : Bool :=
  g.rows.any (fun e=>e.1==i.succ || e.2.1==i.succ || e.2.2==i.succ)

def Group.scope (g : Group n) : Region n := Finset.univ.filter (fun i=>g.touches i=true)

def Group.keep (g : Group n) (b : Bool) (a : Region n) : Bool :=
  g.rows.all (fun e=>tint a e.1 == tint a (if b then e.2.2 else e.2.1))

def Group.weight (g : Group n) (b : Bool) (a : Region n) : ZMod 2 :=
  if g.keep b a then 1 else 0

theorem Group.scope_iff (g : Group n) (i : Fin n) : i∈g.scope ↔
    ∃ e∈g.rows,e.1=i.succ ∨ e.2.1=i.succ ∨ e.2.2=i.succ := by
  simp [Group.scope,Group.touches,or_assoc]

theorem Group.weight_congr (g : Group n) (b : Bool) {a a' : Region n}
    (same : ∀i∈g.scope,(i∈a ↔ i∈a')) : g.weight b a=g.weight b a' := by
  have localize (v : Fin (n+1)) (touch : ∀ i,v=i.succ → i∈g.scope) :
      tint a v=tint a' v := by
    revert touch
    refine Fin.cases (fun _=>rfl) (fun i touch=>?_) v
    simpa only [tint,Fin.cases_succ,decide_eq_decide] using same i (touch i rfl)
  have one (e : Row n) (mem : e∈g.rows) :
      (tint a e.1 == tint a (if b then e.2.2 else e.2.1)) =
      (tint a' e.1 == tint a' (if b then e.2.2 else e.2.1)) := by
    have h₁ := localize e.1 (fun i h=>(g.scope_iff i).mpr ⟨e,mem,Or.inl h⟩)
    have h₂ := localize e.2.1 (fun i h=>(g.scope_iff i).mpr ⟨e,mem,Or.inr (Or.inl h)⟩)
    have h₃ := localize e.2.2 (fun i h=>(g.scope_iff i).mpr ⟨e,mem,Or.inr (Or.inr h)⟩)
    cases b <;> simp [h₁,h₂,h₃]
  have eq : g.keep b a=g.keep b a' := by
    apply Bool.eq_iff_iff.mpr
    simp only [Group.keep,List.all_eq_true]
    constructor <;> intro h e hm
    · rw [←one e hm]; exact h e hm
    · rw [one e hm]; exact h e hm
  simp only [Group.weight,eq]

def sites : List (Group n) → Region n
  | [] => ∅
  | g::gs => g.scope ∪ sites gs

def live (past : Region n) (gs : List (Group n)) : Region n := past ∩ sites gs

def fresh (past : Region n) (g : Group n) : Region n := g.scope \ past

def bag (past : Region n) (g : Group n) (gs : List (Group n)) : Region n :=
  live past (g::gs) ∪ fresh past g

def widthFrom (past : Region n) : List (Group n) → ℕ
  | [] => 0
  | g::gs => max (bag past g gs).card (widthFrom (past∪g.scope) gs)

def width (gs : List (Group n)) := widthFrom ∅ gs

theorem after_subset (past : Region n) (g : Group n) (gs : List (Group n)) :
    live (past∪g.scope) gs ⊆ bag past g gs := by
  intro i
  simp only [live,sites,bag,fresh,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem live_width (past : Region n) (gs : List (Group n)) : (live past gs).card≤widthFrom past gs := by
  cases gs with
  | nil => simp [live,sites,widthFrom]
  | cons g gs =>
    exact (Finset.card_le_card (Finset.subset_union_left (s₂:=fresh past g))).trans (Nat.le_max_left ..)

def product (steps : List (Group n × Bool)) (x : Region n) : ZMod 2 :=
  (steps.map (fun p=>p.1.weight p.2 x)).prod

theorem product_congr (steps : List (Group n × Bool)) {a a' : Region n}
    (h : ∀i∈sites (steps.map Prod.fst),(i∈a ↔ i∈a')) : product steps a=product steps a' := by
  induction steps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,sites,Finset.mem_union] at h
    simp only [product,List.map_cons,List.prod_cons]
    exact congrArg₂ _ (p.1.weight_congr _ (fun i hi=>h i (Or.inl hi))) (ih (fun i hi=>h i (Or.inr hi)))

/-- Each subset of two disjoint sets corresponds to a unique pair of subsets. -/
theorem sum_parts (s t : Region n) (dis : Disjoint s t) (f : Region n→ZMod 2) :
    (∑x ∈ (s∪t).powerset,f x) = ∑a∈s.powerset,∑b∈t.powerset,f (a∪b) := by
  rw [←Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _=>p.1∪p.2) (fun x _=>(x∩s,x∩t)) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
  · intro x _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    have sa := Finset.mem_powerset.mp ha
    have sb := Finset.mem_powerset.mp hb
    have no := Finset.disjoint_left.mp dis
    apply Prod.ext <;> ext i <;> simp only [Finset.mem_inter,Finset.mem_union,Prod.fst,Prod.snd] <;>
      have left : i∈a → i∈s := fun h=>sa h <;>
      have right : i∈b → i∈t := fun h=>sb h <;>
      have separate : i∈s → i∉t := fun h=>no h <;> tauto
  · intro x hx
    have sub := Finset.mem_powerset.mp hx
    ext i
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · tauto
    · intro hi
      rcases Finset.mem_union.mp (sub hi) with h|h
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,h⟩

/-- Semantic sum over the as-yet unseen names; used only in the proof. -/
def completion (past : Region n) (steps : List (Group n × Bool)) (u : Region n) : ZMod 2 :=
  ∑x∈(sites (steps.map Prod.fst) \ past).powerset,product steps (u∪x)

theorem completion_nil (past u : Region n) : completion past [] u=1 := by
  simp [completion,sites,product]

/-- First introduce precisely the new names of this group. Its surviving
colors become the next boundary. Everything else can be forgotten. -/
theorem completion_cons (past : Region n) (g : Group n) (b : Bool)
    (steps : List (Group n × Bool)) (u : Region n) (valid : u⊆live past (g::steps.map Prod.fst)) :
    completion past ((g,b)::steps) u =
      ∑t∈(fresh past g).powerset, g.weight b (u∪t) *
        completion (past∪g.scope) steps ((u∪t)∩live (past∪g.scope) (steps.map Prod.fst)) := by
  let future:=sites (steps.map Prod.fst)
  let rest:=future \ (past∪g.scope)
  have sets : (g.scope∪future) \ past = fresh past g ∪ rest := by
    ext i; simp only [fresh,rest,Finset.mem_union,Finset.mem_sdiff]; tauto
  have separated : Disjoint (fresh past g) rest := by
    rw [Finset.disjoint_left]
    intro i hi hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hi).1)
  unfold completion
  simp only [List.map_cons,sites]
  rw [sets,sum_parts _ _ separated]
  apply Finset.sum_congr rfl
  intro t ht
  have sub := Finset.mem_powerset.mp ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have rem := Finset.mem_powerset.mp hr
  change g.weight b (u∪(t∪r)) * product steps (u∪(t∪r)) = _
  apply congrArg₂ (·*·)
  · apply g.weight_congr
    intro i hi
    have no (mem : i∈r) := (Finset.mem_sdiff.mp (rem mem)).2 (Finset.mem_union_right _ hi)
    simp only [Finset.mem_union]; tauto
  · apply product_congr
    intro i hi
    have left (m : i∈u) := (Finset.mem_inter.mp (valid m)).1
    have right (m : i∈t) := (Finset.mem_sdiff.mp (sub m)).1
    simp only [live,Finset.mem_union,Finset.mem_inter]
    tauto

end PhysicalPnp.TourSwitchFrontier
