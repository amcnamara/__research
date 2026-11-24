import PhysicalPnp.Locality
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! Forward finite-state ranges and a backward relevance pass on a radius-one
cone. Every successive range row is materialized in an array. A predecessor
is visited only when changing the corresponding argument can change the given
rule on the local Cartesian product of reachable-state overapproximations. -/
namespace PhysicalPnp.HistoryBoundaryDepend

variable {S T : Type} [DecidableEq S] [DecidableEq T]

def varies (states : Finset S) (f : S → T) : Bool :=
  decide (∃ a ∈ states, ∃ b ∈ states, f a ≠ f b)

omit [DecidableEq S] in
private theorem agrees {states : Finset S} (f : S → T) {a b : S} (ha : a∈states) (hb : b∈states)
    (same : varies states f=true → a=b) : f a=f b := by
  by_contra ne
  exact ne (congrArg f (same (decide_eq_true ⟨a,ha,b,hb,ne⟩)))

def image (R : Rule S) (A B C : Finset S) : Finset S :=
  (A.product (B.product C)).image (fun t => R t.1 t.2.1 t.2.2)

theorem mem_image (R : Rule S) {A B C : Finset S} {x y z : S} (a : x∈A) (b : y∈B) (c : z∈C) :
    R x y z ∈ image R A B C := Finset.mem_image.mpr ⟨(x,y,z),by simp [a,b,c],rfl⟩

structure Axes where
  left : Bool
  center : Bool
  right : Bool
  deriving DecidableEq, Repr

def axes (R : Rule S) (A B C : Finset S) : Axes where
  left := decide (∃ y∈B, ∃ z∈C, varies A (fun x => R x y z)=true)
  center := decide (∃ x∈A, ∃ z∈C, varies B (fun y => R x y z)=true)
  right := decide (∃ x∈A, ∃ y∈B, varies C (R x y)=true)

theorem local_agrees (R : Rule S) {A B C : Finset S} {l c r l' c' r' : S}
    (hl : l∈A) (hc : c∈B) (hr : r∈C) (hl' : l'∈A) (hc' : c'∈B) (hr' : r'∈C)
    (left : (axes R A B C).left=true → l=l') (center : (axes R A B C).center=true → c=c')
    (right : (axes R A B C).right=true → r=r') : R l c r=R l' c' r' := by
  calc
    _ = R l' c r := agrees (fun x => R x c r) hl hl' (fun varied => left (decide_eq_true ⟨c,hc,r,hr,varied⟩))
    _ = R l' c' r := agrees (fun y => R l' y r) hc hc' (fun varied => center (decide_eq_true ⟨l',hl',r,hr,varied⟩))
    _ = _ := agrees (R l' c') hr hr' (fun varied => right (decide_eq_true ⟨l',hl',c',hc',varied⟩))

def Inside (d : ℕ) (i : ℤ) : Prop := -(d:ℤ)≤i ∧ i≤d

def table (d : ℕ) (f : ℤ → T) : Array T :=
  Array.ofFn (fun j : Fin (2*d+1) => f ((j.val:ℤ)-d))

def row (d : ℕ) (entries : Array (Finset S)) (i : ℤ) : Finset S :=
  if i < -(d:ℤ) then ∅ else entries[(i+d).toNat]?.getD ∅

omit [DecidableEq S] in
theorem row_table {d : ℕ} (f : ℤ → Finset S) {i : ℤ} (inside : Inside d i) :
    row d (table d f) i=f i := by
  obtain ⟨lo,hi⟩ := inside
  have index : (i+d).toNat < 2*d+1 := by omega
  simp [row,not_lt.mpr lo,table,Array.getElem?_eq_getElem,index,max_eq_left (by omega : 0≤i+d)]

def next (R : Rule S) (ranges : ℤ → Finset S) (i : ℤ) : Finset S :=
  image R (ranges (i-1)) (ranges i) (ranges (i+1))

def predecessors (R : Rule S) (ranges : ℤ → Finset S) (i : ℤ) : Finset ℤ :=
  let a := axes R (ranges (i-1)) (ranges i) (ranges (i+1))
  (if a.left then {i-1} else ∅) ∪ (if a.center then {i} else ∅) ∪ (if a.right then {i+1} else ∅)

private theorem mem_predecessors (R : Rule S) (ranges : ℤ → Finset S) (i j : ℤ) :
    let a := axes R (ranges (i-1)) (ranges i) (ranges (i+1))
    j ∈ predecessors R ranges i ↔
      (a.left=true ∧ j=i-1) ∨ (a.center=true ∧ j=i) ∨ (a.right=true ∧ j=i+1) := by
  unfold predecessors
  dsimp only
  split <;> split <;> split <;> simp_all [or_assoc]

structure Plan where
  needed : Finset ℤ
  forward : ℕ
  backward : ℕ

def build (R : Rule S) (read : S → Bool) : (d : ℕ) → (ℤ → Finset S) → Plan
  | 0, ranges => ⟨if varies (ranges 0) read then {0} else ∅,0,0⟩
  | d+1, ranges =>
    let entries := table d (next R ranges)
    let tail := build R read d (row d entries)
    ⟨tail.needed.biUnion (predecessors R ranges),2*d+1+tail.forward,tail.needed.card+tail.backward⟩

theorem inside (R : Rule S) (read : S → Bool) (d : ℕ) (ranges : ℤ → Finset S) :
    ∀ i ∈ (build R read d ranges).needed, Inside d i := by
  induction d generalizing ranges with
  | zero =>
    intro i hi
    by_cases test : varies (ranges 0) read=true <;> simp_all [build,Inside]
  | succ d ih =>
    intro i hi
    obtain ⟨j,tail,hs⟩ := Finset.mem_biUnion.mp hi
    have prev := ih _ j tail
    unfold Inside at *
    rcases (mem_predecessors R ranges j i).mp hs with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩ <;> omega

theorem work (R : Rule S) (read : S → Bool) (d : ℕ) (ranges : ℤ → Finset S) :
    (build R read d ranges).forward = d^2 ∧ (build R read d ranges).backward ≤ d^2 := by
  induction d generalizing ranges with
  | zero => simp [build]
  | succ d ih =>
    let nextRow := row d (table d (next R ranges))
    have rec := ih nextRow
    have contained : (build R read d nextRow).needed ⊆ Finset.Icc (-(d:ℤ)) d :=
      fun i hi => Finset.mem_Icc.mpr (inside R read d nextRow i hi)
    have size := Finset.card_le_card contained
    rw [Int.card_Icc] at size
    change 2*d+1+(build R read d nextRow).forward=(d+1)^2 ∧
      (build R read d nextRow).needed.card+(build R read d nextRow).backward≤(d+1)^2
    rw [rec.1,add_sq]
    simp only [mul_one,one_pow]
    omega

theorem sound (R : Rule S) (read : S → Bool) (d : ℕ) (ranges : ℤ → Finset S) (u v : ℤ → S)
    (hu : ∀ i, Inside d i → u i∈ranges i) (hv : ∀ i, Inside d i → v i∈ranges i)
    (same : ∀ i ∈ (build R read d ranges).needed, u i=v i) :
    read (evolve R u d 0)=read (evolve R v d 0) := by
  induction d generalizing ranges u v with
  | zero =>
    exact agrees read (hu 0 (by norm_num [Inside])) (hv 0 (by norm_num [Inside]))
      (fun test => same 0 (by simp [build,test]))
  | succ d ih =>
    let nextRow := row d (table d (next R ranges))
    have lift (f : ℤ → S) (ok : ∀ i, Inside (d+1) i → f i∈ranges i) :
        ∀ i, Inside d i → tickLine R f i∈nextRow i := by
      intro i hi
      rw [show nextRow i=next R ranges i from row_table _ hi]
      apply mem_image R <;> apply ok <;> unfold Inside at * <;> omega
    rw [←evolve_after_tick,←evolve_after_tick]
    apply ih nextRow _ _ (lift u hu) (lift v hv)
    intro i hi
    have here := inside R read d nextRow i hi
    have both (j : ℤ) (hj : j ∈ predecessors R ranges i) : u j=v j :=
      same j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
    apply local_agrees R
    · apply hu; unfold Inside at *; omega
    · apply hu; unfold Inside at *; omega
    · apply hu; unfold Inside at *; omega
    · apply hv; unfold Inside at *; omega
    · apply hv; unfold Inside at *; omega
    · apply hv; unfold Inside at *; omega
    · exact fun used => both _ ((mem_predecessors ..).mpr (Or.inl ⟨used,rfl⟩))
    · exact fun used => both _ ((mem_predecessors ..).mpr (Or.inr (Or.inl ⟨used,rfl⟩)))
    · exact fun used => both _ ((mem_predecessors ..).mpr (Or.inr (Or.inr ⟨used,rfl⟩)))

/-- A local invariant on all states admitted by the forward tables can
certify an empty dependency set even when the whole cell still varies. -/
theorem empty_of_invariant (R : Rule S) (read : S → Bool) (P : S → Prop)
    (closed : ∀ l c r, P l → P c → P r → P (R l c r))
    (constant : ∀ a b, P a → P b → read a=read b) (d : ℕ) (ranges : ℤ → Finset S)
    (initial : ∀ i, Inside d i → ∀ a∈ranges i, P a) : (build R read d ranges).needed=∅ := by
  induction d generalizing ranges with
  | zero =>
    have fixed := initial 0 (by norm_num [Inside])
    have quiet : varies (ranges 0) read=false := decide_eq_false (by
      rintro ⟨a,ha,b,hb,ne⟩
      exact ne (constant a b (fixed a ha) (fixed b hb)))
    simp [build,quiet]
  | succ d ih =>
    let nextRow := row d (table d (next R ranges))
    have safe (i : ℤ) (hi : Inside d i) (a : S) (ha : a∈nextRow i) : P a := by
      rw [show nextRow i=next R ranges i from row_table _ hi] at ha
      obtain ⟨⟨l,c,r⟩,mem,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hl,hc,hr⟩ := (by simpa using mem : l∈ranges (i-1) ∧ c∈ranges i ∧ r∈ranges (i+1))
      apply closed l c r
      · apply initial _ _ _ hl; unfold Inside at *; omega
      · apply initial _ _ _ hc; unfold Inside at *; omega
      · apply initial _ _ _ hr; unfold Inside at *; omega
    change (build R read d nextRow).needed.biUnion _=∅
    simp [ih nextRow safe]

end PhysicalPnp.HistoryBoundaryDepend
