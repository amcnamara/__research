import Mathlib.Data.Finset.Card

/- A binary projection and pairwise freedom of sites. Only calls after
   fixing constants and identifying equal and opposite names are used. -/
namespace ChoosingAmongFullSites
open Finset

abbrev Word (V : Type) := V → Bool
abbrev Family (V : Type) := Word V → Prop

variable {V : Type} {A : Family V}

def Sees (A : Family V) (i j : V) (a b : Bool) : Prop :=
  ∃ x, A x ∧ x i = a ∧ x j = b

def Full (A : Family V) (i j : V) : Prop := ∀ a b, Sees A i j a b

def Active (A : Family V) (i : V) : Prop := ∀ a, ∃ x, A x ∧ x i = a

def Free (A : Family V) (T : Finset V) : Prop :=
  (∀ i ∈ T, Active A i) ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Full A i j

def Binary (A : Family V) : Prop :=
  ∀ x : Word V, (∀ i j, Sees A i j (x i) (x j)) → A x

/-- No other representative is determined by one coordinate. -/
def Separate (A : Family V) : Prop :=
  ∀ i j, i ≠ j → ∃ x y, A x ∧ A y ∧ x i = y i ∧ x j ≠ y j

def Force (A : Family V) (T : Finset V) (j : V) (v : Bool) : Prop :=
  ∃ i ∈ T, ∃ a : Bool, ∀ x : Word V, A x → x i = a → x j = v

variable {T : Finset V}

theorem unique (free : Free A T) (diff : Separate A) {j : V} (out : j ∉ T)
    {v w : Bool} (p : Force A T j v) (q : Force A T j w) : v = w := by
  obtain ⟨i,u,a,h⟩ := p
  obtain ⟨k,t,b,g⟩ := q
  by_cases e : i=k
  · subst k
    by_cases f : a=b
    · subst b
      obtain ⟨x,H,U⟩ := free.1 i u a
      exact (h x H U).symm.trans (g x H U)
    obtain ⟨x,y,hx,hy,E,D⟩ := diff i j (fun e => out (e ▸ u))
    apply False.elim
    apply D
    by_cases s : y i=a
    · exact (h x hx (E.trans s)).trans (h y hy s).symm
    have z : y i=b := by cases a <;> cases b <;> cases ee : y i <;> simp_all
    exact (g x hx (E.trans z)).trans (g y hy z).symm
  obtain ⟨x,H,U,W⟩ := free.2 i u k t e a b
  exact (h x H U).symm.trans (g x H W)

lemma compatible (y : Word V) (respect : ∀ j, j ∉ T → ∀ b, Force A T j b → y j=b)
    {i j : V} (l : Force A T i (y i)) (r : j ∉ T) : Sees A i j (y i) (y j) := by
  obtain ⟨k,t,a,h⟩ := l
  by_contra miss
  have z : y j = !(y j) := by
    apply respect j r
    refine ⟨k,t,a,?_⟩
    intro x H X
    have ne : x j ≠ y j := fun eq => miss ⟨x,H,h x H X,eq⟩
    cases ex : x j <;> cases ey : y j <;> simp_all
  cases ey : y j <;> rw [ey] at z <;> contradiction

/-- The same exterior works simultaneously for all assignments of T. -/
theorem box (binary : Binary A) (diff : Separate A) (free : Free A T)
    {u : Word V} (ok : A u) :
    ∃ w : Word V, ∀ y : Word V, (∀ i, i ∉ T → y i = w i) → A y := by
  classical
  let w : Word V := fun i =>
    if Force A T i true then true else if Force A T i false then false else u i
  refine ⟨w,?_⟩
  intro y hy
  have respect (j : V) (out : j ∉ T) (b : Bool) (h : Force A T j b) : y j=b := by
    rw [hy j out]
    cases b with
    | true => simp [w,h]
    | false =>
      have d : ¬ Force A T j true := fun z => Bool.false_ne_true (unique free diff out h z)
      simp [w,h,d]
  have unchanged (i : V) (out : i ∉ T) (h : ¬ Force A T i (y i)) : y i = u i := by
    have n (b : Bool) : ¬ Force A T i b := by
      intro b'
      apply h
      rwa [respect i out b b']
    rw [hy i out]
    simp [w,n]
  apply binary
  intro i j
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · by_cases e : i=j
      · subst j
        obtain ⟨x,h,z⟩ := free.1 i hi (y i)
        exact ⟨x,h,z,z⟩
      exact free.2 i hi j hj e _ _
    exact compatible y respect ⟨i,hi,y i,fun _ _ e => e⟩ hj
  by_cases h : Force A T j (y j)
  · obtain ⟨x,H,E,F⟩ := compatible y respect h hi
    exact ⟨x,H,F,E⟩
  have hj : j ∉ T := fun h' => h ⟨j,h',y j,fun _ _ e => e⟩
  by_cases p : Force A T i (y i)
  · exact compatible y respect p hj
  exact ⟨u,ok,(unchanged i hi p).symm,(unchanged j hj h).symm⟩

variable [DecidableEq V]

def atValue (A : Family V) (i : V) (a : Bool) : Family V := fun x => A x ∧ x i = a

theorem both {i : V} (out : i ∉ T) (p : Free (atValue A i false) T)
    (q : Free (atValue A i true) T) (live : Active A i) : Free A (insert i T) := by
  have part (b : Bool) : Free (atValue A i b) T := by cases b <;> assumption
  have all (j : V) (mem : j ∈ T) (a b : Bool) : Sees A i j a b := by
    obtain ⟨x,⟨h,e⟩,f⟩ := (part a).1 j mem b
    exact ⟨x,h,e,f⟩
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|z
    · exact live
    intro a
    obtain ⟨x,h,_,f⟩ := all j z false a
    exact ⟨x,h,f⟩
  intro j hj k hk ne
  rcases mem_insert.mp hj with rfl|z
  · exact all k ((mem_insert.mp hk).resolve_left ne.symm)
  rcases mem_insert.mp hk with rfl|t
  · intro a b
    obtain ⟨x,h,e,f⟩ := all j z b a
    exact ⟨x,h,f,e⟩
  intro a b
  obtain ⟨x,h,e,f⟩ := p.2 j z k t ne a b
  exact ⟨x,h.1,e,f⟩

/-- No surviving collection of (t-1)-cliques is counted twice. -/
theorem disjoint {i : V} {d : ℕ} (live : Active A i)
    (small : ∀ U : Finset V, i ∈ U → #U=d+1 → ¬ Free A U)
    {L R : Finset (Finset V)}
    (l : ∀ T ∈ L, #T=d ∧ Free (atValue A i false) T)
    (r : ∀ T ∈ R, #T=d ∧ Free (atValue A i true) T) :
    Disjoint L R := by
  refine disjoint_left.mpr ?_
  intro T h g
  have u := (l T h).2
  have out : i ∉ T := by
    intro z
    obtain ⟨x,⟨_,e⟩,f⟩ := u.1 i z true
    exact Bool.false_ne_true (e.symm.trans f)
  exact small (insert i T) (mem_insert_self _ _)
    (by rw [card_insert_of_not_mem out, (l T h).1]) (both out u (r T g).2 live)

def closed (a b c d e f : Bool) :=
  (a || !d || !e) && (b || c || !f)

theorem ends (a b c d e f : Bool) (rise : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ f)
    (cover : closed a b c d e f = true) : a = f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all [closed] <;> exact (by decide : ¬ (true ≤ false)) rise

#print axioms box
#print axioms disjoint
#print axioms ends
end ChoosingAmongFullSites
