import SafeFindBank

/-! Synchronous deletion of all low-degree vertices reaches exactly the
maximal induced subgraph of minimum degree greater than d. -/
namespace SafeFind

abbrev Graph := List Edge
abbrev Sites := List ℕ

def linked (g : Graph) (i j : ℕ) : Bool :=
  g.any fun e => sameEdge e (i,j) || sameEdge e (j,i)

def near (g : Graph) (a : Sites) (i : ℕ) :=
  a.filter (linked g i)

def peel (d : ℕ) (g : Graph) (a : Sites) :=
  a.filter fun i => decide (d < (near g a i).length)

def core (n d : ℕ) (g : Graph) := (peel d g)^[n] (List.range n)

def inside (a : Sites) (g : Graph) : Graph :=
  g.filter fun e => (a.any fun i => i == e.1) && (a.any fun i => i == e.2)

def eligible (n d : ℕ) (g : Graph) := inside (core n d g) g

def Dense (d : ℕ) (g : Graph) (a : Sites) := ∀ i ∈ a, d < (near g a i).length

def Admissible (n d : ℕ) (g : Graph) (e : Edge) :=
  e ∈ g ∧ ∃ a : Sites, a.Sublist (List.range n) ∧ Dense d g a ∧ e.1 ∈ a ∧ e.2 ∈ a

variable {n d k : ℕ} {g : Graph} {a b : Sites}

@[simp] theorem linked_iff (g : Graph) (i j : ℕ) :
    linked g i j = true ↔ (i,j) ∈ g ∨ (j,i) ∈ g := by
  simp only [linked,List.any_eq_true,Bool.or_eq_true,sameEdge_iff]
  constructor
  · rintro ⟨e,h,e'|e'⟩ <;> first | exact Or.inl (e' ▸ h) | exact Or.inr (e' ▸ h)
  · rintro (v|v)
    · exact ⟨_,v,.inl rfl⟩
    · exact ⟨_,v,.inr rfl⟩

@[simp] theorem inside_iff (e : Edge) :
    e ∈ inside a g ↔ e ∈ g ∧ e.1 ∈ a ∧ e.2 ∈ a := by
  simp [inside]

@[simp] theorem peel_iff (i : ℕ) :
    i ∈ peel d g a ↔ i ∈ a ∧ d < (near g a i).length := by simp [peel]

theorem core_sub (n d : ℕ) (g : Graph) : (core n d g).Sublist (List.range n) := by
  suffices ∀ k, ((peel d g)^[k] (List.range n)).Sublist (List.range n) from this n
  intro k
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (List.filter_sublist ..).trans ih

theorem dense_iff : peel d g a = a ↔ Dense d g a := by
  simp only [peel,List.filter_eq_self,decide_eq_true_eq,Dense]

theorem settles (d : ℕ) (g : Graph) (h : a.length ≤ k) :
    Dense d g ((peel d g)^[k] a) := by
  induction k generalizing a with
  | zero =>
    have : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,Dense]
  | succ k ih =>
    by_cases stops : peel d g a = a
    · rw [Function.iterate_fixed stops]
      exact dense_iff.mp stops
    rw [Function.iterate_succ_apply]
    apply ih
    have le : (peel d g a).length < a.length :=
      Nat.lt_of_not_le (fun z => stops ((List.filter_sublist ..).eq_of_length_le z))
    omega

theorem core_dense (n d : ℕ) (g : Graph) : Dense d g (core n d g) :=
  settles d g (List.length_range (n:=n)).le

theorem survives (sub : a.Sublist b) (dense : Dense d g a) :
    a.Sublist ((peel d g)^[k] b) := by
  induction k with
  | zero => exact sub
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let pass := fun i => decide (d < (near g ((peel d g)^[k] b) i).length)
    have ev : a.filter pass = a := List.filter_eq_self.mpr (by
      intro i hi
      exact decide_eq_true ((dense i hi).trans_le (ih.filter (linked g i)).length_le))
    exact ev ▸ ih.filter pass

theorem eligible_iff (n d : ℕ) (g : Graph) (e : Edge) :
    e ∈ eligible n d g ↔ Admissible n d g e := by
  unfold eligible
  rw [inside_iff]
  refine ⟨fun h => ⟨h.1,core n d g,core_sub ..,core_dense n d g,h.2⟩,?_⟩
  rintro ⟨h,a,ha,hd,x,y⟩
  have sub : a ⊆ core n d g := (survives ha hd).subset
  exact ⟨h,sub x,sub y⟩

theorem core_empty (z : eligible n d g = []) : core n d g = [] := by
  by_contra bad
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ bad
  have len := core_dense n d g i hi
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (near g (core n d g) i)
    (List.length_pos_iff.mp (by omega))
  obtain ⟨mem,edge⟩ := List.mem_filter.mp hj
  have absent (e : Edge) (hg : e ∈ g) (h1 : e.1 ∈ core n d g) (h2 : e.2 ∈ core n d g) :
      False := by
    have : e ∈ eligible n d g := (inside_iff e).mpr ⟨hg,h1,h2⟩
    simp [z] at this
  rcases (linked_iff ..).mp edge with h|h
  · exact absent (i,j) h hi mem
  · exact absent (j,i) h mem hi

#print axioms eligible_iff

end SafeFind
