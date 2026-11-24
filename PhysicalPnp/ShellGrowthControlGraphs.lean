import PhysicalPnp.ShellGrowthControl

namespace PhysicalPnp.ShellGrowthControl

/-- Complete binary tree; each of its two child subtrees has the preceding height. -/
def Node : ℕ→Type
  | 0=>Fin 1
  | h+1=>Option (Bool × Node h)

def size : ℕ→ℕ
  | 0=>1
  | h+1=>2*size h+1

theorem size_pos (h : ℕ) : 0<size h := by cases h <;> simp [size]

theorem size_power (h : ℕ) : size h+1=2^(h+1) := by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [size,pow_succ,←ih]; omega

def number : (h : ℕ)→Node h ≃ Fin (size h)
  | 0=>Equiv.refl _
  | h+1=>((finTwoEquiv.symm.prodCongr (number h)).trans finProdFinEquiv).optionCongr |>.trans (finSuccEquiv _).symm

instance (h : ℕ) : Fintype (Node h) := Fintype.ofEquiv (Fin (size h)) (number h).symm

theorem node_count (h : ℕ) : Fintype.card (Node h)=size h := by simp [Fintype.card_congr (number h)]

def root : (h : ℕ) → Node h
  | 0=>(0:Fin 1)
  | _+1=>none

def depth : (h : ℕ) → Node h → ℕ
  | 0,_=>0
  | _+1,none=>0
  | h+1,some (_,p)=>depth h p+1

def children : (h : ℕ) → Node h → List (Node h)
  | 0,_=>[]
  | h+1,none=>[some (false,root h),some (true,root h)]
  | h+1,some (b,p)=>(children h p).map (fun q=>some (b,q))

def far : (h : ℕ) → Node h
  | 0=>(0:Fin 1)
  | h+1=>some (false,far h)

theorem depth_root (h : ℕ) : depth h (root h)=0 := by cases h <;> rfl

theorem depth_zero (h : ℕ) (p : Node h) (zero : depth h p=0) : p=root h := by
  cases h with
  | zero=>exact @Subsingleton.elim (Fin 1) _ p _
  | succ h=>cases p with
    | none=>rfl
    | some p=>simp [depth] at zero

theorem depth_cap (h : ℕ) (p : Node h) : depth h p ≤ h := by
  induction h with
  | zero=>rfl
  | succ h ih=>cases p with
    | none=>simp [depth]
    | some p=>exact Nat.succ_le_succ (ih p.2)

theorem depth_far (h : ℕ) : depth h (far h)=h := by induction h <;> simp_all [depth,far]

theorem tree_rise (h : ℕ) (u v : Node h) (edge : v∈children h u) : depth h v=depth h u+1 := by
  induction h with
  | zero=>simp [children] at edge
  | succ h ih=>cases u with
    | none=>
      simp only [children,List.mem_cons,List.not_mem_nil,or_false] at edge
      rcases edge with rfl|rfl <;> simp [depth,depth_root]
    | some u=>
      obtain ⟨s,mem,rfl⟩:=List.mem_map.mp edge
      exact congrArg (·+1) (ih u.2 s mem)

theorem tree_parent (h : ℕ) (v : Node h) (ne : v≠root h) : ∃u,v∈children h u := by
  classical
  induction h with
  | zero=>exact (ne (@Subsingleton.elim (Fin 1) _ v _)).elim
  | succ h ih=>cases v with
    | none=>exact (ne rfl).elim
    | some v=>
      obtain ⟨b,s⟩:=v
      by_cases e:s=root h
      · refine ⟨none,?_⟩
        cases b <;> simp [children,e]
      · obtain ⟨p,down⟩:=ih s e
        exact ⟨some (b,p),List.mem_map.mpr ⟨s,down,rfl⟩⟩

theorem fanout (h : ℕ) (v : Node h) : (children h v).length ≤ 2 := by
  induction h with
  | zero=>simp [children]
  | succ h ih=>cases v with
    | none=>simp [children]
    | some p=>simpa [children] using ih p.2

def tree (h : ℕ) : Rooted (Node h) :=
  ⟨root h,children h,depth h,depth_root h,depth_zero h,tree_rise h,tree_parent h⟩

/-- The same ordered record can be put directly onto either network. -/
theorem any_reindex (e : V ≃ W) [Fintype V] [Fintype W] (x : W→Bool) :
    anyBit (x∘e)=anyBit x := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyBit,decide_eq_true_eq,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩=>⟨e i,h⟩,fun ⟨i,h⟩=>⟨e.symm i,by simpa using h⟩⟩

theorem tree_time (h t : ℕ) :
    (∃ C : Controller (tree h) Bool, ∀ x : Fin (size h)→Bool,
      C.output (x∘number h) t=anyBit x) ↔ h ≤ t := by
  constructor
  · rintro ⟨C,correct⟩
    have general (x : Node h→Bool) : C.output x t=anyBit x := by
      have c:=correct (x∘(number h).symm)
      simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,
        any_reindex] using c
    simpa [tree,depth_far] using necessary C t general (far h)
  · intro cap
    refine ⟨flood (tree h),fun x=>?_⟩
    rw [sufficient (tree h) t (fun v=>(depth_cap h v).trans cap),any_reindex]

theorem tree_lower {h : ℕ} (C : Controller (tree h) Q) (t : ℕ)
    (correct : ∀ x : Node h→Bool,C.output x t=anyBit x) : h ≤ t := by
  simpa [tree,depth_far] using necessary C t correct (far h)

private def leftChildren (r u : Fin n) : List (Fin n) :=
  if h:u.val ≤ r.val ∧ 0<u.val then [⟨u.val-1,by have :=u.isLt; omega⟩] else []

private def rightChildren (r u : Fin n) : List (Fin n) :=
  if h:r.val ≤ u.val ∧ u.val+1<n then [⟨u.val+1,h.2⟩] else []

def pathChildren (r u : Fin n) := leftChildren r u ++ rightChildren r u

theorem path_bond (r u v : Fin n) : v∈pathChildren r u ↔
    (u.val ≤ r.val ∧ v.val+1=u.val) ∨ (r.val ≤ u.val ∧ u.val+1=v.val) := by
  classical
  simp only [pathChildren,List.mem_append]
  apply or_congr
  · unfold leftChildren
    split
    · rename_i h
      simp only [List.mem_singleton,Fin.ext_iff]; omega
    · rename_i h
      simp only [List.not_mem_nil,false_iff]; omega
  · unfold rightChildren
    split
    · rename_i h
      simp only [List.mem_singleton,Fin.ext_iff]; omega
    · rename_i h
      have less:=v.isLt
      simp only [List.not_mem_nil,false_iff]; omega

def line (r : Fin n) : Rooted (Fin n) where
  root:=r
  kids:=pathChildren r
  level v:=Nat.dist r.val v.val
  zero:=Nat.dist_self _
  only_zero v h:=Fin.ext (by unfold Nat.dist at h; omega)
  rise u v edge:=by obtain h|h:=(path_bond r u v).mp edge <;> unfold Nat.dist <;> omega
  incoming v ne:=by
    have diff : v.val≠r.val := fun eq=>ne (Fin.ext eq)
    by_cases left:v.val<r.val
    · let p : Fin n:=⟨v.val+1,by have :=r.isLt; omega⟩
      exact ⟨p,(path_bond r p v).mpr (Or.inl ⟨by dsimp [p]; omega,rfl⟩)⟩
    · let p : Fin n:=⟨v.val-1,by have :=v.isLt; omega⟩
      exact ⟨p,(path_bond r p v).mpr (Or.inr ⟨by dsimp [p]; omega,by dsimp [p]; omega⟩)⟩

def radius (r : Fin (k+1)) := max r.val (k-r.val)

theorem line_lower (r : Fin (k+1)) (C : Controller (line r) Q) (t : ℕ)
    (correct : ∀x,C.output x t=anyBit x) : radius r ≤ t := by
  have left:=necessary C t correct 0
  have right:=necessary C t correct (Fin.last k)
  change Nat.dist r.val 0 ≤ t at left
  change Nat.dist r.val k ≤ t at right
  have cap:=r.isLt
  unfold radius Nat.dist at *
  omega

theorem line_time (r : Fin (k+1)) (t : ℕ) :
    (∃ C : Controller (line r) Bool, ∀x,C.output x t=anyBit x) ↔ radius r ≤ t := by
  constructor
  · rintro ⟨C,ok⟩; exact line_lower r C t ok
  · intro enough
    refine ⟨flood (line r),sufficient _ t (fun v=>?_ )⟩
    change Nat.dist r.val v.val ≤ t
    have hv:=v.isLt
    unfold radius at enough
    unfold Nat.dist
    omega

theorem line_optimal_observer (k t : ℕ) :
    (∃r : Fin (k+1), ∃C : Controller (line r) Bool, ∀x,C.output x t=anyBit x) ↔ (k+1)/2 ≤ t := by
  constructor
  · rintro ⟨r,C,ok⟩
    have both:=line_lower r C t ok
    unfold radius at both
    omega
  · intro time
    let r : Fin (k+1):=⟨k/2,by omega⟩
    exact ⟨r,(line_time r t).mpr (by dsimp [radius,r]; omega)⟩

end PhysicalPnp.ShellGrowthControl
