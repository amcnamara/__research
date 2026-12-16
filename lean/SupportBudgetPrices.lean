import SupportBudgetSplit
import SupportBudgetTables

namespace CompactFusion.Budget.Net

open ProofTree

variable {n : ℕ}

def Shows (C : Net n) (X Y J : Word n → Prop) (g : C.I) :=
  ∀ x, X x ∨ Y x → (C.G.val g x ↔ J x)

/-- Requiring the absence of supported proofs just on S. -/
def Pair (C : Net n) (X Y J S : Word n → Prop) (f q : C.I) :=
  C.Reject Y f ∧ C.Reject S q ∧
    ∀ x, X x ∨ Y x → (C.G.val f x ∨ C.G.val q x ↔ J x)

def Joint (C : Net n) (X Y J : Word n → Prop) (f q : C.I) :=
  ∀ x, X x ∨ Y x → (C.G.val f x ↔ X x) ∧ (C.G.val q x ↔ J x ∧ ¬ X x)

variable {C : Net n} {X Y J S : Word n → Prop} {f q g : C.I}

/-- This direction adds exactly one fresh name, even for shared outputs. -/
theorem Pair.close (p : C.Pair X Y J S f q) :
    ∃ (D : Net n) (i : D.I), D.Shows X Y J i ∧ D.Blocks S Y i ∧
      D.ands = C.ands ∧ D.ors = C.ors + 1 ∧
      D.G.depth i = max (C.G.depth f) (C.G.depth q) + 1 := by
  let op := Node.join f q
  let D := C.extend op
  have e := C.copy_extend op
  have top : D.G.node none = .join (some f) (some q) := rfl
  refine ⟨D,none,p.2.2,?_,?_,?_,rfl⟩
  · intro x hx v
    rcases (choice top).mp ((D.supported_iff _ _ _).mp v) with l|r
    · obtain ⟨y,hy,t⟩ := ((e.live _ _ f).mp l).kept
      exact p.1 y hy t
    · exact p.2.1 x hx ((e.live _ _ q).mp r).value
  · exact C.extend_ands op
  · exact C.extend_ors op

theorem Shows.openPair (w : C.Shows X Y J g) (block : C.Blocks S Y g)
    (cover : ∀ x, X x → J x) (wrong : ∃ y, Y y ∧ J y)
    (sub : ∀ x, S x → X x) (pick : ∃ x, S x) :
    ∃ (E : Net n) (u v : E.I), E.Pair X Y J S u v ∧
      E.ands = C.ands ∧ E.ors + 1 ≤ C.ors ∧
      E.G.depth u ≤ C.G.depth g ∧ E.G.depth v ≤ C.G.depth g := by
  obtain ⟨y,hy,wj⟩ := wrong
  obtain ⟨E,u,v,p⟩ := C.pointwise Y g ⟨y,hy,(w y (.inr hy)).mpr wj⟩
  obtain ⟨x,hx⟩ := pick
  have t := sub x hx
  have d := p.saves ((w x (.inl t)).mpr (cover x t)) (block x hx)
  refine ⟨E,u,v,⟨p.reject,?_,?_⟩,p.andCount,d,p.first,p.second⟩
  · exact fun z hz hit => block z hz ((p.support _).mp hit)
  · intro z hz
    rw [← w z hz]
    constructor
    · rintro (on|on)
      · exact (w z hz).mpr (cover z (hz.resolve_right (fun b => p.reject z b on)))
      · exact ((C.supported_iff _ _ _).mp ((p.support _).mp on)).value
    · intro on
      by_cases u' : C.Supported Y g z
      · exact .inr ((p.support _).mpr u')
      · exact .inl (p.lost z on u')

theorem budgets (cover : ∀ x, X x → J x) (wrong : ∃ y, Y y ∧ J y)
    (sub : ∀ x, S x → X x) (pick : ∃ x, S x) (a o : ℕ) :
    (∃ (D : Net n) (i : D.I), D.Shows X Y J i ∧ D.Blocks S Y i ∧
      D.ands ≤ a ∧ D.ors ≤ o) ↔
    (∃ (E : Net n) (u v : E.I), E.Pair X Y J S u v ∧ E.ands ≤ a ∧ E.ors + 1 ≤ o) := by
  constructor
  · rintro ⟨D,i,w,b,t,s⟩
    obtain ⟨E,u,v,p,h,m,_⟩ := w.openPair b cover wrong sub pick
    exact ⟨E,u,v,p,h.le.trans t,m.trans s⟩
  · rintro ⟨E,u,v,p,h,m⟩
    obtain ⟨D,i,w,b,t,s,_⟩ := p.close
    exact ⟨D,i,w,b,t.le.trans h,s.le.trans m⟩

theorem full (apart : ∀ x, X x → ¬Y x) (cover : ∀ x, X x → J x) :
    C.Pair X Y J X f q ↔ C.Joint X Y J f q := by
  constructor
  · rintro ⟨r,s,v⟩ x h
    have t := v x h
    rcases h with pos|neg
    · have e := (t.mpr (cover x pos)).resolve_right (s x pos)
      simp [e,pos,s x pos]
    · have nx : ¬ X x := fun x' => apart x x' neg
      simp only [r x neg,false_or] at t
      simp [nx,r x neg,t]
  · intro h
    constructor
    · exact fun x neg on => apart x ((h x (.inr neg)).1.mp on) neg
    constructor
    · exact fun x pos on => ((h x (.inl pos)).2.mp on).2 pos
    · intro x hx
      rw [(h x hx).1,(h x hx).2]
      exact ⟨fun p => p.elim (cover x) And.left,fun v =>
        or_iff_not_imp_left.mpr (fun t => ⟨v,t⟩)⟩

def wrongSizes (X Y J S : Word n → Prop) : Set ℕ :=
  {k | ∃ (D : Net n) (i : D.I), D.Shows X Y J i ∧ D.Blocks S Y i ∧ D.size = k}

def pairSizes (X Y J S : Word n → Prop) : Set ℕ :=
  {k | ∃ (D : Net n) (u v : D.I), D.Pair X Y J S u v ∧ D.size = k}

def jointSizes (X Y J : Word n → Prop) : Set ℕ :=
  {k | ∃ (D : Net n) (u v : D.I), D.Joint X Y J u v ∧ D.size = k}

theorem full_sizes (apart : ∀ x, X x → ¬Y x) (cover : ∀ x, X x → J x) :
    pairSizes X Y J X = jointSizes X Y J := by
  ext k
  simp only [pairSizes,jointSizes,Set.mem_setOf_eq,full apart cover]

theorem partial_exact (apart : ∀ x, X x → ¬ Y x)
    (cover : ∀ x, X x → J x) (wrong : ∃ y, Y y ∧ J y)
    (sub : ∀ x, S x → X x) (pick : ∃ x, S x) :
    ∃ k, IsLeast (pairSizes X Y J S) k ∧ IsLeast (wrongSizes X Y J S) (k+1) := by
  have existsPair : (pairSizes X Y J S).Nonempty := by
    obtain ⟨D,u,v,z⟩ := two_tables X (fun x => J x ∧ ¬ X x)
    have p := (full (C := D) (f := u) (q := v) apart cover).mpr (fun x _ => z x)
    exact ⟨D.size,D,u,v,⟨p.1,fun x h => p.2.1 x (sub x h),p.2.2⟩,rfl⟩
  let k := sInf (pairSizes X Y J S)
  have minP : IsLeast (pairSizes X Y J S) k :=
    ⟨Nat.sInf_mem existsPair,fun _ h => Nat.sInf_le h⟩
  refine ⟨k,minP,?_,?_⟩
  · obtain ⟨E,u,v,p,tk⟩ := minP.1
    obtain ⟨D,i,w,b,t,s,_⟩ := p.close
    refine ⟨D,i,w,b,?_⟩
    rw [← tk,size,size,t,s,add_assoc]
  · rintro m ⟨D,i,w,b,hm⟩
    obtain ⟨E,u,v,p,h,m',_⟩ := w.openPair b cover wrong sub pick
    have low : k ≤ E.size := minP.2 ⟨E,u,v,p,rfl⟩
    rw [← hm]
    unfold size at low ⊢
    omega

/-- Exact shared two-output price on a partial Boolean cube. Neither
minimum is defined by defaulting an unattained cost to zero. -/
theorem fixed_exact (X Y J : Word n → Prop)
    (xn : ∃ x, X x) (apart : ∀ x, X x → ¬Y x)
    (cover : ∀ x, X x → J x) (wrong : ∃ y, Y y ∧ J y) :
    ∃ k, IsLeast (jointSizes X Y J) k ∧ IsLeast (wrongSizes X Y J X) (k+1) := by
  rw [← full_sizes apart cover]
  exact partial_exact apart cover wrong (fun _ h => h) xn

#print axioms budgets
#print axioms partial_exact
#print axioms fixed_exact

end CompactFusion.Budget.Net
