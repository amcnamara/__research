import SupportBudgetTables

/-!
Build the two balanced parts of the depth test. The supply explicitly
requires zero-delay wires, since a wire with a literal's truth table could
already have consumed a level.
-/

namespace CompactFusion.Budget.Net

open ProofTree Finset

variable {n : ℕ}

def Free (C : Net n) :=
  ∀ j : Fin n, ∃ i, C.G.depth i = 0 ∧ ∀ x, C.G.val i x ↔ x j = true

theorem Copy.free {C D : Net n} {r : C.I → D.I} (e : Copy C D r) (h : C.Free) :
    D.Free := by
  intro j
  obtain ⟨i,d,v⟩ := h j
  exact ⟨r i,(e.depth i).trans d,fun x => (e.val i x).trans (v x)⟩

theorem pins_free : (pins n).Free := fun j => ⟨(some j,true),rfl,fun _ => .rfl⟩

/-- A construction on top of any network equipped with all free variables.
S records where supported proofs already have to fail. -/
def Build (N S V : Word n → Prop) (s d : ℕ) :=
  ∀ (C : Net n), C.Free → ∃ (D : Net n) (e : C.I → D.I) (g : D.I), Copy C D e ∧
    D.size = C.size + s ∧ D.G.depth g ≤ d ∧ (∀ x, D.G.val g x ↔ V x) ∧
    ∀ x, S x → ¬ Live D.G N g x

variable {N S V W : Word n → Prop} {s d r h : ℕ}

theorem literal (j : Fin n)
    (safe : ∀ x, S x → x j = true → ∀ y, N y → y j = false) :
    Build N S (fun x => x j = true) 0 0 := by
  intro C f
  obtain ⟨i,d',t⟩ := f j
  refine ⟨C,id,i,C.self_copy,rfl,d'.le,t,?_⟩
  intro x a l
  obtain ⟨y,b,g⟩ := l.kept
  exact Bool.false_ne_true ((safe x a ((t _).mp l.value) y b).symm.trans ((t _).mp g))

theorem Build.join (l : Build N S V s d) (p : Build N S W r h) :
    Build N S (fun x => V x ∨ W x) (s + r + 1) (max d h + 1) := by
  intro C ready
  obtain ⟨D,e,i,u,a,di,t,k⟩ := l C ready
  obtain ⟨E,b,j,v,c,dj,w,m⟩ := p D (u.free ready)
  let op := Node.join (b i) j
  let q := E.copy_extend op
  refine ⟨E.extend op,some ∘ b ∘ e,none,(u.trans v).trans q,?_,?_,?_,?_⟩
  · unfold size at *
    rw [extend_ands,extend_ors]
    have z : charge false op = 0 := rfl
    have y : charge true op = 1 := rfl
    omega
  · change max (E.G.depth (b i)) (E.G.depth j) + 1 ≤ _
    rw [v.depth]
    omega
  · exact fun x => or_congr ((v.val i x).trans (t x)) (w x)
  · intro x on proof
    have top : (E.extend op).G.node none = .join (some (b i)) (some j) := rfl
    rcases (choice top).mp proof with left|right
    · exact k x on ((v.live N x i).mp ((q.live N x (b i)).mp left))
    · exact m x on ((q.live N x j).mp right)

theorem Build.meet (l : Build N (fun _ => False) V s d) (p : Build N S W r h) :
    Build N S (fun x => V x ∧ W x) (s + r + 1) (max d h + 1) := by
  intro C ready
  obtain ⟨D,e,i,u,a,di,t,_⟩ := l C ready
  obtain ⟨E,b,j,v,c,dj,w,m⟩ := p D (u.free ready)
  let op := Node.meet (b i) j
  let q := E.copy_extend op
  refine ⟨E.extend op,some ∘ b ∘ e,none,(u.trans v).trans q,?_,?_,?_,?_⟩
  · unfold size at *
    rw [extend_ands,extend_ors]
    have z : charge false op = 1 := rfl
    have y : charge true op = 0 := rfl
    omega
  · change max (E.G.depth (b i)) (E.G.depth j) + 1 ≤ _
    rw [v.depth]
    omega
  · exact fun x => and_congr ((v.val i x).trans (t x)) (w x)
  · intro x on proof
    have top : (E.extend op).G.node none = .meet (some (b i)) (some j) := rfl
    exact m x on ((q.live N x j).mp ((live_and top).mp proof).2.2)

theorem Build.congr (l : Build N S V s d) (v : ∀ x, V x ↔ W x) :
    Build N S W s d := by
  intro C f
  obtain ⟨D,e,i,g,b,dt,t,u⟩ := l C f
  exact ⟨D,e,i,g,b,dt,fun x => (t x).trans (v x),u⟩

theorem Build.finish (l : Build N S V s d) :
    ∃ (C : Net n) (g : C.I), C.size = s ∧ C.G.depth g ≤ d ∧
      (∀ x, C.G.val g x ↔ V x) ∧ C.Blocks S N g := by
  obtain ⟨C,_,g,_,size',d',t,m⟩ := l (pins n) pins_free
  have z : (pins n).size = 0 := by simp [size,ands,ors,pins,charge]
  rw [z,zero_add] at size'
  exact ⟨C,g,size',d',t,fun x p h => m x p ((C.supported_iff _ _ _).mp h)⟩

private theorem halves {A : Finset (Fin n)} (card : A.card = 2^(d+1)) :
    ∃ L R : Finset (Fin n), L ∪ R = A ∧ L.card = 2^d ∧ R.card = 2^d := by
  rw [pow_succ] at card
  obtain ⟨L,s,e⟩ := exists_subset_card_eq (show 2^d ≤ A.card by omega)
  have t := card_sdiff_add_card_eq_card s
  exact ⟨L,A \ L,union_sdiff_of_subset s,e,by omega⟩

theorem balanced_or (A : Finset (Fin n)) (d : ℕ) (card : A.card = 2^d)
    (safe : ∀ j ∈ A, ∀ x, S x → x j = true → ∀ y, N y → y j = false) :
    Build N S (fun x => ∃ j ∈ A, x j = true) (2^d-1) d := by
  induction d generalizing A with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp card
    exact (literal i (safe _ (mem_singleton_self _))).congr (fun _ => by simp)
  | succ d ih =>
    obtain ⟨L,R,rfl,l,r'⟩ := halves card
    have x := ih L l (fun j hj => safe j (mem_union_left _ hj))
    have y := ih R r' (fun j hj => safe j (mem_union_right _ hj))
    have out := x.join y
    have pos : 0 < 2^d := Nat.pow_pos (by decide)
    rw [max_self,show 2^d-1+(2^d-1)+1 = 2^(d+1)-1 by rw [pow_succ]; omega] at out
    apply out.congr
    intro w
    simp only [mem_union]
    constructor
    · rintro (⟨i,h,t⟩|⟨i,h,t⟩)
      · exact ⟨i,.inl h,t⟩
      · exact ⟨i,.inr h,t⟩
    · rintro ⟨i,h,t⟩
      exact h.elim (fun u => .inl ⟨i,u,t⟩) (fun u => .inr ⟨i,u,t⟩)

theorem balanced_and (N : Word n → Prop) (A : Finset (Fin n)) (d : ℕ)
    (card : A.card = 2^d) :
    Build N (fun _ => False) (fun x => ∀ j ∈ A, x j = true) (2^d-1) d := by
  induction d generalizing A with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp card
    exact (literal i (fun _ no => no.elim)).congr (fun _ => by simp)
  | succ d ih =>
    obtain ⟨L,R,rfl,l,r'⟩ := halves card
    have out := (ih L l).meet (ih R r')
    have pos : 0 < 2^d := Nat.pow_pos (by decide)
    rw [max_self,show 2^d-1+(2^d-1)+1 = 2^(d+1)-1 by rw [pow_succ]; omega] at out
    apply out.congr
    intro w
    exact ⟨fun ⟨u,v⟩ j h => (mem_union.mp h).elim (u j) (v j),
      fun t => ⟨fun j h => t j (mem_union_left _ h),fun j h => t j (mem_union_right _ h)⟩⟩

#print axioms balanced_or
#print axioms balanced_and

end CompactFusion.Budget.Net
