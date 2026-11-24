import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! Every balanced partition of a square grid has many pairwise nonadjacent
crossing edges. If enough rows are mixed, choose rows of one parity. Otherwise
there are a full row and an empty row, and every column is mixed. This is
the induced-matching mechanism used for graph-CNF order lower bounds; see
Igor Razgon, *Classification of OBDD size for monotone 2-CNFs* (2021),
https://arxiv.org/abs/2103.09115. -/
namespace PhysicalPnp.GridWitnessOrder

abbrev Site (k : ℕ) := Fin k × Fin k

def Next (a b : Fin k) : Prop := a.val+1=b.val ∨ b.val+1=a.val

def Adj (p q : Site k) : Prop := (p.1=q.1 ∧ Next p.2 q.2) ∨ (p.2=q.2 ∧ Next p.1 q.1)

instance (a b : Fin k) : Decidable (Next a b) := inferInstanceAs (Decidable (_ ∨ _))
instance (p q : Site k) : Decidable (Adj p q) := inferInstanceAs (Decidable (_ ∨ _))

theorem next_symm {a b : Fin k} (h : Next a b) : Next b a := h.symm
theorem adj_symm {p q : Site k} (h : Adj p q) : Adj q p :=
  h.elim (fun h=>Or.inl ⟨h.1.symm,next_symm h.2⟩) (fun h=>Or.inr ⟨h.1.symm,next_symm h.2⟩)

@[simp] theorem adj_irrefl (p : Site k) : ¬Adj p p := by simp [Adj,Next]
@[simp] theorem adj_swap (p q : Site k) : Adj p.swap q.swap ↔ Adj p q := by simp [Adj,or_comm]

structure Crossing {k : ℕ} (s : Finset (Site k)) (d : ℕ) where
  port : Fin d → Bool → Site k
  inside : ∀i,port i false∈s
  outside : ∀i,port i true∉s
  edge : ∀i,Adj (port i false) (port i true)
  separate : ∀i j,i≠j → ∀a b,port i a≠port j b ∧ ¬Adj (port i a) (port j b)

def mixed (s : Finset (Site k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i=>(∃a,(i,a)∈s) ∧ ∃b,(i,b)∉s)

@[simp] theorem mem_mixed (s : Finset (Site k)) (i : Fin k) :
    i∈mixed s ↔ (∃a,(i,a)∈s) ∧ ∃b,(i,b)∉s := by simp [mixed]

private theorem boundary {f : Fin k→Bool} {a b : Fin k} (diff : f a≠f b) :
    ∃ u v, Next u v ∧ f u≠f v := by
  by_contra! flat
  cases k with
  | zero=>exact Fin.elim0 a
  | succ k=>
    have same (i : Fin (k+1)) : f i=f 0 :=
      Fin.induction rfl (fun j ih=>(flat j.castSucc j.succ (Or.inl rfl)).symm.trans ih) i
    exact diff ((same a).trans (same b).symm)

private theorem row_cross {s : Finset (Site k)} (r : Fin k) (hr : r∈mixed s) :
    ∃a b,Next a b ∧ (r,a)∈s ∧ (r,b)∉s := by
  obtain ⟨⟨x,hx⟩,y,hy⟩:=(mem_mixed _ _).mp hr
  let f (c : Fin k) := decide ((r,c)∈s)
  have diff : f x≠f y := by simp [f,hx,hy]
  obtain ⟨u,v,ne,step⟩:=boundary diff
  by_cases inU : (r,u)∈s
  · exact ⟨u,v,ne,inU,fun h=>step (by simp [f,inU,h])⟩
  · refine ⟨v,u,next_symm ne,?_,inU⟩
    by_contra out
    exact step (by simp [f,inU,out])

private theorem classes (a : Finset (Fin k)) (h : 2*d≤a.card) :
    ∃p : Finset (Fin k), d≤p.card ∧ p⊆a ∧ ∀ i∈p,∀ j∈p,i.val%2=j.val%2 := by
  let even (i : Fin k) := i.val%2=0
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s:=a) even
  by_cases plenty : d≤(a.filter even).card
  · refine ⟨a.filter even,plenty,Finset.filter_subset ..,?_⟩
    exact fun _ hi _ hj=>(Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  · refine ⟨a.filter (fun i=>¬even i),by omega,Finset.filter_subset ..,?_⟩
    intro i hi j hj
    have ni : i.val%2≠0 := (Finset.mem_filter.mp hi).2
    have nj : j.val%2≠0 := (Finset.mem_filter.mp hj).2
    omega

theorem crossing_rows (s : Finset (Site k)) (h : 2*d≤(mixed s).card) : Nonempty (Crossing s d) := by
  obtain ⟨rs,size,sub,parity⟩:=classes (mixed s) h
  let row:=rs.orderEmbOfCardLe size
  have mem (i : Fin d) : row i∈rs := rs.orderEmbOfCardLe_mem size i
  choose yes no edge inside outside using fun i=>row_cross (row i) (sub (mem i))
  let p (i : Fin d) (b : Bool) : Site k := (row i,if b then no i else yes i)
  refine ⟨⟨p,inside,outside,fun i=>Or.inl ⟨rfl,edge i⟩,?_⟩⟩
  intro i j neq a b
  have distinct : row i≠row j := fun e=>neq (row.injective e)
  have same := parity _ (mem i) _ (mem j)
  have apart : ¬Next (row i) (row j) := by unfold Next; omega
  exact ⟨fun eq=>distinct (congrArg Prod.fst eq),fun eq=>eq.elim (fun e=>distinct e.1) (fun e=>apart e.2)⟩

def transpose (s : Finset (Site k)) : Finset (Site k) := s.map (Equiv.prodComm _ _).toEmbedding

@[simp] theorem mem_transpose (s : Finset (Site k)) (p : Site k) : p∈transpose s ↔ p.swap∈s := by
  simp [transpose,Finset.mem_map_equiv]

private def unswap {s : Finset (Site k)} (w : Crossing (transpose s) d) : Crossing s d where
  port i b := (w.port i b).swap
  inside i := (mem_transpose ..).mp (w.inside i)
  outside i h := w.outside i ((mem_transpose ..).mpr h)
  edge i := (adj_swap ..).mpr (w.edge i)
  separate i j h a b := ⟨fun eq=>(w.separate i j h a b).1 (Prod.swap_injective eq),
    fun eq=>(w.separate i j h a b).2 ((adj_swap ..).mp eq)⟩

private theorem uniform_row {s : Finset (Site k)} (hk : 0<k) (few : (mixed s).card<2*d)
    (size : 2*d*k≤s.card) : ∃r,∀j,(r,j)∈s := by
  by_contra! no
  have subset : s⊆mixed s ×ˢ Finset.univ := by
    rintro ⟨r,c⟩ h
    exact Finset.mem_product.mpr ⟨(mem_mixed ..).mpr ⟨⟨c,h⟩,no r⟩,Finset.mem_univ _⟩
  have bound:=Finset.card_le_card subset
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at bound
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right few hk)) (size.trans bound)

private theorem mixed_compl (s : Finset (Site k)) : mixed sᶜ=mixed s := by
  ext i
  simp only [mem_mixed,Finset.mem_compl,not_not,and_comm]

/-- The sparsity statement also applies to unbalanced cuts when the displayed
two size inequalities hold. Both sides of every chosen edge remain in the grid. -/
theorem crossing_of_sizes (s : Finset (Site k)) (fit : 2*d≤k) (left : 2*d*k≤s.card)
    (right : 2*d*k≤sᶜ.card) : Nonempty (Crossing s d) := by
  by_cases many : 2*d≤(mixed s).card
  · exact crossing_rows s many
  · have few:=Nat.lt_of_not_ge many
    have hk : 0<k := by omega
    obtain ⟨r,full⟩:=uniform_row hk few left
    obtain ⟨t,empty⟩:=uniform_row hk (s:=sᶜ) (mixed_compl s ▸ few) right
    have all : mixed (transpose s)=Finset.univ := Finset.eq_univ_of_forall (fun c=>
      (mem_mixed ..).mpr ⟨⟨r,(mem_transpose ..).mpr (full c)⟩,
        ⟨t,fun h=>(Finset.mem_compl.mp (empty c)) ((mem_transpose ..).mp h)⟩⟩)
    exact (crossing_rows (transpose s) (by simpa [all] using fit)).map unswap

theorem balanced (s : Finset (Site k)) (half : s.card=k*k/2) : Nonempty (Crossing s (k/4)) := by
  have amount : 2*(k/4)*k≤k*k/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    calc
      2*(k/4)*k*2 = (4*(k/4))*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right _ (by omega)
  have other : sᶜ.card=k*k-k*k/2 := by simp [Finset.card_compl,Site,half]
  apply crossing_of_sizes s (by omega) (half ▸ amount)
  omega

/-- The first half of any bijective order, including empty and odd boards. -/
def midpoint (order : Fin (k*k) ≃ Site k) : Finset (Site k) :=
  Finset.univ.map ((Fin.castLEEmb (Nat.div_le_self (k*k) 2)).trans order.toEmbedding)

theorem midpoint_card (order : Fin (k*k) ≃ Site k) : (midpoint order).card=k*k/2 := by simp [midpoint]

end PhysicalPnp.GridWitnessOrder
