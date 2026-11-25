import PhysicalPnp.AnchoredGridDistance
import Mathlib.Order.Interval.Finset.Fin

/-! A long edge supplied by any tape order contains a large set of interior
positions that are mutually nonadjacent and avoid both endpoint neighborhoods. -/
namespace PhysicalPnp.AnchoredGrid

open GridWitnessOrder (Site Adj Next)

private def point (p : Site m) : ℤ×ℤ := ((p.1.val:ℤ),(p.2.val:ℤ))
private def directions (p : Site m) : Finset (ℤ×ℤ) :=
  {((point p).1,(point p).2+1), ((point p).1,(point p).2-1), ((point p).1+1,(point p).2), ((point p).1-1,(point p).2)}

private theorem point_injective : Function.Injective (@point m) := by
  intro p q h
  apply Prod.ext <;> apply Fin.ext
  · have e : (p.1.val:ℤ)=q.1.val:=congrArg Prod.fst h;exact_mod_cast e
  · have e : (p.2.val:ℤ)=q.2.val:=congrArg Prod.snd h;exact_mod_cast e

private theorem neighbor_direction {p q : Site m} (edge : Adj p q) : point q∈directions p := by
  simp only [directions,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,point]
  rcases edge with ⟨row,h|h⟩|⟨col,h|h⟩
  · exact Or.inl ⟨by rw [row],by exact_mod_cast h.symm⟩
  · exact Or.inr (Or.inl ⟨by rw [row],by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h.symm,by rw [col]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,by rw [col]⟩))

def neighbors (o : Order m) (p : Fin (m*m)) := Finset.univ.filter (fun i=>Adj (o p) (o i))

theorem degree (o : Order m) (p : Fin (m*m)) : (neighbors o p).card≤4 := by
  have h: (neighbors o p).card≤(directions (o p)).card:=
    Finset.card_le_card_of_injOn (fun i=>point (o i))
      (fun i hi=>neighbor_direction (Finset.mem_filter.mp hi).2) ((point_injective.comp o.injective).injOn)
  exact h.trans Finset.card_le_four

private def color (p : Site m) := (p.1.val+p.2.val)%2

private theorem color_ne {p q : Site m} (edge : Adj p q) : color p≠color q := by
  rcases edge with ⟨eq,h|h⟩|⟨eq,h|h⟩ <;> dsimp [color] <;> rw [eq] <;> omega

private def excluded (o : Order m) (i j : Fin (m*m)) := ((neighbors o i).erase j) ∪ ((neighbors o j).erase i)
private def safe (o : Order m) (i j : Fin (m*m)) := Finset.Ioo i j \ excluded o i j

/-- Retain the more frequent checkerboard color after deleting endpoint
neighbors. This is a public calculation from the given order and edge. -/
def freeSites (o : Order m) (i j : Fin (m*m)) :=
  let u:=safe o i j
  let even:=u.filter (fun q=>color (o q)=0)
  let odd:=u.filter (fun q=>color (o q)≠0)
  if odd.card≤even.card then even else odd

private theorem subset_safe (o : Order m) (i j : Fin (m*m)) : freeSites o i j⊆safe o i j := by
  dsimp only [freeSites];split <;> exact Finset.filter_subset ..

theorem inside (o : Order m) {i j k : Fin (m*m)} (h : k∈freeSites o i j) : i<k ∧ k<j :=
  Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (subset_safe o i j h)).1

theorem clear (o : Order m) {i j k : Fin (m*m)} (h : k∈freeSites o i j) :
    ¬Adj (o i) (o k) ∧ ¬Adj (o j) (o k) := by
  obtain ⟨lo,hi⟩:=inside o h
  have away: k∉excluded o i j:=(Finset.mem_sdiff.mp (subset_safe o i j h)).2
  constructor
  · intro edge;apply away;apply Finset.mem_union_left
    exact Finset.mem_erase.mpr ⟨hi.ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩
  · intro edge;apply away;apply Finset.mem_union_right
    exact Finset.mem_erase.mpr ⟨lo.ne',Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩

theorem separated (o : Order m) {i j a b : Fin (m*m)} (ha : a∈freeSites o i j) (hb : b∈freeSites o i j) :
    ¬Adj (o a) (o b) := by
  intro edge;apply color_ne edge
  dsimp only [freeSites] at ha hb
  split at ha <;> rename_i h <;> simp only [h,ite_true,ite_false] at hb
  · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  · have a':= (Finset.mem_filter.mp ha).2
    have b':= (Finset.mem_filter.mp hb).2
    dsimp [color] at *;omega

private theorem excluded_six (o : Order m) {i j : Fin (m*m)} (edge : Adj (o i) (o j)) :
    (excluded o i j).card≤6 := by
  have left:j∈neighbors o i:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩
  have right:i∈neighbors o j:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,GridWitnessOrder.adj_symm edge⟩
  have a:=Finset.card_erase_of_mem left
  have b:=Finset.card_erase_of_mem right
  have d₁:=degree o i;have d₂:=degree o j
  exact (Finset.card_union_le _ _).trans (by omega)

theorem space (o : Order m) {i j : Fin (m*m)} (edge : Adj (o i) (o j)) :
    j.val-i.val≤2*(freeSites o i j).card+7 := by
  let u:=safe o i j
  let ev:=u.filter (fun q=>color (o q)=0)
  let od:=u.filter (fun q=>color (o q)≠0)
  have counts : ev.card+od.card=u.card:=Finset.filter_card_add_filter_neg_card_eq_card (s:=u) (fun q=>color (o q)=0)
  have majority:u.card≤2*(freeSites o i j).card:=by
    change u.card≤2*(if od.card≤ev.card then ev else od).card
    split <;> omega
  have a:=Finset.card_sdiff_add_card (Finset.Ioo i j) (excluded o i j)
  have b: (Finset.Ioo i j).card≤(Finset.Ioo i j ∪ excluded o i j).card:=Finset.card_le_card Finset.subset_union_left
  have c:=excluded_six o edge
  rw [←a,Fin.card_Ioo] at b
  change j.val-i.val-1≤u.card+_ at b
  omega

structure Certificate (o : Order m) (d : ℕ) where
  left : Fin (m*m)
  right : Fin (m*m)
  lt : left<right
  edge : Adj (o left) (o right)
  gap : m+1≤2*(right.val-left.val)
  free : Finset (Fin (m*m))
  size : d≤free.card
  inside : ∀ i, i ∈ free → (left < i ∧ i < right)
  left_free : ∀i∈free,¬Adj (o left) (o i)
  right_free : ∀i∈free,¬Adj (o right) (o i)
  independent : ∀i∈free,∀j∈free,¬Adj (o i) (o j)

/-- At least d independent safe positions under every variable order,
once m ≥ 4d + 10. The two endpoint spins are adjacent in the grid. -/
theorem certificate (o : Order m) (hm : 2≤m) (size : 4*d+10≤m) : Nonempty (Certificate o d) := by
  obtain ⟨l,r,lt,edge,gap⟩:=long_edge o hm
  have free:=space o edge
  exact ⟨⟨l,r,lt,edge,gap,freeSites o l r,by omega,fun _ h=>inside o h,fun _ h=>(clear o h).1,
    fun _ h=>(clear o h).2,fun _ h _ k=>separated o h k⟩⟩

/-- A statement for every nondegenerate square, with the guaranteed number
read directly from its side length. -/
theorem by_side (o : Order m) (hm : 2≤m) : Nonempty (Certificate o ((m-10)/4)) := by
  by_cases small:m<10
  · obtain ⟨l,r,lt,edge,gap⟩:=long_edge o hm
    exact ⟨⟨l,r,lt,edge,gap,∅,by simp;omega,by simp,by simp,by simp,by simp⟩⟩
  · exact certificate o hm (by omega)

end PhysicalPnp.AnchoredGrid
