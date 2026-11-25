import PhysicalPnp.IncidenceBagColorTwoThirdCycle
import PhysicalPnp.IncidenceBagColorCycle

/-! Unbounded odd wheels need four colors. Cutting the two rim edges at one
public vertex yields a three-coloring with the hub alone in the third class.
Both verdicts use the same singleton nomination and all vertices are demanded. -/
namespace PhysicalPnp.IncidenceBag.Color.Third
namespace Wheel

abbrev Rim (k : ℕ) := Fin (Color.Cycle.size k)
abbrev Vertex (k : ℕ) := Fin (Color.Cycle.size k+1)
def origin (k : ℕ) : Rim k := ⟨0,by simp [Color.Cycle.size]⟩

def spokes (k : ℕ) : Edges (Color.Cycle.size k+1) :=
  (List.finRange (Color.Cycle.size k)).map fun i=>(0,i.succ)

def permitted (k : ℕ) (broken : Bool) (e : Rim k × Rim k) : Bool :=
  !broken || (decide (e.1≠origin k) && decide (e.2≠origin k))

def wheel (k : ℕ) (broken : Bool) : Edges (Color.Cycle.size k+1) :=
  spokes k ++ ((Color.Cycle.edges k).filter (permitted k broken)).map (fun e=>(e.1.succ,e.2.succ))

def all (k : ℕ) := Vector.replicate (Color.Cycle.size k+1) true

private theorem all_eq (k : ℕ) : wanted (all k)=Finset.univ := by
  ext i; simp [all,Vector.get]

private theorem spoke (i : Rim k) (b : Bool) : (0,i.succ)∈wheel k b :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

private theorem intact {e : Rim k×Rim k} (edge : e∈Color.Cycle.edges k) :
    (e.1.succ,e.2.succ)∈wheel k false := List.mem_append_right _ <|
  List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨edge,by simp [permitted]⟩,rfl⟩

/-- Remove the hub's color from three named colors. -/
private def compress (h a : Fin 3) : Fin 2 :=
  ⟨(if a<h then a.val else a.val-1)%2,Nat.mod_lt _ (by decide)⟩

private theorem compress_inj : ∀ h a b : Fin 3, a≠h → b≠h → compress h a=compress h b → a=b := by decide

theorem whole_no (k : ℕ) : (nilBits,(all k).get)∉(layers (wheel k false) 3).table := by
  intro hit
  obtain ⟨paint,law⟩:=(colorable_iff ..).mp hit
  have demanded (i : Vertex k) : (all k).get i=true := by simp [all,Vector.get]
  let c (i : Vertex k) := paint i (demanded i)
  have apart (i : Rim k) : c i.succ≠c 0 := (law _ (spoke i false) (demanded _) (demanded _)).symm
  apply Color.Cycle.full_impossible k
  refine ⟨fun i _=>compress (c 0) (c i.succ),fun e he _ _ eq=>?_⟩
  exact law _ (intact he) (demanded _) (demanded _) (compress_inj _ _ _ (apart _) (apart _) eq)

theorem broken_yes (k : ℕ) : Valid (wheel k true) (wanted (all k)) {0} := by
  rw [all_eq]
  let hole := Color.Cycle.missing (origin k)
  have off : hole (origin k)=false := by simp [hole,Color.Cycle.missing]
  obtain ⟨c,good⟩:=(Two.colors_iff ..).mp (Color.Cycle.with_hole hole (origin k) off)
  refine ⟨Finset.subset_univ _,?_,Fin.cons false c,?_⟩
  · intro e he a b
    rcases List.mem_append.mp he with spoke_|rim_
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp spoke_; simp at b
    · obtain ⟨f,_,rfl⟩:=List.mem_map.mp rim_; simp at a
  · intro e he a b
    rcases List.mem_append.mp he with spoke_|rim_
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp spoke_
      exact ((Finset.mem_sdiff.mp a).2 (by simp)).elim
    · obtain ⟨f,hs,rfl⟩:=List.mem_map.mp rim_
      obtain ⟨hf,allowed⟩:=List.mem_filter.mp hs
      have ends : f.1≠origin k ∧ f.2≠origin k := by simpa [permitted] using allowed
      exact good f hf (by simpa [hole,Color.Cycle.missing] using ends.1)
        (by simpa [hole,Color.Cycle.missing] using ends.2)

/-- Both outcomes on the growing family have a single nominated vertex. -/
theorem verdict (k : ℕ) (broken : Bool) :
    (search (wheel k broken) (all k) {0}).value.isSome=broken := by
  cases broken with
  | true=>exact (search_iff ..).mpr ⟨{0},Finset.Subset.rfl,broken_yes k⟩
  | false=>
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨H,_,ok⟩:=(search_iff ..).mp yes
    apply whole_no k
    rw [←wanted_bits (all k),three_iff]
    exact ⟨H,ok⟩

theorem polynomial_work (k : ℕ) (broken : Bool) : (search (wheel k broken) (all k) {0}).work ≤
    8*(Color.Cycle.size k+2)^2+3*(1400*(Color.Cycle.size k+1+(wheel k broken).length+1)^5) := by
  simpa using search_work (wheel k broken) (all k) ({0} : Sites (Color.Cycle.size k+1))

theorem edge_count (k : ℕ) (broken : Bool) : (wheel k broken).length≤2*Color.Cycle.size k := by
  simp only [wheel,spokes,List.length_append,List.length_map,List.length_finRange,two_mul]
  apply Nat.add_le_add_left
  exact (List.length_filter_le ..).trans_eq (by simp [Color.Cycle.edges])

theorem cost_in_k (k : ℕ) (broken : Bool) : (search (wheel k broken) (all k) {0}).work ≤
    8*(2*k+5)^2+4200*(6*k+11)^5 := by
  apply (polynomial_work k broken).trans
  have m:=edge_count k broken
  simp only [Color.Cycle.size] at m
  have cap : Color.Cycle.size k+1+(wheel k broken).length+1≤6*k+11 := by
    unfold Color.Cycle.size; omega
  rw [←Nat.mul_assoc 3 1400 _]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4200 (Nat.pow_le_pow_left cap 5)) _

/-- Even the positive control fails the original two-class test. The hub and
the two adjacent intact rim vertices already form a triangle. -/
theorem broken_needs_third (k : ℕ) : (nilBits,(all k).get)∉(layers (wheel k true) 2).table := by
  intro hit
  obtain ⟨c,good⟩:=(Two.colors_iff ..).mp ((colorable_iff ..).mp hit)
  let i : Rim k:=⟨1,by simp [Color.Cycle.size]⟩
  let j : Rim k:=⟨2,by simp [Color.Cycle.size]⟩
  have next : Color.Cycle.next i=j := by
    have bound : i.val+1<Color.Cycle.size k := by simp [i,Color.Cycle.size]
    simp [Color.Cycle.next,bound,i,j]
  have edge : (i,j)∈Color.Cycle.edges k := List.mem_map.mpr ⟨i,List.mem_finRange _,by rw [next]⟩
  have rim : (i.succ,j.succ)∈wheel k true := List.mem_append_right _ <| List.mem_map.mpr
    ⟨(i,j),List.mem_filter.mpr ⟨edge,by simp [permitted,i,j,origin]⟩,rfl⟩
  have on (v : Vertex k) : (all k).get v=true := by simp [all,Vector.get]
  have a:=good _ (spoke i true) (on _) (on _)
  have b:=good _ (spoke j true) (on _) (on _)
  have d:=good _ rim (on _) (on _)
  change c 0≠c i.succ at a
  change c 0≠c j.succ at b
  change c i.succ≠c j.succ at d
  cases h:c 0 <;> cases v:c i.succ <;> cases w:c j.succ <;> simp_all

end Wheel
end PhysicalPnp.IncidenceBag.Color.Third
