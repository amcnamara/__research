import PhysicalPnp.ClauseCubeMassWork

/-! A growing antichain of clauses. Each positive clause omits a different
single variable; every two distinct violation cubes have the same signed
union. At most n+2 terms are retained, for any order or multiplicities
of these rows. -/
namespace PhysicalPnp.ClauseCubeMass.Overlap

open Std.Sat

def row (i : Fin n) : CNF.Clause (Fin n) := ((List.finRange n).filter (fun j=>j≠i)).map (fun j=>(j,true))
def formula (n : ℕ) : Formula n := (List.finRange n).map row
def full (n : ℕ) : Key n := Finset.univ.image (fun i : Fin n=>(i,true))
def carrier (n : ℕ) : Finset (Key n) := insert ∅ (insert (full n) (Finset.univ.image (fun i : Fin n=>(row i).toFinset)))

theorem member (i j : Fin n) (b : Bool) : (j,b)∈(row i).toFinset ↔ j≠i ∧ b=true := by
  simp [row]

private theorem full_member (j : Fin n) (b : Bool) : (j,b)∈full n ↔ b=true := by simp [full,eq_comm]

theorem union (i j : Fin n) (ne : i≠j) : (row i).toFinset∪(row j).toFinset=full n := by
  ext ⟨a,b⟩
  simp only [Finset.mem_union,member,full_member]
  constructor
  · rintro (h|h) <;> exact h.2
  · intro hb;by_cases same:a=i
    · exact .inr ⟨same ▸ ne,hb⟩
    · exact .inl ⟨same,hb⟩

theorem incomparable (i j : Fin n) (ne : i≠j) : ¬(row i).toFinset⊆(row j).toFinset := by
  intro sub
  have got:=sub ((member i j true).mpr ⟨ne.symm,rfl⟩)
  exact ((member j j true).mp got).1 rfl

theorem closed (F : Formula n) (rows : ∀c∈F,∃i,c=row i) : Closed F (·∈carrier n) := by
  refine ⟨by simp [carrier],?_⟩
  intro c hc s hs _
  obtain ⟨i,rfl⟩:=rows c hc
  simp only [carrier,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hs ⊢
  rcases hs with rfl|rfl|⟨j,rfl⟩
  · exact .inr (.inr ⟨i,by simp⟩)
  · right;left
    apply Finset.union_eq_left.mpr
    intro ⟨v,b⟩ hv;exact (full_member v b).mpr ((member i v b).mp hv).2
  · by_cases same:j=i
    · subst j;right;right;exact ⟨i,by simp⟩
    · exact .inr (.inl (union j i same))

theorem capacity (n : ℕ) : (carrier n).card≤n+2 := by
  have a:=Finset.card_insert_le (∅ : Key n) (insert (full n) (Finset.univ.image (fun i : Fin n=>(row i).toFinset)))
  have b:=Finset.card_insert_le (full n) (Finset.univ.image (fun i : Fin n=>(row i).toFinset))
  have c:=Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin n=>(row i).toFinset)
  simp only [Finset.card_univ,Fintype.card_fin] at c
  unfold carrier;omega

theorem every (n : ℕ) : ∀c∈formula n,∃i,c=row i := by
  intro c h;obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;exact ⟨i,rfl⟩

theorem layer (n j : ℕ) : (table ((formula n).take j)).length≤n+2 :=
  (prefix_size _ _ (closed _ (every n)) j).trans (capacity n)

theorem work (n : ℕ) : (Work.report (formula n)).joins≤n*(n+2) ∧
    (Work.report (formula n)).probes≤n*((n+2)*(2*(n+2)+1)) := by
  obtain ⟨joins,probes⟩:=Work.bound _ _ (closed _ (every n))
  have len : (formula n).length=n:=by simp [formula]
  rw [len] at joins probes
  apply And.intro (joins.trans (Nat.mul_le_mul_left _ (capacity n)))
  exact probes.trans (Nat.mul_le_mul_left n (Nat.mul_le_mul (capacity n) (by have:=capacity n;omega)))

private theorem row_hit (x : Bits n) (i : Fin n) : (row i).eval x=true ↔ ∃j,j≠i ∧ x j=true := by
  simp [row,CNF.Clause.eval,List.any_map]

/-- These clauses interact through their common variables. At least two
variables must be true and that condition suffices. -/
theorem eval_iff (x : Bits n) (hn : 0<n) :
    (formula n).eval x=true ↔ ∃i j : Fin n,i≠j ∧ x i=true ∧ x j=true := by
  have eq : (formula n).eval x=true ↔ ∀i : Fin n,∃j,j≠i ∧ x j=true := by
    change (formula n).all (CNF.Clause.eval x)=true ↔ _
    simp [formula,List.all_eq_true,row_hit]
  rw [eq]
  constructor
  · intro h;obtain ⟨i,_,hi⟩:=h ⟨0,hn⟩;obtain ⟨j,ne,hj⟩:=h i;exact ⟨i,j,ne.symm,hi,hj⟩
  · rintro ⟨i,j,ne,hi,hj⟩ a
    by_cases same:i=a
    · exact ⟨j,same ▸ ne.symm,hj⟩
    · exact ⟨i,same,hi⟩

end PhysicalPnp.ClauseCubeMass.Overlap
