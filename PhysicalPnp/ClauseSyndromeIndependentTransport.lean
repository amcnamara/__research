import PhysicalPnp.ClauseSyndromeIndependentCoordinates
import PhysicalPnp.ClauseSyndromeCycle

/-! The same subclass is recognized after an arbitrary injective binary linear
change of the public readings. No inverse, hidden site labels, or preferred
coordinate order are supplied to the recognition algorithm. -/
namespace PhysicalPnp.ClauseSyndrome.Independent

open scoped symmDiff

private theorem mem_image_iff (f : Signal r→Signal d) (inj : Function.Injective f)
    (s : Finset (Signal r)) (u : Signal r) : f u ∈ s.image f ↔ u∈s := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨v,h,e⟩=>inj e ▸ h,fun h=>⟨_,h,rfl⟩⟩

theorem free_map (f : Signal r→Signal d) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (inj : Function.Injective f) (xs : List (Signal r)) :
    Free (xs.map f) ↔ Free xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [List.map_cons,Free,map_span f zero add,mem_image_iff f inj,ih]

theorem basis_map (f : Signal r→Signal d) (zero : f ∅=∅) (inj : Function.Injective f)
    (cs : List (Cell r)) : basis (cs.map (Tile.liftCell f))=(basis cs).map f := by
  have nz (v : Signal r) : f v=∅ ↔ v=∅ :=
    ⟨fun h=>inj (h.trans zero.symm),fun h=>h ▸ zero⟩
  have filt (xs : List (Signal r)) : (xs.map f).filter (· != ∅)=(xs.filter (· != ∅)).map f := by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>by_cases h : a=∅ <;> simp [nz,h,ih]
  simp only [basis,Tile.lifted_columns,filt,List.dedup_map_of_injective inj]

theorem recognized_map (f : Signal r→Signal d) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (inj : Function.Injective f) (cs : List (Cell r)) :
    recognized (cs.map (Tile.liftCell f))=recognized cs := by
  apply Bool.eq_iff_iff.mpr
  simp only [recognized,check_iff,basis_map f zero inj,free_map f zero add inj]

private theorem absent (i : Fin r) (xs : List (Signal r)) (miss : ∀v∈xs,i∉v)
    (t : Signal r) (mem : t∈span xs) : i∉t := by
  induction xs generalizing t with
  | nil=>have eq : t=∅ := by simpa [span] using mem
         simp [eq]
  | cons a xs ih=>
    have old := fun v hv => miss v (List.mem_cons_of_mem a hv)
    rcases (mem_span_cons ..).mp mem with h|h
    · exact ih old t h
    · intro ht
      exact ih old _ h (Finset.mem_symmDiff.mpr (Or.inr ⟨ht,miss a List.mem_cons_self⟩))

private theorem free_atoms (xs : List (Signal r)) (distinct : xs.Nodup)
    (atoms : ∀v∈xs,∃i : Fin r,v={i}) : Free xs := by
  induction xs with
  | nil=>trivial
  | cons a xs ih=>
    obtain ⟨i,rfl⟩ := atoms a List.mem_cons_self
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have tailAtoms := fun v hv => atoms v (List.mem_cons_of_mem {i} hv)
    refine ⟨?_,ih nd tailAtoms⟩
    intro member
    apply absent i xs _ {i} member (Finset.mem_singleton_self i)
    intro v hv hit
    obtain ⟨j,rfl⟩ := tailAtoms v hv
    exact fresh (Finset.mem_singleton.mp hit ▸ hv)

theorem recognized_aligned (cs : List (Cell r)) (axes : Axis.Aligned cs) : recognized cs=true := by
  apply (check_iff _).mpr (free_atoms _ (basis_nodup cs) ?_)
  intro v hv
  obtain ⟨raw,nz⟩ := (mem_basis ..).mp hv
  obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp raw
  have small := axes _ hc
  have le : v.card≤1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact small.1
    · exact small.2
  exact Finset.card_eq_one.mp (by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nz); omega)

theorem hidden_axes (f : Signal r→Signal d) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (inj : Function.Injective f) (cs : List (Cell r))
    (axes : Axis.Aligned cs) : recognized (cs.map (Tile.liftCell f))=true :=
  (recognized_map f zero add inj cs).trans (recognized_aligned cs axes)

/-- A ring of repeated syndrome columns passes recognition even after the supplied
linear relabeling of the complete physical reading. -/
theorem hidden_cycle (n : ℕ) (f : Signal (n+1)→Signal d) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (inj : Function.Injective f) :
    recognized ((Cycle.board n).map (Tile.liftCell f))=true := by
  apply hidden_axes f zero add inj
  intro c h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [Cycle.cell]

theorem dimension (cs : List (Cell r)) (yes : recognized cs=true) : (basis cs).length≤r := by
  have h := Fintype.card_le_of_injective (mix (basis cs)) (mix_injective _ ((check_iff _).mp yes))
  simp only [Fintype.card_finset,Fintype.card_fin] at h
  exact (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).le_iff_le.mp h

end PhysicalPnp.ClauseSyndrome.Independent
