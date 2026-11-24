import PhysicalPnp.ClauseSyndromeFiberWork
import PhysicalPnp.ClauseSyndromeIndependentCoordinates

/-! A star on n leaves has n independent label ambiguities. Every target is
easy to write using the singleton sites that the same board provides. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber.Star

open Independent (basis head tail)
open scoped symmDiff

abbrev Name (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Unit

def signal : Name n → Signal (n+1)
  | .inl (.inl i) => prependBit false {i}
  | .inl (.inr i) => prependBit true {i}
  | .inr _ => {0}

def edge (i : Fin n) : Cell (n+1) := ⟨signal (.inl (.inl i)),signal (.inl (.inr i))⟩

def cells (n : ℕ) : List (Cell (n+1)) := ⟨{0},∅⟩ :: (List.finRange n).map edge

private theorem distinguish : Function.Injective (signal (n:=n)) := by
  intro a b eq
  have h := congrArg head eq
  have t := congrArg tail eq
  clear eq
  rcases a with (i|i)|⟨⟩ <;> rcases b with (j|j)|⟨⟩ <;> simp_all [signal]
  exact Finset.singleton_ne_empty _ t.symm

private theorem present (a : Name n) : signal a∈basis (cells n) := by
  rw [Independent.mem_basis]
  constructor
  · rcases a with (i|i)|u <;> simp [signal,cells,columns,edge]
    · exact Or.inr (Or.inr ⟨i,Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨i,Or.inr rfl⟩)
  · intro empty
    have h := congrArg head empty
    have t := congrArg tail empty
    clear empty
    rcases a with (i|i)|u <;> simp_all [signal]

theorem labels (n : ℕ) : (basis (cells n)).length=2*n+1 := by
  have eq : (basis (cells n)).toFinset=Finset.univ.image (signal (n:=n)) := by
    ext s
    constructor
    · intro h
      obtain ⟨listed,ne⟩ := (Independent.mem_basis ..).mp (List.mem_toFinset.mp h)
      change s∈({0}:Signal (n+1))::∅::columns ((List.finRange n).map edge) at listed
      rcases List.mem_cons.mp listed with center|more
      · exact Finset.mem_image.mpr ⟨.inr (),Finset.mem_univ _,center.symm⟩
      rcases List.mem_cons.mp more with zero|more
      · exact (ne zero).elim
      obtain ⟨c,hc,side⟩ := List.mem_flatMap.mp more
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp side with left|right
      · exact Finset.mem_image.mpr ⟨.inl (.inl i),Finset.mem_univ _,left.symm⟩
      · exact Finset.mem_image.mpr ⟨.inl (.inr i),Finset.mem_univ _,(List.mem_singleton.mp right).symm⟩
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (present a)
  have same := congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup (Independent.basis_nodup _),Finset.card_image_of_injective _ distinguish,
    Finset.card_univ] at same
  simpa [Name,Fintype.card_sum,two_mul] using same

private theorem leaf (i : Fin n) : signal (.inl (.inl i))=({i.succ}:Signal (n+1)) := by
  simp [signal,prependBit]

private theorem all_left (n : ℕ) (s : Signal (n+1)) : s∈span ((cells n).map Cell.left) := by
  have atom (j : Fin (n+1)) : ({j}:Signal (n+1)) ∈ (cells n).map Cell.left := by
    refine Fin.cases ?_ (fun i=>?_) j
    · simp [cells]
    · apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨edge i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,leaf i⟩
  induction s using Finset.induction_on with
  | empty => exact zero_span _
  | @insert j s fresh ih =>
    have yes := span_add _ _ _ (generator _ _ (atom j)) ih
    have eq : ({j}:Signal (n+1)) ∆ s=insert j s := by
      ext a
      by_cases same : a=j
      · subst a; simp [Finset.mem_symmDiff,fresh]
      · simp [Finset.mem_symmDiff,same]
    rwa [eq] at yes

theorem write_first (n : ℕ) (s : Signal (n+1)) :
    (Rails.write (Rails.fixed (cells n) false) s).isSome=true :=
  (Rails.fixed_iff ..).mpr (all_left n s)

private theorem all_labels (n : ℕ) (s : Signal (n+1)) : s ∈ span (basis (cells n)) := by
  have live := write_first n s
  obtain ⟨ks,yes⟩ := Option.isSome_iff_exists.mp live
  have hit : s∈outputs (cells n) := (reachable ..).mpr ⟨ks,by simpa using Rails.write_sound _ s ks yes⟩
  obtain ⟨u,h,_⟩ := (Independent.fiber_iff ..).mp hit
  exact h ▸ Independent.mix_mem _ u

theorem ambiguity (n : ℕ) : excess (basis (cells n))=n := by
  have all : span (basis (cells n))=Finset.univ := Finset.eq_univ_iff_forall.mpr (all_labels n)
  have size := span_size (basis (cells n))
  rw [all,Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at size
  have dim := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective size
  have both := rank_excess (basis (cells n))
  rw [labels] at both
  omega

theorem materialized (n : ℕ) (s : Signal (n+1)) :
    (scan (basis (cells n)) s).value.length=2^n := by
  rw [count,if_pos ((gauss_iff ..).mpr (all_labels n s)),ambiguity]

end PhysicalPnp.ClauseSyndrome.Fiber.Star
