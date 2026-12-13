import Std

/- A position is 63 (none) or one of its three one-edge extensions (some).
   These two premises apply to the restriction of one closed Hall domain.
   They impose no assumption that the domain is a product. -/
namespace SeparatingThreeEarlierHallMasks

abbrev Mark (h : Nat) := Fin h → Option (Fin 3)
abbrev Full (h : Nat) := Fin h → Fin 3

variable {h : Nat}

def clear (v : Mark h) (i : Fin h) : Mark h :=
  fun j => if j = i then none else v j

def single (i : Fin h) (u : Fin 3) : Mark h :=
  fun j => if j = i then some u else none

structure Closed (C : Mark h → Prop) : Prop where
  reset : ∀ v, C v → ∀ i, C (clear v i)
  incompatible : ∀ i u v, C (single i u) → C (single i v) → u = v

theorem restrictList {C : Mark h → Prop} (hc : Closed C) (v : Mark h)
    (hv : C v) (L : List (Fin h)) : C (fun j => if j ∈ L then none else v j) := by
  induction L with
  | nil => simpa using hv
  | cons i L ih =>
    have e : (fun j => if j ∈ i :: L then none else v j)
        = clear (fun j => if j ∈ L then none else v j) i := by
      funext j
      by_cases hji : j = i <;> simp [clear, hji]
    rw [e]
    exact hc.reset _ ih i

theorem isolate {C : Mark h → Prop} (hc : Closed C) (v : Full h)
    (hv : C (fun j => some (v j))) (i : Fin h) : C (single i (v i)) := by
  let L := (List.finRange h).filter (fun j => j != i)
  have e : (fun j => if j ∈ L then none else some (v j)) = single i (v i) := by
    funext j
    have hj : j ∈ List.finRange h := List.mem_ofFn.mpr ⟨j,rfl⟩
    by_cases hji : j = i
    · subst j
      simp [single, L]
    · simp [single, L, hji, hj]
  rw [← e]
  exact restrictList hc _ hv L

theorem distinctDomains {α : Type} (C : α → Mark h → Prop)
    (hc : ∀ d, Closed (C d)) (pick : Full h → α)
    (covers : ∀ v, C (pick v) (fun j => some (v j)))
    (u v : Full h) (same : pick u = pick v) : u = v := by
  funext i
  have hu := isolate (hc (pick u)) u (covers u) i
  rw [same] at hu
  exact (hc (pick v)).incompatible i _ _ hu (isolate (hc (pick v)) v (covers v) i)

#print axioms distinctDomains
end SeparatingThreeEarlierHallMasks
