import OriginalVerticesInUniformPlanarFrames

/-! Floor and attainment for each of the twelve individual field errors used
in the original-vertex readout, with both endpoint spins held fixed. -/
namespace OneFieldInTheBufferedPlanarEdge
open OriginalVerticesInUniformPlanarFrames

-- Zero is a clean ornament. The other five codes mark one physical site.
def ornPrice (j : Fin 6) (x : Fin 32) (p : Bool) : Int :=
  ornament x p - (if j.val == 0 then 0 else 4 * site x (j.val-1))

def ornFloor (j : Fin 6) (p : Bool) : Int :=
  if j.val == 0 then -2
  else if j.val == 1 then -6 + 2*bit p
  else if j.val ≥ 4 then -6 + bit p
  else -6

theorem ornament_lower : ∀ j x p, ornFloor j p ≤ ornPrice j x p := by decide

def ornWitness (j : Fin 6) (p : Bool) : Fin 32 :=
  if j.val == 1 then 9
  else if j.val == 4 then (if p then 8 else 9)
  else if j.val == 5 then (if p then 16 else 17)
  else 6

theorem witness_price : ∀ j p, ornPrice j (ornWitness j p) p = ornFloor j p := by decide

def leftCode (f : Fin 13) : Fin 6 :=
  ⟨if 3 ≤ f.val ∧ f.val ≤ 7 then f.val-2 else 0, by split <;> omega⟩

def rightCode (f : Fin 13) : Fin 6 :=
  ⟨if 8 ≤ f.val then f.val-7 else 0, by split <;> omega⟩

def pathPrice (f : Fin 13) (u v a b : Bool) : Int :=
  -bit a-bit b + 2*(bit a*bit b + bit u*bit a + bit v*bit b) -
    (if f.val == 1 then 4*bit a else if f.val == 2 then 4*bit b else 0)

def price (f : Fin 13) (u v a b : Bool) : Int :=
  pathPrice f u v a b + ornFloor (leftCode f) a + ornFloor (rightCode f) b

def floor (f : Fin 13) (u v : Bool) : Int :=
  min (min (price f u v false false) (price f u v false true))
      (min (price f u v true false) (price f u v true true))

theorem path_lower : ∀ f u v a b, floor f u v ≤ price f u v a b := by decide
theorem path_attains : ∀ f u v, ∃ a b, price f u v a b = floor f u v := by decide

theorem physical_lower (f : Fin 13) (u v a b : Bool) (x y : Fin 32) :
    floor f u v ≤ pathPrice f u v a b + ornPrice (leftCode f) x a +
                                    ornPrice (rightCode f) y b := by
  have h := path_lower f u v a b
  have l := ornament_lower (leftCode f) x a
  have r := ornament_lower (rightCode f) y b
  unfold price at h
  omega

theorem physical_attains (f : Fin 13) (u v : Bool) :
    ∃ a b x y, pathPrice f u v a b + ornPrice (leftCode f) x a +
                 ornPrice (rightCode f) y b = floor f u v := by
  obtain ⟨a,b,h⟩ := path_attains f u v
  exact ⟨a,b,ornWitness (leftCode f) a,ornWitness (rightCode f) b,
         by rw [witness_price,witness_price]; exact h⟩

theorem clean_floor : ∀ u v, floor 0 u v = -5+bit u*bit v := by decide
theorem near_endpoint_rise : ∀ v, floor 1 true v - floor 1 false v = 2 := by decide
theorem a_shore_minimizes_each_change :
    ∀ f : Fin 13, ∃ s : Bool, ∀ u v : Bool,
      floor f s (!s) - floor 0 s (!s) ≤ floor f u v - floor 0 u v := by decide

#print axioms physical_lower
#print axioms physical_attains
#print axioms near_endpoint_rise
#print axioms a_shore_minimizes_each_change
end OneFieldInTheBufferedPlanarEdge
