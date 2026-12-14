import Std

namespace PuncturedDemandTransport

/-- Removing one vector on each shore preserves Hall even at a
nonempty forbidden rectangle. The correlation estimate and positive
remaining complements come from the product and degree arguments. -/
theorem odds (a b u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (vanish : 8 * (a*b) ≤ (u+1)*(v+1)) :
    2 * (a*b) ≤ u*v := by
  have h := Nat.mul_le_mul (show u+1 ≤ 2*u by omega) (show v+1 ≤ 2*v by omega)
  rw [Nat.mul_mul_mul_comm 2 u 2 v] at h
  omega

/-- Row mass equals the total number of right symbols. The empty sides
are included without a degree premise. -/
theorem capacity (a b u v : Nat)
    (rect : 0 < a → 0 < b → 0 < u ∧ 0 < v ∧ 8 * (a*b) ≤ (u+1)*(v+1)) :
    a*(b+v) ≤ (a+u)*v := by
  rw [Nat.mul_add, Nat.add_mul]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨hu,hv,h⟩ := rect (by omega) (by omega)
  have := odds a b u v hu hv h
  omega

/-- Each symbol gets the same number of preimages when complete cycles
are replaced and the short last cycle is unchanged. -/
def repeats {I : Type} (rows : List I) : Nat → List I
  | 0 => []
  | t+1 => rows ++ repeats rows t

theorem identical {I : Type} (p : I → Bool) (x y tail : List I)
    (oneCycle : (x.filter p).length = (y.filter p).length) (t : Nat) :
    ((repeats x t ++ tail).filter p).length =
    ((repeats y t ++ tail).filter p).length := by
  have chunks : ((repeats x t).filter p).length = ((repeats y t).filter p).length := by
    induction t with
    | zero => rfl
    | succ n ih => simp only [repeats, List.filter_append, List.length_append, oneCycle, ih]
  simp only [List.filter_append, List.length_append, chunks]

/-- With at most one spoiled tail, any two separate acceptance sets
whose combined omissions miss the complete cycles admit a bad pair. -/
theorem joint {I : Type} (uncoupled left right : I → Bool) (samples : List I)
    (h : (samples.filter uncoupled).length + (samples.filter left).length +
      (samples.filter right).length < samples.length) :
    ∃ i ∈ samples, uncoupled i = false ∧ left i = false ∧ right i = false := by
  induction samples with
  | nil => simp at h
  | cons i samples ih =>
    by_cases g : uncoupled i = false ∧ left i = false ∧ right i = false
    · exact ⟨i, by simp, g⟩
    have f : (samples.filter uncoupled).length + (samples.filter left).length +
        (samples.filter right).length < samples.length := by
      cases h1 : uncoupled i <;> cases h2 : left i <;> cases h3 : right i <;>
        simp [h1,h2,h3] at g h <;> omega
    obtain ⟨j,hj,hk⟩ := ih f
    exact ⟨j, List.mem_cons_of_mem _ hj, hk⟩

/-- The fixed upper budget includes one further full degree after
interpolation of d prescribed entries. -/
theorem fullCorrection (d m h : Nat) (hd : 66 ≤ d) (hm : 4000 ≤ m) (hh : h ≤ d+1) :
    (d+1)*(99*m/100)+h ≤ 31*(256*d*m)/4000 := by
  have h1 := Nat.mul_le_mul_left (d+1) (show 99*m/100 ≤ m by omega)
  have h2 := Nat.mul_le_mul_left d hm
  have h3 := Nat.mul_le_mul_right m hd
  rw [Nat.mul_comm d 4000] at h2
  rw [Nat.add_mul d 1 m, Nat.one_mul] at h1
  rw [Nat.mul_assoc 256 d m]
  omega

#print axioms odds
#print axioms capacity
#print axioms identical
#print axioms joint
#print axioms fullCorrection

end PuncturedDemandTransport
