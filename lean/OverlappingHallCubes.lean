import Std.Tactic

/-!
Local geometry for the three free Hall blocks. An elementary cube
has eight actual names. If a name is a face majority, it occurs on
both faces in every direction. A shared face cannot export it to a
cube in which the two new favorites exclude that same name.
-/
namespace OverlappingHallCubes

inductive Axis where
  | x | y | z
  deriving DecidableEq

variable {W : Type} [DecidableEq W]

abbrev Cube (W : Type) := Bool → Bool → Bool → W
abbrev Face (W : Type) := Bool → Bool → W

def side (c : Cube W) (i : Axis) (b : Bool) : Face W :=
  match i with
  | .x => fun u v => c b u v
  | .y => fun u v => c u b v
  | .z => fun u v => c u v b

def hit (w v : W) := if v = w then 1 else 0

def count (f : Face W) (w : W) :=
  hit w (f false false) + hit w (f false true) +
  hit w (f true false) + hit w (f true true)

def mass (c : Cube W) (w : W) :=
  count (side c .x false) w + count (side c .x true) w

theorem crossed (f : Face W) (a b : Bool)
    (row : f a false = f a true) (col : f false b = f true b) :
    3 ≤ count f (f a b) := by
  cases a <;> cases b <;> simp_all [count,hit] <;> omega

theorem splitMass (c : Cube W) (w : W) (i : Axis) (b : Bool) :
    mass c w = count (side c i b) w + count (side c i (!b)) w := by
  cases i <;> cases b <;> simp [mass, count, side] <;> omega

theorem cross (c : Cube W) (w : W) (i j : Axis) (diff : i ≠ j) (a b : Bool) :
    count (side c i a) w ≤ count (side c j b) w + 2 := by
  have h (x y z : Bool) : hit w (c x y z) ≤ 1 := by simp [hit]; split <;> omega
  have := h false false false
  have h001 := h false false true
  have h010 := h false true false
  have h011 := h false true true
  have h100 := h true false false
  have h101 := h true false true
  have h110 := h true true false
  have h111 := h true true true
  cases i <;> cases j <;> cases a <;> cases b <;>
    first | exact False.elim (diff rfl) | simp only [count, side] <;> omega

theorem three (f : Face W) (u v w : W) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    count f u + count f v + count f w ≤ 4 := by
  have each (t : W) : hit u t + hit v t + hit w t ≤ 1 := by
    unfold hit
    split <;> split <;> split <;> simp_all
  have a := each (f false false)
  have b := each (f false true)
  have c := each (f true false)
  have d := each (f true true)
  unfold count
  omega

theorem minor (f : Face W) {u v : W} (ne : u ≠ v) (large : 3 ≤ count f u) :
    count f v ≤ 1 := by
  have each (t : W) : hit u t + hit v t ≤ 1 := by
    unfold hit
    split <;> split <;> simp_all
  have a := each (f false false)
  have b := each (f false true)
  have c := each (f true false)
  have d := each (f true true)
  unfold count at *
  omega

structure Good (c : Cube W) : Prop where
  faces : ∀ i a, ∃ u, 3 ≤ count (side c i a) u
  absent : ∀ w, ∃ i a, count (side c i a) w < 3

variable {c : Cube W} (hc : Good c)
include hc

theorem atMostOne (i : Axis) (a : Bool) {w : W} (small : count (side c i a) w < 3) :
    count (side c i a) w ≤ 1 := by
  obtain ⟨u,h⟩ := hc.faces i a
  exact minor _ (fun eq => Nat.not_le_of_gt small (eq ▸ h)) h

theorem notOpposite (w : W) (i : Axis) (a : Bool)
    (h : 3 ≤ count (side c i a) w) : count (side c i (!a)) w < 3 := by
  obtain ⟨j,b,small⟩ := hc.absent w
  have one := atMostOne hc j b small
  have four : count (side c j (!b)) w ≤ 4 := by
    unfold count hit
    split <;> split <;> split <;> split <;> omega
  have := splitMass c w i a
  have := splitMass c w j b
  omega

theorem majority {w : W} (h : 3 ≤ mass c w) (i : Axis) :
    ∃ a, 3 ≤ count (side c i a) w := by
  by_cases k : 3 ≤ count (side c i false) w
  · exact ⟨false,k⟩
  by_cases l : 3 ≤ count (side c i true) w
  · exact ⟨true,l⟩
  have km := atMostOne hc i false (by omega : count (side c i false) w < 3)
  have lm := atMostOne hc i true (by omega : count (side c i true) w < 3)
  have eq := splitMass c w i false
  simp only [Bool.not_false] at eq
  omega

theorem spread {w : W} (h : 3 ≤ mass c w) (i : Axis) (a : Bool) :
    1 ≤ count (side c i a) w := by
  obtain ⟨j,ne⟩ : ∃ j : Axis, j ≠ i := by
    cases i
    · exact ⟨.y, by decide⟩
    · exact ⟨.z, by decide⟩
    · exact ⟨.x, by decide⟩
  obtain ⟨b,high⟩ := majority hc h j
  have := cross c w j i ne b a
  omega

theorem twoNames (i : Axis) (a : Bool) {w : W}
    (one : 1 ≤ count (side c i a) w) : ∃ b, 3 ≤ count (side c i b) w := by
  obtain ⟨u,hu⟩ := hc.faces i a
  obtain ⟨v,hv⟩ := hc.faces i (!a)
  by_cases uw : u = w
  · exact ⟨a,uw ▸ hu⟩
  by_cases vw : v = w
  · exact ⟨!a,vw ▸ hv⟩
  have uv : u ≠ v := fun same => Nat.not_le_of_gt (notOpposite hc u i a hu) (same.symm ▸ hv)
  have eq := splitMass c v i a
  have seen := spread hc (by omega : 3 ≤ mass c v) i a
  have := three (side c i a) u v w uv uw vw
  omega

theorem conflict {d : Cube W} (hd : Good d) {w : W} (heavy : 3 ≤ mass c w)
    (i : Axis) (a b : Bool) (shared : side c i a = side d i b)
    (exclude : ∀ z, count (side d i z) w < 3) : False := by
  have survives := spread hc heavy i a
  rw [shared] at survives
  obtain ⟨z,big⟩ := twoNames hd i b survives
  exact Nat.not_le_of_gt (exclude z) big

/-- For a reported favorite, extend across the other face in the direction
of its own tag. The two entries on the extended axis both exclude it. -/
theorem noExtension (tag : W → Axis)
    (next : ∀ w z, 3 ≤ count (side c (tag w) z) w →
      ∃ (d : Cube W) (b : Bool), Good d ∧ side c (tag w) (!z) = side d (tag w) b ∧
        ∀ s, count (side d (tag w) s) w < 3) : False := by
  obtain ⟨w,big⟩ := hc.faces .x false
  have heavy : 3 ≤ mass c w := Nat.le_trans big (Nat.le_add_right _ _)
  obtain ⟨z,major⟩ := majority hc heavy (tag w)
  obtain ⟨d,b,hd,same,exclude⟩ := next w z major
  exact conflict hc hd heavy (tag w) (!z) b same exclude

#print axioms crossed
#print axioms majority
#print axioms twoNames
#print axioms conflict
#print axioms noExtension
end OverlappingHallCubes
