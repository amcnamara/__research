import Std

namespace ThreeStretches

abbrev F := Fin 3

/-- Fluxes y,a,b. Reading r on the long link. Final jump z of stretch one. -/
structure Point where
  y : F
  a : F
  b : F
  r : F
  z : F
deriving DecidableEq

def X (p : Point) := p.a + p.b + p.z - p.r

/-- The same alternative must hold on both members of a common pattern. -/
def compatible (m n d : F) (p q : Point) : Bool :=
  let eq := fun (f : Point → F) => f p == 0 && f q == 0
  let y2 := eq fun v => v.y - 2
  let a2 := eq fun v => v.a - 2
  let b2 := eq fun v => v.b - 2
  let pre := eq fun v => v.r - (v.b - v.a + (2-d)*(v.y-1))
  let post := eq fun v => v.r - d*v.y
  let last := eq fun v => v.z - (v.a - 1)
  let tail := eq fun v => v.z + v.a
  let jump := eq fun v => v.z - (v.b - v.y - (m-1)*(v.a-1))
  let l0 := y2 || pre && eq (fun v => v.a - v.b - 2*(v.y-1))
  let r0 := y2 || post && eq (fun v => v.a - v.b + 2*v.y)
  let l1 := last && (a2 || eq (fun v => v.b - v.y - m*(v.a-1)))
  let r1 := a2 || (tail && eq (fun v => v.b - v.y + m*v.a))
  let l2 := eq fun v => v.y - v.a - n*(v.b-1)
  let r2 := eq fun v => v.y - v.a + n*v.b
  (y2 || pre || post) && (a2 || tail || jump) && (l1 || r0) &&
    (b2 || (l0 && r1) || (l0 && l2) || (r2 && r1))

set_option maxHeartbeats 5000000

/-- Original placement, Y = 1 forces X = 2. -/
theorem old : ∀ a b r z : F,
    let p : Point := ⟨1,a,b,r,z⟩
    compatible 0 2 0 p p = true → X p = 2 := by
  decide +kernel

/-- Enumerate only the six states on the middle fibre. -/
def fiber : List Point :=
  [⟨1,0,2,1,0⟩,⟨1,0,2,1,2⟩,⟨1,0,2,2,2⟩,
   ⟨1,1,1,0,0⟩,⟨1,2,2,0,1⟩,⟨1,2,2,1,1⟩]

theorem listed : ∀ a b r z : F,
    let p : Point := ⟨1,a,b,r,z⟩
    compatible 2 0 1 p p = true → p ∈ fiber := by
  decide +kernel

def line (p q : Point) : Bool :=
  (X p == 0 && X q == 2) || (X p == 2 && X q != 2)

theorem vertical : ∀ p ∈ fiber, ∀ q ∈ fiber,
    compatible 2 0 1 p q = true → X p = X q := by
  decide +kernel

theorem sloping : ∀ p ∈ fiber, ∀ a b r z : F,
    let q : Point := ⟨0,a,b,r,z⟩
    compatible 2 0 1 q p = true → line q p = true := by
  decide +kernel

theorem disjoint : ∀ y a b r z : F,
    let p : Point := ⟨y,a,b,r,z⟩
    compatible 0 2 0 p p = true →
    (y-b-z, y-b-z+y-a) ≠ ((2,1) : F × F) := by
  decide +kernel

#print axioms disjoint
#print axioms old
#print axioms listed
#print axioms vertical
#print axioms sloping
end ThreeStretches
