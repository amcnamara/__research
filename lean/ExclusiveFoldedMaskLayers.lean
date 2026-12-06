import Std.Tactic

/-! Connectivity of an upward family in a canonical folded cube after one ordinary
direction is lost. The remaining full-label direction complements all lower bits. -/
namespace ExclusiveFoldedMaskLayers

abbrev Mask (ι : Type) := ι → Bool
def Up (P : Mask ι → Prop) := ∀ a b, P a → (∀ j, a j = true → b j = true) → P b
def canon (d a : Mask ι) := ∀ j, a j = true → d j = true
def exclusive (rivals : List (Mask ι)) (a : Mask ι) := ∀ d ∈ rivals, ¬ canon d a

theorem exclusive_up (rivals : List (Mask ι)) : Up (exclusive rivals) := by
  intro a b ha hab d hd hb
  exact ha d hd (fun j hj => hb j (hab j hj))

inductive Connected {α : Type} (edge : α → α → Prop) : α → α → Prop where
  | refl (a) : Connected edge a a
  | step {a b} : edge a b → Connected edge a b
  | rev {a b} : Connected edge a b → Connected edge b a
  | join {a b c} : Connected edge a b → Connected edge b c → Connected edge a c

variable {ι : Type} [DecidableEq ι]

def put (a : Mask ι) (i : ι) : Mask ι := fun j => if j = i then true else a j

def fill (missing : Option ι) : List ι → Mask ι → Mask ι
  | [], a => a
  | i :: tail, a => fill missing tail (if missing = some i then a else put a i)

theorem fill_at (missing : Option ι) (coords : List ι) (a : Mask ι) (j : ι) :
    fill missing coords a j = if j ∈ coords ∧ missing ≠ some j then true else a j := by
  induction coords generalizing a with
  | nil => simp [fill]
  | cons i tail ih =>
    by_cases m : missing = some i <;> by_cases eq : j = i
    · subst j
      simp only [fill, if_pos m, ih]
      simp [m]
    · simp only [fill, if_pos m, ih]
      simp [eq]
    · subst j
      simp [fill, m, ih, put]
    · simp [fill, m, ih, put, eq]

theorem fill_connected (P : Mask ι → Prop) (up : Up P) (edge : Mask ι → Mask ι → Prop)
    (missing : Option ι)
    (move : ∀ a i, P a → missing ≠ some i → a i = false → edge a (put a i))
    (coords : List ι) (a : Mask ι) (ha : P a) :
    Connected edge a (fill missing coords a) := by
  induction coords generalizing a with
  | nil => exact Connected.refl _
  | cons i tail ih =>
    by_cases lost : missing = some i
    · simpa [fill, lost] using ih a ha
    · have hput : P (put a i) := up a (put a i) ha (by
        intro j hj
        by_cases h : j = i <;> simp [put, h, hj])
      have link : Connected edge a (put a i) := by
        cases h : a i with
        | false => exact Connected.step (move a i ha lost h)
        | true =>
          have same : put a i = a := by
            funext j
            by_cases ij : j = i
            · subst j; simp [put, h]
            · simp [put, ij]
          rw [same]
          exact Connected.refl _
      simpa [fill, lost] using Connected.join link (ih (put a i) hput)

theorem same_layer (P : Mask ι → Prop) (up : Up P) (edge : Mask ι → Mask ι → Prop)
    (coords : List ι) (covers : ∀ j, j ∈ coords) (missing : Option ι)
    (move : ∀ a i, P a → missing ≠ some i → a i = false → edge a (put a i))
    (a b : Mask ι) (ha : P a) (hb : P b) (agree : ∀ j, missing = some j → a j = b j) :
    Connected edge a b := by
  have same : fill missing coords a = fill missing coords b := by
    funext j
    by_cases h : missing = some j
    · simpa [fill_at, covers, h] using agree j h
    · simp [fill_at, covers, h]
  have first := fill_connected P up edge missing move coords a ha
  rw [same] at first
  exact Connected.join first (Connected.rev (fill_connected P up edge missing move coords b hb))

def complement (a : Mask ι) : Mask ι := fun j => !(a j)

theorem surviving_complement_connects (P : Mask ι → Prop) (up : Up P)
    (edge : Mask ι → Mask ι → Prop) (coords : List ι) (covers : ∀ j, j ∈ coords) (r : ι)
    (move : ∀ a i, P a → some r ≠ some i → a i = false → edge a (put a i))
    (p : Mask ι) (hp : P p) (hc : P (complement p)) (bridge : edge p (complement p))
    (a b : Mask ι) (ha : P a) (hb : P b) : Connected edge a b := by
  have layer (x y : Mask ι) (hx : P x) (hy : P y) (h : x r = y r) : Connected edge x y := by
    apply same_layer P up edge coords covers (some r) move x y hx hy
    intro j eq
    cases eq
    exact h
  have toP (x : Mask ι) (hx : P x) : Connected edge x p := by
    by_cases h : x r = p r
    · exact layer x p hx hp h
    · have opposite : x r = complement p r := by
        cases hxv : x r <;> cases hpv : p r <;> simp_all [complement]
      exact Connected.join (layer x (complement p) hx hc opposite)
        (Connected.rev (Connected.step bridge))
  exact Connected.join (toP a ha) (Connected.rev (toP b hb))

#print axioms exclusive_up
#print axioms same_layer
#print axioms surviving_complement_connects

end ExclusiveFoldedMaskLayers
