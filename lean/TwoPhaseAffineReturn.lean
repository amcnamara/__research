import DistantStarAffineMarginal
import HiddenColorParityQueries

/- Integer normalization. The physical amplitude is divided by N^(3/2).
   Each slot is any finite conjunction of affine tests on the candidate bits. -/
namespace TwoPhaseAffineReturn
open ShortParity AffineProjection HiddenColorParityQueries Classical

def ab (x : Int) := if x < 0 then -x else x
def spectrum (f : Mask n → Int) := cube (fun a => ab (walsh f a))

theorem monotone_cube {f g : Mask n → Int} (h : ∀ a, f a ≤ g a) :
    cube f ≤ cube g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    exact Int.add_le_add (ih (f := fun x => f (cons false x))
      (g := fun x => g (cons false x)) (fun _ => h _))
      (ih (f := fun x => f (cons true x)) (g := fun x => g (cons true x))
        (fun _ => h _))

theorem flat (n : Nat) : spectrum (fun _ : Mask n => 1) = 2^n := by
  have unit : atom ([] : List (Mask n)) emptyMask = fun _ => 1 := by
    funext y
    simp [atom, Fits]
  have one (a : Mask n) :
      walsh (fun _ : Mask n => 1) a = if a = emptyMask then 2^n else 0 := by
    simpa [unit, Spanned, volume, dot_comm a emptyMask, spin] using
      affine_fourier ([] : List (Mask n)) emptyMask a
  unfold spectrum
  rw [←cube_spike (emptyMask : Mask n) (fun _ => 2^n)]
  congr 1
  funext a
  have pos : (0 : Int) ≤ 2^n := Int.pow_nonneg (by decide)
  rw [one]
  split <;> unfold ab <;> split <;> omega

abbrev Test (n : Nat) := Mask n × Bool

def pin (f : Mask n → Int) (u : Test n) (x : Mask n) :=
    if dot u.1 x = u.2 then f x else 0

theorem pin_pair (f : Mask n → Int) (u : Test n) (a : Mask n) :
    walsh (pin f u) a * 2 = walsh f a + walsh f (sx a u.1) * spin u.2 := by
  have point (x : Mask n) :
      pin f u x * spin (dot a x) * 2 =
      f x * spin (dot a x) + f x * spin (dot (sx a u.1) x) * spin u.2 := by
    rw [dot_sx]
    unfold pin
    cases dot a x <;> cases dot u.1 x <;> cases u.2 <;> simp [spin] <;> omega
  unfold walsh
  rw [←cube_scale]
  simp only [point, cube_add, cube_scale]

theorem pin_bound (f : Mask n → Int) (u : Test n) :
    spectrum (pin f u) ≤ spectrum f := by
  have point (a : Mask n) :
      ab (walsh (pin f u) a) * 2 ≤ ab (walsh f a) + ab (walsh f (sx a u.1)) := by
    have e := pin_pair f u a
    unfold ab
    unfold spin at e
    split at e <;> split <;> split <;> split <;> omega
  have h := monotone_cube point
  have shift := cube_shift (fun a => ab (walsh f a)) u.1
  rw [cube_scale, cube_add, shift] at h
  unfold spectrum
  omega

def restrict (f : Mask n → Int) : List (Test n) → Mask n → Int
  | [] => f
  | u::us => pin (restrict f us) u

def phase (f : Mask n → Int) (us : List (Test n)) (x : Mask n) :=
    f x + restrict f us x * (-2)

theorem phase_bound (f : Mask n → Int) (us : List (Test n)) :
    spectrum (phase f us) ≤ spectrum f * 3 := by
  have cut : spectrum (restrict f us) ≤ spectrum f := by
    induction us with
    | nil => exact Int.le_refl _
    | cons u us ih => exact Int.le_trans (pin_bound _ u) ih
  have point (a : Mask n) :
      ab (walsh (phase f us) a) ≤
        ab (walsh f a) + ab (walsh (restrict f us) a) * 2 := by
    have e : walsh (phase f us) a = walsh f a + walsh (restrict f us) a * (-2) := by
      simp only [phase, walsh, Int.add_mul, Int.mul_right_comm (restrict f us _) (-2) _,
        cube_add, cube_scale]
    rw [e]
    unfold ab
    split <;> split <;> split <;> omega
  have h := monotone_cube point
  rw [cube_add, cube_scale] at h
  unfold spectrum at *
  omega

def sign : List (List (Test n)) → Mask n → Int
  | [] => fun _ => 1
  | us::rest => phase (sign rest) us

theorem envelope (slots : List (List (Test n))) :
    spectrum (sign slots) ≤ 2^n * 3^slots.length := by
  induction slots with
  | nil => simp [sign, flat]
  | cons us rest ih =>
    rw [sign, List.length_cons, Int.pow_succ, ← Int.mul_assoc]
    have h := phase_bound (sign rest) us
    omega


theorem abs_cube (f : Mask n → Int) :
    ab (cube f) ≤ cube (fun a => ab (f a)) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have lo := ih (fun x => f (cons false x))
    have hi := ih (fun x => f (cons true x))
    simp only [cube]
    unfold ab at *
    split at lo <;> split at hi <;> split <;> omega

/-- The first address phase and cost phase may combine to give any fourth
    root of unity, specified by its real and imaginary parts at each word. -/
theorem return_bound (slots : List (List (Test n)))
    (r i : Mask n → Int)
    (phaseUnit : ∀ x, ab (r x) + ab (i x) = 1) :
    let f := walsh (sign slots)
    let re := cube (fun x => r x * f x)
    let im := cube (fun x => i x * f x)
    re * re + im * im ≤
      (2^n * 3^slots.length) * (2^n * 3^slots.length) := by
  let f := walsh (sign slots)
  let re := cube (fun x => r x * f x)
  let im := cube (fun x => i x * f x)
  have point (x : Mask n) :
      ab (r x * f x) + ab (i x * f x) = ab (f x) := by
    have h := phaseUnit x
    have cases' : (r x = 1 ∧ i x = 0) ∨ (r x = -1 ∧ i x = 0) ∨
        (r x = 0 ∧ i x = 1) ∨ (r x = 0 ∧ i x = -1) := by
      unfold ab at h
      split at h <;> split at h <;> omega
    rcases cases' with ⟨u, v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
      simp [u, v, ab] <;> split <;> split <;> omega
  have sum := Int.add_le_add (abs_cube (fun x => r x * f x))
    (abs_cube (fun x => i x * f x))
  rw [←cube_add] at sum
  simp only [point] at sum
  have bound : ab re + ab im ≤ 2^n * 3^slots.length :=
    Int.le_trans sum (envelope slots)
  have cross := Int.mul_nonneg (a := ab re) (b := ab im)
    (by unfold ab; split <;> omega) (by unfold ab; split <;> omega)
  have square (x : Int) : ab x * ab x = x*x := by
    unfold ab
    split
    · exact Int.neg_mul_neg _ _
    · rfl
  have pos (x : Int) : 0 ≤ ab x := by unfold ab; split <;> omega
  have h := Int.mul_self_le_mul_self (Int.add_nonneg (pos re) (pos im)) bound
  rw [Int.add_mul, Int.mul_add, Int.mul_add, square, square, Int.mul_comm (ab im)] at h
  change re*re+im*im ≤ _
  omega

set_option exponentiation.threshold 5000 in
theorem fixed_wide : 2^2269 * 3^649 * 3^649 < (2:Nat)^4327 := by decide
#print axioms envelope
#print axioms return_bound
#print axioms fixed_wide
end TwoPhaseAffineReturn
