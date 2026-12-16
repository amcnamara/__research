import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Basic

namespace SecondEvaluation

/-- Bits stand for whole blocks, not the individual permissions in one
block. Functions may take values in any field. Only subtraction is used. -/
def Cube : ℕ → Type
  | 0 => Unit
  | m+1 => Bool × Cube m

variable {K : Type*} [AddCommGroup K]

def side {m : ℕ} (f : Cube (m+1) → K) (b : Bool) (x : Cube m) : K :=
  f (b,x)

open scoped Classical

noncomputable def W : (m : ℕ) → (Cube m → K) → ℕ
  | 0,f => if f () = 0 then 0 else 1
  | m+1,f => W m (side f false) + W m (side f true)

def Δ {m : ℕ} (f : Cube (m+1) → K) (x : Cube m) : K :=
  side f true x - side f false x

/-- Multilinear degree at most d by the decomposition f₀ + b Δf.
If the difference vanishes only f₀ needs checking. -/
def low : (m : ℕ) → (Cube m → K) → ℕ → Prop
  | 0,_,_ => True
  | m+1,f,d => low m (side f false) d ∧
    ((∀ x, Δ f x = 0) ∨ 0 < d ∧ low m (Δ f) (d-1))

theorem weight_sub (m : ℕ) (f g : Cube m → K) :
    W m (fun x => f x - g x) ≤ W m f + W m g := by
  induction m with
  | zero =>
    by_cases hf : f () = 0
    · by_cases hg : g () = 0
      · simp [W,hf,hg]
      · simp [W,hf,hg]
    · simp [W,hf]
      split <;> omega
  | succ m ih =>
    have h0 := ih (side f false) (side g false)
    have h1 := ih (side f true) (side g true)
    rw [W,W,W]
    refine le_trans (Nat.add_le_add h0 h1) ?_
    omega

theorem distance (m : ℕ) (f : Cube m → K) (d : ℕ) (deg : low m f d)
    (nz : ∃ x, f x ≠ 0) : 2^(m-d) ≤ W m f := by
  induction m generalizing d with
  | zero =>
    obtain ⟨x,h⟩ := nz
    have hx : x = () := by cases x; rfl
    rw [hx] at h
    simp [W,h]
  | succ m ih =>
    rw [low] at deg
    by_cases diff : ∃ x, Δ f x ≠ 0
    · have hd := deg.2.resolve_left (fun a => diff.elim (fun x e => e (a x)))
      have bound := ih _ _ hd.2 diff
      have cnt := weight_sub m (side f true) (side f false)
      rw [W,show m+1-d=m-(d-1) by omega,Nat.add_comm (W m _)]
      exact le_trans bound cnt
    · have eq : side f true = side f false := by
        funext x
        exact sub_eq_zero.mp (by_contradiction fun h => diff ⟨x,h⟩)
      have small : ∃ x, side f false x ≠ 0 := by
        obtain ⟨x,hx⟩ := nz
        obtain ⟨b,x⟩ : Bool × Cube m := x
        cases b
        · exact ⟨x,hx⟩
        · rw [← eq]
          exact ⟨x,hx⟩
      have bound := ih _ d deg.1 small
      rw [W,eq]
      have h : 2^(m+1-d) ≤ (2:ℕ)^(m-d+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at h
      omega

def blank : (m : ℕ) → Cube m
  | 0 => ()
  | m+1 => (false,blank m)

theorem vanishes (m : ℕ) (f : Cube m → K) (h : ∀ x, f x = 0) :
    W m f = 0 := by
  induction m with
  | zero => simp [W,h]
  | succ m ih => rw [W, ih (side f false) (fun _ => h _), ih (side f true) (fun _ => h _)]

theorem only_blank (m : ℕ) (f : Cube m → K) (h : ∀ x, x ≠ blank m → f x = 0) :
    W m f ≤ 1 := by
  induction m with
  | zero => simp [W]; split <;> omega
  | succ m ih =>
    rw [W,vanishes m (side f true) (fun x => h (true,x) (by intro he; cases he))]
    exact ih _ (fun x hx => h (false,x) (fun e => hx (congrArg (@Prod.snd Bool (Cube m)) e)))

theorem insert_some (d : ℕ) (f : Cube (d+1) → K) (deg : low _ f d)
    (start : f (blank _) ≠ 0) : ∃ x, x ≠ blank (d+1) ∧ f x ≠ 0 := by
  by_contra bad
  have w := only_blank _ f (fun x hx => by_contradiction (fun h => bad ⟨x,hx,h⟩))
  have gap := distance _ f d deg ⟨_,start⟩
  rw [show d+1-d=1 by omega,Nat.pow_one] at gap
  omega

#print axioms distance
#print axioms insert_some

end SecondEvaluation
