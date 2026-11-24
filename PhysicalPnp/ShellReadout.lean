import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Binary records on the surface lattice of a three-dimensional cube.
The edge length is `n+1` unit bonds. A synchronous controller can inspect its
own and edge-adjacent shell sites. Site- and time-dependent rules, common
preloads, and arbitrary local state alphabets are allowed in the lower bound. -/

namespace PhysicalPnp.ShellReadout

abbrev Axis (n : ℕ) := Fin (n+2)
abbrev Point (n : ℕ) := Axis n × Axis n × Axis n

def Interior (n : ℕ) (p : Point n) : Prop :=
  (0 < p.1.val ∧ p.1.val < n+1) ∧
  (0 < p.2.1.val ∧ p.2.1.val < n+1) ∧
  (0 < p.2.2.val ∧ p.2.2.val < n+1)

instance (n : ℕ) : DecidablePred (Interior n) := fun p => by unfold Interior; infer_instance

abbrev Site (n : ℕ) := {p : Point n // ¬ Interior n p}
abbrev Record (n : ℕ) := Site n → Bool

private def liftCoord (i : Fin n) : Axis n := ⟨i.val+1,by omega⟩

private def interiorEquiv (n : ℕ) : {p : Point n // Interior n p} ≃ Fin n × Fin n × Fin n where
  toFun p := (⟨p.1.1.val-1,by have := p.2.1; omega⟩,
    ⟨p.1.2.1.val-1,by have := p.2.2.1; omega⟩,⟨p.1.2.2.val-1,by have := p.2.2.2; omega⟩)
  invFun p := ⟨(liftCoord p.1,liftCoord p.2.1,liftCoord p.2.2),by
    simp only [Interior,liftCoord]
    have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt
    omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; change _ - 1 + 1 = _; have := p.2.1; omega
    · apply Prod.ext
      · apply Fin.ext; change _ - 1 + 1 = _; have := p.2.2.1; omega
      · apply Fin.ext; change _ - 1 + 1 = _; have := p.2.2.2; omega
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext; simp [liftCoord]
    · apply Prod.ext <;> apply Fin.ext <;> simp [liftCoord]

theorem site_count (n : ℕ) : Fintype.card (Site n) = 6*(n+1)^2+2 := by
  rw [Fintype.card_subtype_compl,Fintype.card_congr (interiorEquiv n)]
  simp only [Point,Axis,Fintype.card_prod,Fintype.card_fin]
  rw [show (n+2)*((n+2)*(n+2)) = 6*(n+1)^2+2+n*(n*n) by ring,Nat.add_sub_cancel]

theorem record_count (n : ℕ) : Fintype.card (Record n) = 2^(6*(n+1)^2+2) := by
  simp only [Record,Fintype.card_fun,Fintype.card_bool,site_count]

def edge (i : Axis n) : Site n := ⟨(i,0,0),by simp [Interior]⟩
def origin (n : ℕ) : Site n := edge 0
def far (n : ℕ) : Site n := edge (Fin.last (n+1))

theorem edge_injective (n : ℕ) : Function.Injective (edge (n:=n)) :=
  fun _ _ h => congrArg (fun p : Site n => p.1.1) h

theorem far_ne_origin (n : ℕ) : far n ≠ origin n := by
  intro h
  have bad := congrArg (fun p : Site n => p.1.1.val) h
  change n+1 = 0 at bad
  omega

/-- Ambient Manhattan distance. Distance one on the shell is precisely a
single axial lattice bond between shell sites. -/
def dist (p q : Site n) : ℕ := Nat.dist p.val.1.val q.val.1.val +
  Nat.dist p.val.2.1.val q.val.2.1.val + Nat.dist p.val.2.2.val q.val.2.2.val

@[simp] theorem dist_self (p : Site n) : dist p p = 0 := by simp [dist]
@[simp] theorem dist_edge (i j : Axis n) : dist (edge i) (edge j) = Nat.dist i.val j.val := by
  simp [dist,edge]

theorem dist_triangle (p q s : Site n) : dist p s ≤ dist p q + dist q s := by
  have hx := Nat.dist.triangle_inequality p.val.1.val q.val.1.val s.val.1.val
  have hy := Nat.dist.triangle_inequality p.val.2.1.val q.val.2.1.val s.val.2.1.val
  have hz := Nat.dist.triangle_inequality p.val.2.2.val q.val.2.2.val s.val.2.2.val
  unfold dist
  omega

@[simp] theorem end_distance (n : ℕ) : dist (origin n) (far n) = n+1 := by
  simp [origin,far,Nat.dist_zero_left]

structure Controller (n : ℕ) (Q : Type*) where
  load : Site n → Bool → Q
  update : ℕ → (Site n → Q) → Site n → Q
  nearest : ∀ t u v s, (∀ p, dist s p ≤ 1 → u p = v p) → update t u s = update t v s
  observe : Q → Bool

def Controller.run (P : Controller n Q) (x : Record n) : ℕ → Site n → Q
  | 0, p => P.load p (x p)
  | t+1, p => P.update t (P.run x t) p

def Controller.read (P : Controller n Q) (x : Record n) (t : ℕ) := P.observe (P.run x t (origin n))

theorem cone (P : Controller n Q) (x y : Record n) (t : ℕ) (s : Site n)
    (same : ∀ v, dist s v ≤ t → x v = y v) : P.run x t s = P.run y t s := by
  induction t generalizing s with
  | zero => exact congrArg (P.load s) (same s (by simp))
  | succ t ih =>
    apply P.nearest
    intro p bond
    apply ih
    intro v close
    apply same
    have h := dist_triangle s p v
    omega

/-- Changing only site `p` cannot affect even the complete private state of
the observer before its distance in unit bonds. -/
theorem before_site (P : Controller n Q) (x y : Record n) (s p : Site n) (t : ℕ)
    (elsewhere : ∀ v, v ≠ p → x v = y v) (early : t < dist s p) :
    P.run x t s = P.run y t s := by
  apply cone
  intro v hv
  apply elsewhere
  rintro rfl
  omega

def mix (x : Record n) (v : Site n) : Bool :=
  if v = origin n then x v ^^ x (far n) else x v

theorem mix_twice (x : Record n) : mix (mix x) = x := by
  funext v
  by_cases h : v = origin n
  · subst v
    simp only [mix,if_pos rfl,if_neg (far_ne_origin _)]
    cases x (origin n) <;> cases x (far n) <;> rfl
  · simp [mix,h]

/-- A shear on two bits is a permutation of all binary shell records. -/
def encoding (n : ℕ) : Equiv.Perm (Record n) := ⟨mix,mix,mix_twice,mix_twice⟩

theorem decode_origin (x : Record n) :
    (encoding n).symm x (origin n) = (x (origin n) ^^ x (far n)) := by simp [encoding,mix]

/-- A correct decoder for the origin bit of every encoded record has to wait
for the opposite end of the edge, regardless of its local state space. -/
theorem mixed_lower (P : Controller n Q) (t : ℕ)
    (correct : ∀ x : Record n, P.read (encoding n x) t = x (origin n)) : n+1 ≤ t := by
  by_contra! early
  let a : Record n := fun _ => false
  let b : Record n := fun v => decide (v=far n)
  have agree := before_site P a b (origin n) (far n) t (fun v hv => by simp [a,b,hv]) (by simpa using early)
  have dec (w : Record n) : P.read w t = (w (origin n) ^^ w (far n)) := by
    simpa only [Equiv.apply_symm_apply,decode_origin] using correct ((encoding n).symm w)
  have answers : P.read a t = P.read b t := congrArg P.observe agree
  rw [dec,dec] at answers
  simp [a,b,Ne.symm (far_ne_origin n)] at answers

end PhysicalPnp.ShellReadout
