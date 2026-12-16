import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Dual simulation of the two passes on unfinished clauses.

J indexes clauses, I the products including the empty product, R the smaller products.
The hand application takes A to be the algebra of functions of the unassigned bits.
E is the space of final lines obtainable at a fixed polynomial calculus degree.
It need not be an ideal. The two smaller spaces control which lines may
be multiplied. No functional separating the axiom space is given to the reader.
-/

namespace Unfinished.Ceiling
noncomputable section
variable {k A I J R : Type} [Field k] [CommRing A] [Algebra k A]

abbrev V (k I : Type) := I → k
abbrev Dual (k A : Type) [Field k] [CommRing A] [Algebra k A] := A →ₗ[k] k

def photo (f : Dual k A) (p : I → A) : V k I := fun i => f (p i)

def reflects (E : Subspace k A) (p : I → A) (F : Set (V k I)) : Prop :=
  ∀ f ∈ E.dualAnnihilator, photo f p ∈ F

/-- Multiplying by c need only be legal on the specified small lines.
    The dual of multiplication can then be extended back to a functional
    which kills the entire proof space, with agreement on the small lines. -/
theorem extend {E L : Subspace k A} {c : A}
    (legal : ∀ x ∈ E, x ∈ L → c*x ∈ E)
    {f : Dual k A} (hf : f ∈ E.dualAnnihilator) :
    ∃ g ∈ E.dualAnnihilator, ∀ x ∈ L, g x = f (c*x) := by
  have z : f.comp (LinearMap.mul k A c) ∈ (E ⊓ L).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    exact fun x hx => (Submodule.mem_dualAnnihilator f).mp hf _ (legal _ hx.1 hx.2)
  rw [Subspace.dualAnnihilator_inf_eq] at z
  obtain ⟨g,hg,h,hh,e⟩ := Submodule.mem_sup.mp z
  refine ⟨g,hg,fun x hx => ?_⟩
  have t : g x + h x = f (c*x) := LinearMap.congr_fun e x
  rwa [(Submodule.mem_dualAnnihilator h).mp hh x hx, add_zero] at t

structure Scheme (I J R : Type) where
  lower : R → I
  next : J → R → I

def sat (a : Scheme I J R) : ℕ → Set (V k I) → Set (V k I)
  | 0, U => U
  | n+1, U => {v | v ∈ sat a n U ∧
      ∀ j, ∃ w ∈ sat a n U, ∀ r, w (a.lower r) = v (a.next j r)}

structure Split (k A I J : Type) where
  lit : Bool → A
  bit : J → A
  keep : Bool → I → k
  check : Bool → Set I

variable (a : Scheme I J R) (s : Split k A I J) (E L M : Subspace k A)
  (p q : I → A)

/-- Conditions verified by the partial products at one variable.
    The premises on E are just allowable single-bit multiplication,
    allowable clause multiplication and the rows that expire at this bit. -/
structure Valid : Prop where
  sum : s.lit false + s.lit true = 1
  current : ∀ i, p i ∈ L
  future : ∀ i, q i ∈ L
  small : ∀ b r, s.lit b * p (a.lower r) ∈ M
  insert : ∀ j r, p (a.next j r) = s.bit j * p (a.lower r)
  tick : ∀ b i, s.lit b * q i = s.keep b i • (s.lit b * p i)
  expire : ∀ b i, i ∈ s.check b → s.lit b * p i ∈ E
  allowBit : ∀ b x, x ∈ E → x ∈ L → s.lit b * x ∈ E
  allowClause : ∀ j x, x ∈ E → x ∈ M → s.bit j * x ∈ E

def step (b : Bool) (v : V k I) : V k I := fun i => s.keep b i * v i

def fork (F K : Set (V k I)) (b : Bool) : Set (V k I) :=
  {v | v ∈ F ∧ (∀ i ∈ s.check b, v i = 0) ∧ step s b v ∈ K}

def branch (n : ℕ) (F K : Set (V k I)) (b : Bool) : Set (V k I) :=
  sat a n (fork s F K b)

def forward (n : ℕ) (F : Set (V k I)) : Set (V k I) :=
  {v | ∃ x ∈ branch a s n F Set.univ false, ∃ y ∈ branch a s n F Set.univ true,
    step s false x + step s true y = v}

def backward (n : ℕ) (F K : Set (V k I)) : Set (V k I) :=
  {v | ∃ x ∈ branch a s n F K false, ∃ y ∈ branch a s n F K true, x+y = v}

def piece (b : Bool) (f : Dual k A) : V k I :=
  fun i => f (s.lit b * p i)

variable {a s E L M p q} {F K : Set (V k I)} {f : Dual k A}

theorem follows (v : Valid a s E L M p q) (f : Dual k A)
    (b : Bool) (i : I) :
    step s b (piece s p b f) i = f (s.lit b * q i) := by
  rw [v.tick, map_smul]
  rfl

theorem allBranches (v : Valid a s E L M p q) (left : reflects E p F)
    (right : reflects E q K) (n : ℕ) (b : Bool) (hf : f ∈ E.dualAnnihilator) :
    piece s p b f ∈ branch a s n F K b := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,hg,h⟩ := extend (v.allowBit b) hf
    have ex : photo g p = piece s p b f := funext fun i => h _ (v.current i)
    have ey : photo g q = step s b (piece s p b f) :=
      funext fun i => (h _ (v.future i)).trans (follows v f b i).symm
    exact ⟨ex ▸ left g hg, fun i hi =>
      (Submodule.mem_dualAnnihilator f).mp hf _ (v.expire b i hi), ey ▸ right g hg⟩
  | succ n ih =>
    refine ⟨ih hf, fun j => ?_⟩
    obtain ⟨g,hg,h⟩ := extend (v.allowClause j) hf
    refine ⟨piece s p b g, ih hg, fun r => ?_⟩
    unfold piece
    rw [h _ (v.small b r), v.insert, mul_left_comm (s.bit j)]

theorem next (v : Valid a s E L M p q) (left : reflects E p F) (n : ℕ) :
    reflects E q (forward a s n F) := by
  intro f hf
  have both := allBranches (f:=f) v left (K:=Set.univ) (fun _ _ => Set.mem_univ _) n
  refine ⟨piece s p false f, both false hf, piece s p true f, both true hf, ?_⟩
  funext i
  rw [Pi.add_apply, follows v f, follows v f, ← map_add, ← add_mul, v.sum, one_mul]
  rfl

theorem prev (v : Valid a s E L M p q) (left : reflects E p F)
    (right : reflects E q K) (n : ℕ) : reflects E p (backward a s n F K) := by
  intro f hf
  have both := allBranches (f:=f) v left right n
  refine ⟨piece s p false f, both false hf, piece s p true f, both true hf, ?_⟩
  funext i
  rw [Pi.add_apply]
  unfold piece
  rw [← map_add, ← add_mul, v.sum, one_mul]
  rfl

variable (a E L M)

inductive Recorded : (I → A) → List (Split k A I J) → Prop
  | nil (p) : Recorded p []
  | cons {p q s t} : Valid a s E L M p q → Recorded q t → Recorded p (s::t)

def sweep (n : ℕ) : List (Split k A I J) → Set (V k I) → Set (V k I)
  | [], f => f
  | r::t, f => backward a r n f (sweep n t (forward a r n f))

/-- A specified prefix of bits has been substituted into the clause algebra.
    The given tests and coordinate update matrices of the passes are unchanged. -/
def pinned : List (Split k A I J) → List Bool → Prop
  | _, [] => True
  | [], _::_ => False
  | r::t, b::w => r.lit b = 1 ∧ pinned t w

/-- Actual membership test at each proposed choice, including the suffix test.
    The reader works only with the scalar vectors. -/
def accepts (n : ℕ) : List (Split k A I J) → Set (V k I) → V k I → List Bool → Prop
  | t, f, x, [] => x ∈ sweep a n t f
  | [], _, _, _::_ => False
  | r::t, f, x, b::w =>
    x ∈ branch a r n f (sweep a n t (forward a r n f)) b ∧
    accepts n t (forward a r n f) (step r b x) w

variable {a E L M} {t : List (Split k A I J)}

theorem complete (h : Recorded a E L M p t) (left : reflects E p F) (n : ℕ) :
    reflects E p (sweep a n t F) := by
  induction h generalizing F with
  | nil => exact left
  | cons v _ ih => exact prev v left (ih (next v left n)) n

theorem test (h : Recorded a E L M p t) (left : reflects E p F)
    (hf : f ∈ E.dualAnnihilator) (n : ℕ) (w : List Bool) (hw : pinned t w) :
    accepts a n t F (photo f p) w := by
  induction h generalizing w F with
  | nil =>
    cases w with
    | nil => exact left f hf
    | cons => exact False.elim hw
  | @cons p q s t v tail ih =>
    cases w with
    | nil => exact complete (.cons v tail) left n f hf
    | cons b w =>
      obtain ⟨fixed,rest⟩ := hw
      have id : piece s p b f = photo f p := by
        funext i
        simp only [piece,fixed,one_mul,photo]
      have adv : step s b (photo f p) = photo f q := by
        funext i
        rw [← id,follows v,fixed,one_mul]
        rfl
      have yes := allBranches v left (complete tail (next v left n) n) n b hf
      refine ⟨id ▸ yes, ?_⟩
      rw [adv]
      exact ih (next v left n) w rest

def start (k I : Type) : Set (V k I) := {v | ∃ c, ∀ i, v i = c}

/-- A rejected prefix forces a derivation of one after substituting that prefix.
    In the clause application, E consists of lines through degree wd+1,
    L of all polynomials through wd, M through w(d-1)+1. -/
theorem ceiling (n : ℕ) (h : Recorded a E L M (fun _ => 1) t)
    {w : List Bool} (fix : pinned t w)
    (reject : ¬accepts a n t (start k I) (fun _ => 1) w) : (1:A) ∈ E := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  by_contra nz
  let g := (f 1)⁻¹ • f
  have hg := E.dualAnnihilator.smul_mem (f 1)⁻¹ hf
  have norm : photo g (fun _ : I => 1) = fun _ => 1 := by
    funext i
    exact inv_mul_cancel₀ nz
  have first : reflects E (fun _ => 1) (start k I) := fun e _ => ⟨e 1, fun _ => rfl⟩
  apply reject
  rw [← norm]
  exact test h first hg n w fix

end
end Unfinished.Ceiling

#print axioms Unfinished.Ceiling.extend
#print axioms Unfinished.Ceiling.allBranches
#print axioms Unfinished.Ceiling.ceiling
