import Std

/-! Signed short row representations in a finite binary incidence system. -/
namespace ShortParity

abbrev Mask (n : Nat) := Fin n → Bool

def emptyMask : Mask n := fun _ => false
def sx (a b : Mask n) : Mask n := fun i => a i ^^ b i
def unitMask (j : Fin n) : Mask n := fun i => decide (i = j)
def tailMask (a : Mask (n+1)) : Mask n := fun i => a i.succ

def weight : {n : Nat} → Mask n → Nat
  | 0, _ => 0
  | _+1, a => (if a 0 then 1 else 0) + weight (tailMask a)

def dot : {n : Nat} → Mask n → Mask n → Bool
  | 0, _, _ => false
  | _+1, a, b => (a 0 && b 0) ^^ dot (tailMask a) (tailMask b)

@[simp] theorem sx_empty (a : Mask n) : sx a emptyMask = a := by
  funext i; simp [sx, emptyMask]

@[simp] theorem empty_sx (a : Mask n) : sx emptyMask a = a := by
  funext i; simp [sx, emptyMask]

@[simp] theorem sx_self (a : Mask n) : sx a a = emptyMask := by
  funext i; simp [sx, emptyMask]

theorem sx_comm (a b : Mask n) : sx a b = sx b a := by
  funext i; exact Bool.xor_comm _ _

theorem sx_assoc (a b c : Mask n) : sx (sx a b) c = sx a (sx b c) := by
  funext i; exact Bool.xor_assoc _ _ _

theorem sx_join (a b c : Mask n) : sx (sx a b) (sx b c) = sx a c := by
  funext i; simp only [sx]; cases a i <;> cases b i <;> cases c i <;> rfl

@[simp] theorem sx_twice (a b : Mask n) : sx (sx a b) b = a := by
  rw [sx_assoc, sx_self, sx_empty]

theorem eq_of_sx_empty {a b : Mask n} (h : sx a b = emptyMask) : a = b := by
  have := congrArg (fun z => sx z b) h
  simpa using this

@[simp] theorem weight_empty (n : Nat) : weight (emptyMask : Mask n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [weight, emptyMask, tailMask] using ih

theorem empty_of_weight_zero {a : Mask n} (h : weight a = 0) : a = emptyMask := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have hz : (if a 0 then 1 else 0) + weight (tailMask a) = 0 := h
    have ht := ih (a := tailMask a) (by omega)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change a 0 = false
      cases e : a 0 <;> simp_all
    · exact congrFun ht j

theorem weight_sx (a b : Mask n) : weight (sx a b) ≤ weight a + weight b := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have h := ih (tailMask a) (tailMask b)
    change (if a 0 ^^ b 0 then 1 else 0) + weight (sx (tailMask a) (tailMask b)) ≤
      ((if a 0 then 1 else 0) + weight (tailMask a)) +
      ((if b 0 then 1 else 0) + weight (tailMask b))
    cases a 0 <;> cases b 0 <;> simp <;> omega

@[simp] theorem weight_unit (j : Fin n) : weight (unitMask j) = 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · have ht : tailMask (unitMask (0 : Fin (n+1))) = emptyMask := by
        funext i; simp [unitMask, tailMask, emptyMask, Fin.succ_ne_zero]
      simp [weight, ht, unitMask]
    · have ht : tailMask (unitMask k.succ) = unitMask k := by
        funext i; simp [unitMask, tailMask]
      simp [weight, ht, unitMask, ih, Ne.symm (Fin.succ_ne_zero k)]

@[simp] theorem dot_empty (b : Mask n) : dot emptyMask b = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [dot, emptyMask, tailMask] using ih (tailMask b)

theorem dot_sx (a b c : Mask n) : dot (sx a b) c = (dot a c ^^ dot b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((a 0 ^^ b 0) && c 0) ^^ dot (sx (tailMask a) (tailMask b)) (tailMask c)) =
      (((a 0 && c 0) ^^ dot (tailMask a) (tailMask c)) ^^
      ((b 0 && c 0) ^^ dot (tailMask b) (tailMask c)))
    rw [ih]
    cases a 0 <;> cases b 0 <;> cases c 0 <;>
      cases dot (tailMask a) (tailMask c) <;> cases dot (tailMask b) (tailMask c) <;> rfl

@[simp] theorem dot_unit (j : Fin n) (b : Mask n) : dot (unitMask j) b = b j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · have ht : tailMask (unitMask (0 : Fin (n+1))) = emptyMask := by
        funext i; simp [unitMask, tailMask, emptyMask, Fin.succ_ne_zero]
      simp [dot, ht, unitMask]
    · have ht : tailMask (unitMask k.succ) = unitMask k := by
        funext i; simp [unitMask, tailMask]
      simpa [dot, ht, unitMask, tailMask, Ne.symm (Fin.succ_ne_zero k)] using ih k (tailMask b)

structure System (r n : Nat) where
  row : Fin r → Mask n
  charge : Mask r

def boundary (X : System r n) (F : Mask r) : Mask n :=
  fun v => dot F (fun i => X.row i v)

@[simp] theorem boundary_empty (X : System r n) : boundary X emptyMask = emptyMask := by
  funext v; simp [boundary, emptyMask, dot_empty]

theorem boundary_sx (X : System r n) (F H : Mask r) :
    boundary X (sx F H) = sx (boundary X F) (boundary X H) := by
  funext v; exact dot_sx _ _ _

@[simp] theorem boundary_unit (X : System r n) (j : Fin r) :
    boundary X (unitMask j) = X.row j := by
  funext v; exact dot_unit _ _

def Expansion (X : System r n) (d : Nat) : Prop :=
  ∀ F, weight F ≤ 8*d → weight F ≤ 2*weight (boundary X F)

theorem expansion_of_strict (X : System r n) (d : Nat)
    (h : ∀ F, F ≠ emptyMask → weight F ≤ 8*d → weight F < 2*weight (boundary X F)) :
    Expansion X d := by
  intro F hF
  by_cases he : F = emptyMask
  · simp [he]
  · exact Nat.le_of_lt (h _ he hF)

def Rep (X : System r n) (d : Nat) (S : Mask n) (F : Mask r) : Prop :=
  weight F ≤ 4*d ∧ boundary X F = S

def HasRep (X : System r n) (d : Nat) (S : Mask n) : Prop := ∃ F, Rep X d S F

variable {r n d : Nat} {X : System r n} {F G : Mask r} {S : Mask n}

theorem rep_unique (h : Expansion X d) (hf : Rep X d S F) (hg : Rep X d S G) : F = G := by
  have lim := weight_sx F G
  have hc := h (sx F G) (by have := hf.1; have := hg.1; omega)
  rw [boundary_sx, hf.2, hg.2, sx_self, weight_empty] at hc
  exact eq_of_sx_empty (empty_of_weight_zero (by omega))

def spin (b : Bool) : Int := if b then -1 else 1

theorem spin_xor (a b : Bool) : spin (a ^^ b) = spin a * spin b := by
  cases a <;> cases b <;> decide

noncomputable def moment (X : System r n) (d : Nat) (S : Mask n) : Int := by
  classical
  exact if h : HasRep X d S then spin (dot (Classical.choose h) X.charge) else 0

theorem moment_of_rep (h : Expansion X d) (hf : Rep X d S F) :
    moment X d S = spin (dot F X.charge) := by
  classical
  have hr : HasRep X d S := ⟨F, hf⟩
  simp only [moment, dif_pos hr]
  rw [rep_unique h (Classical.choose_spec hr) hf]

theorem moment_missing (hm : ¬HasRep X d S) : moment X d S = 0 := by
  classical
  simp [moment, hm]

theorem moment_empty (h : Expansion X d) : moment X d emptyMask = 1 := by
  have hf : Rep X d emptyMask emptyMask := ⟨by simp, boundary_empty _⟩
  rw [moment_of_rep h hf, dot_empty]; rfl

theorem rep_toggle (h : Expansion X d) (hd : 0 < d) (j : Fin r)
    (hf : Rep X d S F) (lim : weight (sx S (X.row j)) ≤ 2*d) :
    Rep X d (sx S (X.row j)) (sx F (unitMask j)) := by
  have hb : boundary X (sx F (unitMask j)) = sx S (X.row j) := by
    rw [boundary_sx, hf.2, boundary_unit]
  have hsize := weight_sx F (unitMask j)
  rw [weight_unit] at hsize
  have hc := h (sx F (unitMask j)) (by have := hf.1; omega)
  rw [hb] at hc
  exact ⟨by omega, hb⟩

theorem moment_toggle (h : Expansion X d) (hd : 0 < d) (j : Fin r)
    (lo : weight S ≤ 2*d) (hi : weight (sx S (X.row j)) ≤ 2*d) :
    moment X d (sx S (X.row j)) = moment X d S * spin (X.charge j) := by
  by_cases hm : HasRep X d S
  · obtain ⟨F, hf⟩ := hm
    rw [moment_of_rep h (rep_toggle h hd j hf hi), moment_of_rep h hf, dot_sx, dot_unit, spin_xor]
  · have hnone : ¬HasRep X d (sx S (X.row j)) := by
      rintro ⟨G, hg⟩
      have hr := rep_toggle h hd j hg (by simpa using lo)
      exact hm ⟨_, by simpa using hr⟩
    simp [moment_missing hm, moment_missing hnone]

#print axioms rep_unique
#print axioms moment_toggle

end ShortParity
