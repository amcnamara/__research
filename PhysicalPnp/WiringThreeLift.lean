import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Lift a prescribed solution of integer affine rows from modulo three to
modulo nine. The coefficients can be negative and the sparse row list can
contain repeated variables or an empty support. Successive modular refinement
for regular exact systems appears in J. D. Dixon, Numerische Mathematik 40
(1982), https://doi.org/10.1007/BF01459082. -/
namespace PhysicalPnp.WiringThreeLift

structure Row (V : Type*) where
  terms : List (V × ℤ)
  rhs : ℤ
  deriving Repr, DecidableEq

def linear [Ring R] : List (V × ℤ) → (V→R) → R
  | [],_=>0
  | (i,c)::tail,x=>(c : R)*x i+linear tail x

def Holds [Ring R] (rs : List (Row V)) (x : V→R) : Prop :=
  ∀ r∈rs,linear r.terms x=(r.rhs:R)

instance [Ring R] [DecidableEq R] (rs : List (Row V)) (x : V→R) : Decidable (Holds rs x) := by
  unfold Holds;infer_instance

def digit (x : ZMod 3) : ℤ := x.val

/-- Split and combine canonical base-three digits. The functions are total
at every residue, including residues six, seven and eight. -/
def low (y : ZMod 9) : ZMod 3 := y.val
def high (y : ZMod 9) : ZMod 3 := ((y.val/3 : ℕ):ZMod 3)
def join (a t : ZMod 3) : ZMod 9 := ((digit a+3*digit t : ℤ):ZMod 9)

@[simp] theorem low_join : ∀a t,low (join a t)=a := by decide +kernel
@[simp] theorem high_join : ∀a t,high (join a t)=t := by decide +kernel
@[simp] theorem join_split : ∀y,join (low y) (high y)=y := by decide +kernel

def extension (a t : V→ZMod 3) (i : V) := join (a i) (t i)

def defect (r : Row V) (a : V→ZMod 3) : ℤ := r.rhs-linear r.terms (digit ∘ a)

def correction (r : Row V) (a : V→ZMod 3) : Row V := ⟨r.terms,defect r a/3⟩

def residual (rs : List (Row V)) (a : V→ZMod 3) := rs.map (fun r=>correction r a)

theorem cast_linear [Ring R] (ts : List (V×ℤ)) (f : V→ℤ) :
    ((linear ts f : ℤ):R)=linear ts (fun i=>(f i:R)) := by
  induction ts with
  | nil=>simp [linear]
  | cons p xs ih=>rcases p with ⟨i,c⟩;simp [linear,ih]

private theorem digit_linear (ts : List (V×ℤ)) (a : V→ZMod 3) :
    ((linear ts (digit ∘ a) : ℤ):ZMod 3)=linear ts a := by
  simp only [cast_linear,Function.comp_apply,digit,Int.cast_natCast,ZMod.natCast_zmod_val]

private theorem linear_shift (ts : List (V×ℤ)) (a b : V→ℤ) :
    linear ts (fun i=>a i+3*b i)=linear ts a+3*linear ts b := by
  induction ts with
  | nil=>simp [linear]
  | cons p xs ih=>rcases p with ⟨i,c⟩;simp only [linear,ih,Int.cast_id];ring

theorem defect_divisible (r : Row V) (a : V→ZMod 3)
    (ok : linear r.terms a=(r.rhs:ZMod 3)) : (3:ℤ) ∣ defect r a := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp
  rw [digit_linear,ok]

theorem row_iff (r : Row V) (a t : V→ZMod 3) (ok : linear r.terms a=(r.rhs:ZMod 3)) :
    linear r.terms (extension a t)=(r.rhs:ZMod 9) ↔
      linear r.terms t=((correction r a).rhs:ZMod 3) := by
  have shift : linear r.terms (extension a t)=
      ((linear r.terms (digit ∘ a)+3*linear r.terms (digit ∘ t):ℤ):ZMod 9) := by
    rw [←linear_shift,cast_linear];rfl
  have div := defect_divisible r a ok
  rw [shift,←digit_linear r.terms t,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
  change (9:ℤ)∣r.rhs-(linear r.terms (digit ∘ a)+3*linear r.terms (digit ∘ t)) ↔
    (3:ℤ)∣defect r a/3-linear r.terms (digit ∘ t)
  unfold defect at div ⊢
  omega

theorem extension_iff (rs : List (Row V)) (a t : V→ZMod 3) (base : Holds rs a) :
    Holds rs (extension a t) ↔ Holds (residual rs a) t := by
  constructor
  · rintro pass _ mem
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem
    exact (row_iff r a t (base r hr)).mp (pass r hr)
  · intro pass r hr
    exact (row_iff r a t (base r hr)).mpr (pass _ (List.mem_map_of_mem hr))

theorem recovers (a : V→ZMod 3) (y : V→ZMod 9) (same : ∀i,low (y i)=a i) :
    extension a (high ∘ y)=y := by
  funext i
  rw [extension,←same i,Function.comp_apply,join_split]

/-- The correction digit is unique for every physical mod-nine point in the fiber. -/
def fiberEquiv (rs : List (Row V)) (a : V→ZMod 3) (base : Holds rs a) :
    {t : V→ZMod 3 // Holds (residual rs a) t} ≃
      {y : V→ZMod 9 // Holds rs y ∧ ∀i,low (y i)=a i} where
  toFun t := ⟨extension a t.val,(extension_iff rs a t base).mpr t.property,fun _=>low_join ..⟩
  invFun y := ⟨high ∘ y.val,(extension_iff rs a _ base).mp (by
    rw [recovers a y.val y.property.2];exact y.property.1)⟩
  left_inv t := Subtype.ext (funext (fun i=>high_join (a i) (t.val i)))
  right_inv y := Subtype.ext (recovers a y.val y.property.2)

theorem lift_iff (rs : List (Row V)) (a : V→ZMod 3) (base : Holds rs a) :
    (∃y : V→ZMod 9,Holds rs y ∧ ∀i,low (y i)=a i) ↔ ∃t : V→ZMod 3,Holds (residual rs a) t := by
  let E:=fiberEquiv rs a base
  exact ⟨fun ⟨y,h⟩=>⟨(E.symm ⟨y,h⟩).val,(E.symm ⟨y,h⟩).property⟩,
    fun ⟨t,h⟩=>⟨(E ⟨t,h⟩).val,(E ⟨t,h⟩).property⟩⟩

def projection : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) _

theorem projection_eq (y : ZMod 9) : projection y=low y := rfl

private theorem linear_map [Ring R] [Ring S] (h : R→+*S) (ts : List (V×ℤ)) (x : V→R) :
    h (linear ts x)=linear ts (h ∘ x) := by
  induction ts with
  | nil=>simp [linear]
  | cons p xs ih=>rcases p with ⟨i,c⟩;simp [linear,ih]

theorem project (rs : List (Row V)) (y : V→ZMod 9) (ok : Holds rs y) : Holds rs (low ∘ y) := by
  intro r hr
  rw [show low ∘ y=projection ∘ y from rfl,←linear_map,ok r hr,map_intCast]

theorem all_iff (rs : List (Row V)) :
    (∃ y : V→ZMod 9,Holds rs y) ↔ ∃ a : V→ZMod 3,Holds rs a ∧ ∃t : V→ZMod 3,Holds (residual rs a) t := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨low ∘ y,project rs y h,(lift_iff rs _ (project rs y h)).mp ⟨y,h,fun _=>rfl⟩⟩
  · rintro ⟨a,h,t,pass⟩
    exact ⟨_,(extension_iff rs a t h).mpr pass⟩

def ofMatrix (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m→ℤ) : List (Row (Fin n)) :=
  List.ofFn (fun i=>⟨List.ofFn (fun j=>(j,A i j)),b i⟩)

private theorem linear_sum [Ring R] (xs : List (V×ℤ)) (x : V→R) :
    linear xs x=(xs.map (fun p=>(p.2:R)*x p.1)).sum := by
  induction xs with
  | nil=>rfl
  | cons p ts ih=>rcases p with ⟨i,c⟩;simp [linear,ih]

theorem matrix_iff [Ring R] (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m→ℤ) (x : Fin n→R) :
    Holds (ofMatrix A b) x ↔ ∀i,(∑ j,(A i j:R)*x j)=(b i:R) := by
  simp only [Holds,ofMatrix,List.mem_ofFn,Set.mem_range,forall_exists_index]
  constructor
  · intro ok i
    simpa [linear_sum,List.map_ofFn,List.sum_ofFn,Function.comp_def] using ok _ i rfl
  · rintro ok _ i rfl
    simpa [linear_sum,List.map_ofFn,List.sum_ofFn,Function.comp_def] using ok i

end PhysicalPnp.WiringThreeLift
