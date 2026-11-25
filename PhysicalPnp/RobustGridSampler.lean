import PhysicalPnp.CubeFaceZero
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Uniform rational sampling for a root versus unit-residual-gap promise.
The input and output carry their ordinary maximum-coordinate metrics. Each
coordinate is rounded to its nearest grid integer; ties go upwards. -/
namespace PhysicalPnp.RobustGridSampler

open CubeFaceZero (Cube)
variable {d c m : ℕ}

abbrev Grid (d m : ℕ) := Fin d→Fin (m+1)
abbrev Ordinal (d m : ℕ) := Fin ((m+1)^d)

def vertex (j : Ordinal d m) : Grid d m :=
  let v:=Vector.ofFn (finFunctionFinEquiv.symm j);v.get

theorem vertex_eq (j : Ordinal d m) : vertex j=finFunctionFinEquiv.symm j := by
  funext i;change (Vector.ofFn (finFunctionFinEquiv.symm j))[i.val]=_;simp

theorem covers (q : Grid d m) : vertex (finFunctionFinEquiv q)=q := by rw [vertex_eq,Equiv.symm_apply_apply]

theorem count (d m : ℕ) : Fintype.card (Grid d m)=(m+1)^d := by simp [Grid]

def coordinate (q : Grid d m) (i : Fin d) : ℚ := (q i).val/m

noncomputable def point (hm : 0<m) (q : Grid d m) : Cube d :=
  ⟨fun i=>(q i).val/(m:ℝ),fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),fun i=>
    (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)).mpr (by simpa using (show ((q i).val:ℝ)≤m by exact_mod_cast Nat.le_of_lt_succ (q i).isLt))⟩

theorem rational_point (hm : 0<m) (q : Grid d m) (i : Fin d) : ((coordinate q i : ℚ):ℝ)=(point hm q).val i := by
  simp [coordinate,point]

private theorem snap_lt {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) (m : ℕ) : ⌊(m:ℝ)*x+1/2⌋₊<m+1 := by
  have xnon : 0≤x:=hx.1
  have lo : 0≤(m:ℝ)*x+1/2 := by positivity
  have hi := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg m : (0:ℝ)≤m)
  apply (Nat.floor_lt lo).mpr;push_cast;linarith

noncomputable def nearest (m : ℕ) (x : Cube d) : Grid d m :=
  fun i=>⟨⌊(m:ℝ)*x.val i+1/2⌋₊,snap_lt ⟨x.2.1 i,x.2.2 i⟩ m⟩

theorem distance (hm : 0<m) (x : Cube d) : dist (point hm (nearest m x)) x≤1/(2*m) := by
  have mp : (0:ℝ)<m:=by exact_mod_cast hm
  apply (dist_pi_le_iff (by positivity : (0:ℝ)≤1/(2*m))).mpr
  intro i
  change |(⌊(m:ℝ)*x.val i+1/2⌋₊:ℝ)/m-x.val i|≤1/(2*m)
  have xnon : 0≤x.val i:=x.2.1 i
  have pos : 0≤(m:ℝ)*x.val i+1/2 := by positivity
  have lo:=Nat.floor_le pos
  have hi:=Nat.lt_floor_add_one ((m:ℝ)*x.val i+1/2)
  rw [show (1:ℝ)/(2*m)=(1/2)/(m:ℝ) by ring,div_sub' mp.ne',abs_div,abs_of_pos mp,
    div_le_div_iff_of_pos_right mp]
  apply abs_le.mpr;constructor <;> nlinarith

abbrev Oracle (d c m : ℕ) := Grid d m→Vector ℚ c

def pass (v : Vector ℚ c) := (List.finRange c).all fun i=>decide (|v.get i|≤1/2)

theorem pass_iff (v : Vector ℚ c) : pass v=true ↔ ∀i,|v.get i|≤1/2 := by simp [pass]

def find (A : Oracle d c m) : Option (Ordinal d m) :=
  (List.finRange ((m+1)^d)).find? (fun j=>pass (A (vertex j)))

theorem find_iff (A : Oracle d c m) : (find A).isSome=true ↔ ∃q,pass (A q)=true := by
  simp only [find,List.find?_isSome,List.mem_finRange,true_and]
  exact ⟨fun ⟨j,h⟩=>⟨_,h⟩,fun ⟨q,h⟩=>⟨finFunctionFinEquiv q,by rwa [covers]⟩⟩

theorem found (A : Oracle d c m) (j : Ordinal d m) (h : find A=some j) : ∀i,|(A (vertex j)).get i|≤1/2 :=
  (pass_iff _).mp (List.find?_some (p:=fun k=>pass (A (vertex k))) h)

def Accurate (hm : 0<m) (f : Cube d→Fin c→ℝ) (A : Oracle d c m) : Prop :=
  ∀q i,|((A q).get i:ℝ)-f (point hm q) i|≤1/8

def Root (f : Cube d→Fin c→ℝ) : Prop := ∃x,f x=0
/-- Equivalent, for a nonempty output index, to residual norm at least one. -/
def Gap (f : Cube d→Fin c→ℝ) : Prop := ∀x,∃i,1≤|f x i|

/-- The nearest grid sample to an actual zero has every *reported* component
within 3/8 of zero. Only `m ≥ 2K` subdivisions are needed. -/
theorem yes_sample (hm : 0<m) {K : NNReal} (f : Cube d→Fin c→ℝ) (lip : LipschitzWith K f)
    (fine : 2*(K:ℝ)≤m) (A : Oracle d c m) (accurate : Accurate hm f A) {x : Cube d} (zero : f x=0) :
    ∀i,|(A (nearest m x)).get i|≤3/8 := by
  intro i
  let q:=nearest m x
  have spread:= (dist_le_pi_dist (f (point hm q)) (f x) i).trans (lip.dist_le_mul _ _)
  rw [zero,Pi.zero_apply,Real.dist_eq,sub_zero] at spread
  have rate : (K:ℝ)*(1/(2*m))≤1/4 := by
    rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ)<2*m)];linarith
  have true_:=spread.trans ((mul_le_mul_of_nonneg_left (distance hm x) K.coe_nonneg).trans rate)
  have near:=accurate q i
  have bound : |((A q).get i:ℝ)|≤3/8 := by
    calc
      _ = |(((A q).get i:ℝ)-f (point hm q) i)+f (point hm q) i| := by congr 1;ring
      _ ≤ _ := abs_add_le ..
      _ ≤ _ := by linarith
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast;exact bound

theorem no_sample (hm : 0<m) (f : Cube d→Fin c→ℝ) (A : Oracle d c m) (accurate : Accurate hm f A)
    (gap : Gap f) (q : Grid d m) : ∃i,(7/8:ℚ)≤|(A q).get i| := by
  obtain ⟨i,big⟩:=gap (point hm q)
  have err:=accurate q i
  have diff:=abs_abs_sub_abs_le_abs_sub ((A q).get i:ℝ) (f (point hm q) i)
  have b : (7/8:ℝ)≤|((A q).get i:ℝ)| := by have := (abs_le.mp (diff.trans err)).1;linarith
  refine ⟨i,(Rat.cast_le (K:=ℝ)).mp ?_⟩
  push_cast;exact b

theorem finds_root (hm : 0<m) {K : NNReal} (f : Cube d→Fin c→ℝ) (lip : LipschitzWith K f)
    (fine : 2*(K:ℝ)≤m) (A : Oracle d c m) (accurate : Accurate hm f A) (root : Root f) : (find A).isSome=true := by
  obtain ⟨x,zero⟩:=root
  exact (find_iff A).mpr ⟨nearest m x,(pass_iff _).mpr (fun i=>(yes_sample hm f lip fine A accurate zero i).trans (by norm_num))⟩

theorem rejects_gap (hm : 0<m) (f : Cube d→Fin c→ℝ) (A : Oracle d c m) (accurate : Accurate hm f A) (gap : Gap f) : find A=none := by
  apply Option.isNone_iff_eq_none.mp
  cases result:find A with
  | none=>rfl
  | some j=>
    obtain ⟨i,large⟩:=no_sample hm f A accurate gap (vertex j)
    have small:=found A j result i
    exfalso;linarith

theorem promised (hm : 0<m) {K : NNReal} (f : Cube d→Fin c→ℝ) (lip : LipschitzWith K f)
    (fine : 2*(K:ℝ)≤m) (A : Oracle d c m) (accurate : Accurate hm f A) (promise_ : Root f ∨ Gap f) :
    (find A).isSome=true ↔ Root f := by
  refine ⟨fun h=>promise_.resolve_right (fun g=>?_),finds_root hm f lip fine A accurate⟩
  rw [rejects_gap hm f A accurate g] at h;contradiction

end PhysicalPnp.RobustGridSampler
