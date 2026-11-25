import PhysicalPnp.SpectralRawFormula
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! A public scalar field on a cube with one coordinate per declared Boolean
name and one vertical coordinate. Disjunction is maximum, conjunction is
minimum. An extra tautology per name separates all decoded Boolean chambers.
The robust zero on each satisfying vertical line uses the ordinary real IVT. -/
namespace PhysicalPnp.RobustWitness

open Std.Sat Set
abbrev Formula (n : ℕ) := CNF (Fin n)
abbrev Point (K : Type*) (n : ℕ) := (Fin n→K)×K

section Evaluator
variable {K : Type*} [Field K] [LinearOrder K]

def literal (l : Fin n×Bool) (r : Fin n→K) : K := if l.2 then r l.1 else 1-r l.1

def row : CNF.Clause (Fin n)→(Fin n→K)→K
  | [],_=>0
  | l::ls,r=>max (literal l r) (row ls r)

def conjunction : Formula n→(Fin n→K)→K
  | [],_=>1
  | c::cs,r=>min (row c r) (conjunction cs r)

def guards (n : ℕ) : Formula n := List.ofFn (fun i : Fin n=>[(i,true),(i,false)])
def program (F : Formula n) : Formula n := F++guards n

def score (F : Formula n) (r : Fin n→K) : K := conjunction (program F) r
def field (F : Formula n) (u : Point K n) : K := 3-4*score F u.1+2*u.2

end Evaluator

noncomputable section

def corner (s : Fin n→Bool) : Fin n→ℝ := fun i=>if s i then 1 else 0
def decode (r : Fin n→ℝ) : Fin n→Bool := fun i=>decide ((1/2:ℝ)<r i)
def Cube (u : Point ℝ n) : Prop := (∀i,u.1 i∈Icc 0 1) ∧ u.2∈Icc 0 1

theorem corner_cube (s : Fin n→Bool) {t : ℝ} (ht : t∈Icc 0 1) : Cube (corner s,t) := by
  refine ⟨fun i=>?_,ht⟩;cases h:s i <;> simp [corner,h]

private theorem row_corner (c : CNF.Clause (Fin n)) (s : Fin n→Bool) :
    row c (corner s)=if c.eval s then 1 else 0 := by
  induction c with
  | nil=>rfl
  | cons l ls ih=>
    obtain ⟨i,b⟩:=l
    cases h:s i <;> cases b <;> cases e:CNF.Clause.eval s ls <;> simp [row,literal,ih,corner,h,e]

private theorem conjunction_corner (F : Formula n) (s : Fin n→Bool) :
    conjunction F (corner s)=if F.eval s then 1 else 0 := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>cases e:c.eval s <;> cases f:CNF.eval s cs <;> simp [conjunction,row_corner,ih,e,f]

private theorem guards_true (s : Fin n→Bool) : (guards n).eval s=true := by
  apply List.all_eq_true.mpr
  intro c h
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  cases hi:s i <;> simp [hi]

theorem score_corner (F : Formula n) (s : Fin n→Bool) : score F (corner s)=if F.eval s then 1 else 0 := by
  simp [score,program,conjunction_corner,guards_true]

theorem corner_path (F : Formula n) (s : Fin n→Bool) (model : F.eval s=true) (t : ℝ) :
    field F (corner s,t)=2*t-1 := by rw [field,score_corner,model];norm_num;ring

private theorem row_decode (c : CNF.Clause (Fin n)) (r : Fin n→ℝ) (high : 1/2<row c r) : c.eval (decode r)=true := by
  induction c with
  | nil=>norm_num [row] at high
  | cons l ls ih=>
    obtain h|h:=lt_max_iff.mp high
    · obtain ⟨i,b⟩:=l
      cases b
      · have h' : ¬(1/2:ℝ)<r i := by change (1/2:ℝ)<1-r i at h;linarith
        have bit : decode r i=false:=decide_eq_false h'
        simp [bit]
      · change (1/2:ℝ)<r i at h
        have bit : decode r i=true:=decide_eq_true h
        simp [bit]
    · simp [ih h]

private theorem row_bound (F : Formula n) (r : Fin n→ℝ) (c : CNF.Clause (Fin n)) (hc : c∈F) :
    conjunction F r≤row c r := by
  induction F with
  | nil=>contradiction
  | cons d ds ih=>
    rcases List.mem_cons.mp hc with eq|tail
    · subst d;exact min_le_left ..
    · exact (min_le_right ..).trans (ih tail)

theorem decode_model (F : Formula n) (r : Fin n→ℝ) (high : 1/2<score F r) : F.eval (decode r)=true := by
  apply List.all_eq_true.mpr
  exact fun c hc=>row_decode c r (high.trans_le (row_bound (program F) r c (List.mem_append_left _ hc)))

private theorem guard_mem (i : Fin n) : [(i,true),(i,false)]∈guards n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem coordinate_margin (F : Formula n) (r : Fin n→ℝ) (i : Fin n) :
    score F r≤max (r i) (1-r i) := by
  have bound:=row_bound (program F) r _ (List.mem_append_right F (guard_mem i))
  have pos : (0:ℝ)≤max (r i) (1-r i) := by rcases le_total 0 (r i) with h|h
                                           · exact h.trans (le_max_left ..)
                                           · exact (by linarith : 0≤1-r i).trans (le_max_right ..)
  exact bound.trans (by
    change max (r i) (max (1-r i) 0)≤max (r i) (1-r i)
    exact max_le (le_max_left ..) (max_le (le_max_right ..) pos))

private theorem row_continuous (c : CNF.Clause (Fin n)) : Continuous (row (K:=ℝ) c) := by
  induction c with
  | nil=>exact continuous_const
  | cons l ls ih=>
    apply Continuous.max _ ih
    obtain ⟨i,b⟩:=l
    cases b
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_apply i

private theorem conjunction_continuous (F : Formula n) : Continuous (conjunction (K:=ℝ) F) := by
  induction F with
  | nil=>exact continuous_const
  | cons c cs ih=>exact (row_continuous c).min ih

theorem continuous (F : Formula n) : Continuous (field (K:=ℝ) F) :=
  (continuous_const.sub (continuous_const.mul ((conjunction_continuous (program F)).comp continuous_fst))).add
    (continuous_const.mul continuous_snd)

/-- Clause minima and literal maxima are nonexpansive in the maximum coordinate error. -/
theorem score_error (F : Formula n) (u v : Fin n → ℝ) {δ : ℝ} (nonneg : 0 ≤ δ)
    (coords : ∀ i, |u i - v i| ≤ δ) : |score F u - score F v| ≤ δ := by
  have literals (l : Fin n×Bool) : |literal l u-literal l v|≤δ := by
    obtain ⟨i,b⟩:=l;cases b
    · change |(1-u i)-(1-v i)|≤δ
      rw [show (1-u i)-(1-v i)=-(u i-v i) by ring,abs_neg];exact coords i
    · exact coords i
  have rows (c : CNF.Clause (Fin n)) : |row c u-row c v|≤δ := by
    induction c with
    | nil=>simpa [row] using nonneg
    | cons l ls ih=>exact (abs_max_sub_max_le_max ..).trans (max_le (literals l) ih)
  have allRows (f : Formula n) : |conjunction f u-conjunction f v|≤δ := by
    induction f with
    | nil=>simpa [conjunction] using nonneg
    | cons c cs ih=>exact (abs_min_sub_min_le_max ..).trans (max_le (rows c) ih)
  exact allRows (program F)

/-- A uniform bound in the maximum-coordinate metric, independent of the
number of names, occurrences and clauses. -/
theorem evaluation_error (F : Formula n) (u v : Point ℝ n) {δ : ℝ} (nonneg : 0≤δ)
    (coords : ∀i,|u.1 i-v.1 i|≤δ) (last : |u.2-v.2|≤δ) : |field F u-field F v|≤6*δ := by
  have score_ := score_error F u.1 v.1 nonneg coords
  obtain ⟨s₁,s₂⟩:=abs_le.mp score_;obtain ⟨t₁,t₂⟩:=abs_le.mp last
  unfold field;apply abs_le.mpr;constructor <;> linarith

/-- Each satisfying assignment supplies its own vertical sign crossing.
Only continuity along that line and the two endpoint errors are needed. -/
theorem robust_line (F : Formula n) (s : Fin n→Bool) (model : F.eval s=true) (g : Point ℝ n→ℝ)
    (continuous_ : ContinuousOn (fun t=>g (corner s,t)) (Icc 0 1))
    (left : |g (corner s,0)-field F (corner s,0)|<1)
    (right : |g (corner s,1)-field F (corner s,1)|<1) : ∃t∈Ioo (0:ℝ) 1,g (corner s,t)=0 := by
  rw [corner_path F s model] at left right
  obtain ⟨_,neg⟩:=abs_lt.mp left;obtain ⟨pos,_⟩:=abs_lt.mp right
  have h₀ : g (corner s,0)<0:=by linarith
  have h₁ : 0<g (corner s,1):=by linarith
  obtain ⟨t,⟨lo,hi⟩,zero⟩:=intermediate_value_Icc (by norm_num : (0:ℝ)≤1) continuous_ (show 0∈Icc _ _ from ⟨h₀.le,h₁.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne lo (fun eq=>h₀.ne (eq ▸ zero)),lt_of_le_of_ne hi (fun eq=>h₁.ne' (eq ▸ zero))⟩,zero⟩

/-- Even a reading with residual below one decodes to a genuine input model. -/
theorem small_residual (F : Formula n) (u : Point ℝ n) (inside : Cube u) (small : field F u<1) :
    F.eval (decode u.1)=true := by
  apply decode_model
  have ht:=inside.2.1;unfold field at small;linarith

theorem no_gap (F : Formula n) (noModel : ¬∃s,F.eval s=true) (u : Point ℝ n) (inside : Cube u) :
    1≤field F u := le_of_not_gt (fun small=>noModel ⟨_,small_residual F u inside small⟩)

/-- With error at most one half, every zero has every bit separated from
the rounding hyperplane by at least one eighth. -/
theorem chamber (F : Formula n) (u : Point ℝ n) (inside : Cube u) (small : field F u≤1/2) (i : Fin n) :
    (if decode u.1 i then (5/8:ℝ)≤u.1 i else u.1 i≤3/8) := by
  have ht:=inside.2.1;unfold field at small
  have high : (5/8:ℝ)≤score F u.1 := by linarith
  have either:=high.trans (coordinate_margin F u.1 i)
  by_cases h:(1/2:ℝ)<u.1 i
  · have bit : decode u.1 i=true:=decide_eq_true h
    simp only [bit,ite_true];rwa [max_eq_left (by linarith)] at either
  · have bit : decode u.1 i=false:=decide_eq_false h
    simp only [bit,Bool.false_eq_true,ite_false];rw [max_eq_right (by linarith)] at either;linarith

theorem robust_iff (F : Formula n) (g : Point ℝ n→ℝ) (cont : ContinuousOn g {u | Cube u})
    (close : ∀u,Cube u → |g u-field F u|<1) : (∃u,Cube u ∧ g u=0) ↔ ∃s,F.eval s=true := by
  constructor
  · rintro ⟨u,inside,zero⟩
    have e:=close u inside;rw [zero,zero_sub,abs_neg] at e
    exact ⟨_,small_residual F u inside (lt_of_le_of_lt (le_abs_self _) e)⟩
  · rintro ⟨s,model⟩
    have line : ContinuousOn (fun t=>g (corner s,t)) (Icc 0 1) :=
      cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h=>corner_cube s h)
    obtain ⟨t,h,z⟩:=robust_line F s model g line (close _ (corner_cube s (by simp))) (close _ (corner_cube s (by simp)))
    exact ⟨(corner s,t),corner_cube s ⟨h.1.le,h.2.le⟩,z⟩

end
end PhysicalPnp.RobustWitness
