import FiniteAffineProjectionFourier

namespace GaugeOnRetainedPatches

open ShortParity AffineProjection

def Within (s t : Mask n) := ∀ i, s i = true → t i = true

theorem small {s t : Mask n} (h : Within s t) : weight s ≤ weight t := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail := ih (s:=tailMask s) (t:=tailMask t) (fun i => h i.succ)
    have head := h 0
    change (if s 0 then 1 else 0) + weight (tailMask s) ≤
      (if t 0 then 1 else 0) + weight (tailMask t)
    cases a : s 0 <;> cases b : t 0 <;> simp_all <;> omega

theorem both {s t u : Mask n} (a : Within s u) (b : Within t u) :
    Within (sx s t) u := by
  intro i hh
  cases h : s i with
  | true => exact a i h
  | false => exact b i (by simpa [sx,h] using hh)

theorem erase {s : Mask n} {i : Fin n} (h : s i = true) :
    weight (sx s (unitMask i)) + 1 = weight s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro eq
      have R : tailMask (sx s (unitMask 0)) = tailMask s := by
        funext k
        simp [tailMask,sx,unitMask,Fin.succ_ne_zero]
      rw [weight,weight,R]
      simp [sx,unitMask,eq,Nat.add_comm]
    · intro eq
      have R : tailMask (sx s (unitMask j.succ)) =
          sx (tailMask s) (unitMask j) := by
        funext k
        simp [tailMask,sx,unitMask]
      rw [weight,weight,R]
      have h1 := ih (s:=tailMask s) (i:=j) eq
      simp [sx,unitMask,Ne.symm (Fin.succ_ne_zero j)] at *
      omega

def MeetsOnlyZeros (a free : Mask n) := ∀ i, free i = true → a i = false

/-- Eliminate one bit of freedom at a time. -/
theorem extend (Z : Mask n → Prop)
    (add : ∀ a b, Z a → Z b → Z (sx a b))
    (free z : Mask n)
    (init : ∀ a, Z a → MeetsOnlyZeros a free → dot a z = false) :
    ∃ g, (∀ i, free i = false → g i = z i) ∧ ∀ a, Z a → dot a g = false := by
  classical
  by_cases hit : ∃ i, free i = true
  · obtain ⟨i,hi⟩ := hit
    let rem := sx free (unitMask i)
    have bound : weight rem < weight free := by
      have h := erase hi
      unfold rem
      omega
    have rest : ∀ j, j ≠ i → rem j = free j := by
      intro j ne
      simp [rem,sx,unitMask,ne]
    have includeOld : ∀ j, free j = false → rem j = false := by
      intro j hj
      rw [rest j (by rintro rfl; exact Bool.false_ne_true (hj.symm.trans hi)), hj]
    by_cases bad : ∃ a, Z a ∧ MeetsOnlyZeros a rem ∧ dot a z = true
    · obtain ⟨a,ha,na,va⟩ := bad
      have done (b : Mask n) (hb : Z b) (nb : MeetsOnlyZeros b rem)
          (zero : b i = false) : dot b z = false := by
        apply init b hb
        intro j hj
        by_cases eq : j = i
        · exact eq.symm ▸ zero
        · exact nb j ((rest j eq).trans hj)
      have one : a i = true := by
        cases val : a i with
        | true => rfl
        | false => exact False.elim (Bool.false_ne_true ((done a ha na val).symm.trans va))
      have ok : ∀ b, Z b → MeetsOnlyZeros b rem → dot b (sx z (unitMask i)) = false := by
        intro b hb nb
        rw [dot_right, dot_comm b (unitMask i), dot_unit]
        cases val : b i with
        | false => simp [done b hb nb val]
        | true =>
          have nn : MeetsOnlyZeros (sx a b) rem := by
            intro j hj
            simp [sx,na j hj,nb j hj]
          have eq := done _ (add _ _ ha hb) nn (by simp [sx,one,val])
          rw [dot_sx,va] at eq
          cases h : dot b z <;> simp_all
      obtain ⟨g,agree,van⟩ := extend Z add rem (sx z (unitMask i)) ok
      refine ⟨g,?_,van⟩
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact Bool.false_ne_true (hj.symm.trans hi)
      simp [agree j (includeOld j hj),sx,unitMask,ne]
    · have ok : ∀ b, Z b → MeetsOnlyZeros b rem → dot b z = false := by
        intro b hb nb
        cases v : dot b z with
        | false => rfl
        | true => exact False.elim (bad ⟨b,hb,nb,v⟩)
      obtain ⟨g,agree,van⟩ := extend Z add rem z ok
      exact ⟨g,fun j hj => agree j (includeOld j hj),van⟩
  · refine ⟨z,fun _ _ => rfl,fun a ha => init a ha ?_⟩
    intro i h
    exact False.elim (hit ⟨i,h⟩)
termination_by weight free

def Patch (X : System r n) (b : Nat) (u a : Mask n) :=
  ∃ e, weight e ≤ b ∧ boundary X e = a ∧ Within a u

def Expands (X : System r n) (b : Nat) :=
  ∀ e, weight e ≤ b → 55 * weight e ≤ weight (boundary X e)

theorem closed {X : System r n} {b : Nat} {u : Mask n}
    (exp : Expands X b) (size : 2 * weight u ≤ 55 * b) :
    ∀ a c, Patch X b u a → Patch X b u c → Patch X b u (sx a c) := by
  rintro a c ⟨e,he,rfl,ha⟩ ⟨f,hf,rfl,hc⟩
  refine ⟨sx e f,?_,boundary_sx _ _ _,both ha hc⟩
  have := weight_sx e f
  have le := Nat.le_trans (exp e he) (small ha)
  have lf := Nat.le_trans (exp f hf) (small hc)
  omega

def onCore (a core : Mask n) : Mask n := fun i => a i && core i

theorem noneLeft {X : System r n} (core : Mask n) (e : Mask r)
    (thin : ∀ j, e j = true → weight (onCore (X.row j) core) ≤ 1) :
    weight (onCore (boundary X e) core) ≤ weight e := by
  classical
  by_cases bit : ∃ i, e i = true
  · obtain ⟨j,hj⟩ := bit
    let f := sx e (unitMask j)
    have eq : weight f + 1 = weight e := erase hj
    have less : weight f < weight e := by omega
    have step : ∀ i, f i = true → weight (onCore (X.row i) core) ≤ 1 := by
      intro i hi
      by_cases u : i = j
      · subst i
        exact thin _ hj
      · exact thin _ (by simpa [f,sx,unitMask,u] using hi)
    have ih := noneLeft core f step
    have decomp : onCore (boundary X e) core =
        sx (onCore (boundary X f) core) (onCore (X.row j) core) := by
      unfold f
      rw [boundary_sx, boundary_unit]
      funext i
      simp only [onCore,sx]
      cases boundary X e i <;> cases core i <;> cases X.row j i <;> rfl
    rw [decomp]
    exact Nat.le_trans (weight_sx _ _) (by have := thin j hj; omega)
  · have h : e = emptyMask := by
      funext i
      cases eq : e i with
      | false => rfl
      | true => exact False.elim (bit ⟨i,eq⟩)
    rw [h, boundary_empty]
    have : onCore emptyMask core = emptyMask := by funext i; simp [onCore,emptyMask]
    simp [this]
termination_by weight e

/-- Every short restriction on the core is generated by packed checks.
    A row meeting the core twice belongs to the packing, is supported on
    the core, and is killed by the desired flip. -/
theorem root {X : System r n} {b : Nat} (exp : Expands X b)
    (core z : Mask n)
    (sep : ∀ j, 1 < weight (onCore (X.row j) core) →
        Within (X.row j) core ∧ dot (X.row j) z = false)
    (e : Mask r) (short : weight e ≤ b) (inside : Within (boundary X e) core) :
    dot (boundary X e) z = false := by
  classical
  by_cases hit : ∃ j, e j = true ∧ 1 < weight (onCore (X.row j) core)
  · obtain ⟨j,hj,large⟩ := hit
    let f := sx e (unitMask j)
    have eq : weight f + 1 = weight e := erase hj
    have less : weight f < weight e := by omega
    have change : boundary X f = sx (boundary X e) (X.row j) := by
      unfold f
      rw [boundary_sx,boundary_unit]
    have loc : Within (boundary X f) core := by
      rw [change]
      exact both inside (sep j large).1
    have ih := root exp core z sep f (by omega) loc
    rw [change, dot_sx, (sep j large).2] at ih
    simpa using ih
  · have c := noneLeft (X:=X) core e (by
      intro j hj
      exact Nat.le_of_not_gt fun h => hit ⟨j,hj,h⟩)
    have eq : onCore (boundary X e) core = boundary X e := by
      funext i
      cases v : boundary X e i with
      | false => simp [onCore,v]
      | true => simp [onCore,v,inside i v]
    rw [eq] at c
    have le := exp _ short
    have empty : e = emptyMask := empty_of_weight_zero (by omega)
    rw [empty,boundary_empty,dot_empty]
termination_by weight e

theorem realize {X : System r n} {b : Nat} (exp : Expands X b)
    (core z u : Mask n) (size : 2 * weight u ≤ 55*b)
    (sep : ∀ j, 1 < weight (onCore (X.row j) core) →
        Within (X.row j) core ∧ dot (X.row j) z = false) :
    ∃ g, (∀ i, core i = true → g i = z i) ∧
      ∀ a, Patch X b u a → dot a g = false := by
  let free : Mask n := fun i => !(core i)
  have init : ∀ a, Patch X b u a → MeetsOnlyZeros a free → dot a z = false := by
    rintro a ⟨e,he,rfl,_⟩ h
    refine root exp core z sep e he ?_
    intro i hi
    cases w : core i with
    | true => rfl
    | false => exact False.elim (Bool.false_ne_true
        ((h i (by simp [free,w])).symm.trans hi))
  obtain ⟨g,ok,finish⟩ := extend _ (closed exp size) free z init
  exact ⟨g,fun i hi => ok i (by simp [free,hi]),finish⟩

end GaugeOnRetainedPatches
#print axioms GaugeOnRetainedPatches.closed
#print axioms GaugeOnRetainedPatches.extend
#print axioms GaugeOnRetainedPatches.root
#print axioms GaugeOnRetainedPatches.realize
