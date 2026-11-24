import PhysicalPnp.PermutationPrimitiveModes
import PhysicalPnp.PermutationPrimitiveResolution

/-! An exact finite-time filter built only from forward permutation steps
and amplitudes of a calibrated clock. Windows of lengths d,2d,…,d² kill
every competing sector frequency. No orbit length is supplied at runtime. -/
namespace PhysicalPnp.PermutationPrimitiveWave

open Equiv Equiv.Perm

noncomputable def window (p : Perm V) (z : ℂ) (t : ℕ) : (V→ℂ) →ₗ[ℂ] (V→ℂ) where
  toFun f x := (t:ℂ)⁻¹ * ∑i∈Finset.range t,(z⁻¹)^i*f ((p^i) x)
  map_add' f g := by ext x; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply]
    change (t:ℂ)⁻¹*(∑i∈Finset.range t,(z⁻¹)^i*(c*f ((p^i) x)))=_
    simp_rw [mul_left_comm ((z⁻¹)^_) c]
    rw [←Finset.mul_sum,mul_left_comm]

private theorem next (p : Perm V) (i : ℕ) (x : V) : (p^i) (p x)=p ((p^i) x) := by
  change (p^i*p) x=(p*p^i) x
  rw [←pow_succ,←pow_succ']

private theorem closes_power (p : Perm V) (x : V) (m : ℕ) (closed : (p^m) x=x) (d : ℕ) :
    (p^(d*m)) x=x := by
  induction d with
  | zero=>simp
  | succ d ih=> rw [Nat.succ_mul,pow_add,mul_apply,closed,ih]

theorem window_closed (p : Perm V) (z : ℂ) (nz : z≠0) (t : ℕ) (clock : z^t=1)
    (f : V→ℂ) (x : V) (closed : (p^t) x=x) :
    window p z t f (p x)=z*window p z t f x := by
  let h (j : ℕ) := (z⁻¹)^j*f ((p^j) x)
  have wrap : h t=h 0 := by simp [h,inv_pow,clock,closed]
  have shift : ∑j∈Finset.range t,h (j+1)=∑j∈Finset.range t,h j := by
    have left := Finset.sum_range_succ' h t
    have right := Finset.sum_range_succ h t
    rw [wrap,left] at right
    exact add_right_cancel right
  have advance (j : ℕ) : (z⁻¹)^j*f ((p^j) (p x))=z*h (j+1) := by
    simp only [h,pow_succ' z⁻¹,pow_succ p,mul_apply]
    field_simp
    ring
  change (t:ℂ)⁻¹*(∑j∈Finset.range t,(z⁻¹)^j*f ((p^j) (p x)))=z*((t:ℂ)⁻¹*∑j∈Finset.range t,h j)
  simp_rw [advance]
  rw [←Finset.mul_sum,shift,mul_left_comm]

private theorem commute_steps (p : Perm V) (m i : ℕ) (x : V) :
    (p^m) ((p^i) x)=(p^i) ((p^m) x) := by
  change (p^m*p^i) x=(p^i*p^m) x
  rw [←pow_add,←pow_add,add_comm]

theorem window_preserves (p : Perm V) (z : ℂ) (t m : ℕ) (f : V→ℂ)
    (wave : ∀y,(p^m) y=y→f (p y)=z*f y) (x : V) (closed : (p^m) x=x) :
    window p z t f (p x)=z*window p z t f x := by
  have each (i : ℕ) : f ((p^i) (p x))=z*f ((p^i) x) := by
    rw [next]
    exact wave _ (by rw [commute_steps,closed])
  change (t:ℂ)⁻¹*_=z*((t:ℂ)⁻¹*_)
  simp_rw [each,mul_left_comm ((z⁻¹)^_) z]
  rw [←Finset.mul_sum,mul_left_comm]

theorem window_fixes (p : Perm V) (z : ℂ) (nz : z≠0) (t : ℕ) (tp : 0<t)
    (f : V→ℂ) (wave : IsWave p z f) : window p z t f=f := by
  funext x
  change (t:ℂ)⁻¹*(∑i∈Finset.range t,(z⁻¹)^i*f ((p^i) x))=f x
  have term (i : ℕ) : (z⁻¹)^i*f ((p^i) x)=f x := by
    rw [wave_pow _ _ _ wave,←mul_assoc,←mul_pow,inv_mul_cancel₀ nz,one_pow,one_mul]
  simp_rw [term]
  simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,Nat.ne_of_gt tp]

noncomputable def sweep (p : Perm V) (z : ℂ) (d : ℕ) : ℕ → (V→ℂ) →ₗ[ℂ] (V→ℂ)
  | 0 => LinearMap.id
  | i+1 => (window p z (d*(i+1))).comp (sweep p z d i)

theorem swept (p : Perm V) (z : ℂ) (nz : z≠0) (d : ℕ) (clock : z^d=1) (i m : ℕ)
    (mp : 0<m) (covered : m ≤ i) (f : V→ℂ) (x : V) (closed : (p^m) x=x) :
    sweep p z d i f (p x)=z*sweep p z d i f x := by
  induction i generalizing x with
  | zero => omega
  | succ i ih =>
    change window p z (d*(i+1)) (sweep p z d i f) (p x)=z*window p z (d*(i+1)) (sweep p z d i f) x
    by_cases last : m=i+1
    · subst m
      exact window_closed p z nz (d*(i+1)) (by rw [pow_mul,clock,one_pow])
        (sweep p z d i f) x (closes_power p x _ closed d)
    · exact window_preserves p z _ m _ (fun y h=>ih (by omega) y h) x closed

theorem sweep_fixes (p : Perm V) (z : ℂ) (nz : z≠0) (d : ℕ) (dp : 0<d) (i : ℕ)
    (f : V→ℂ) (wave : IsWave p z f) : sweep p z d i f=f := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change window p z (d*(i+1)) (sweep p z d i f)=f
    rw [ih]; exact window_fixes _ _ nz _ (Nat.mul_pos dp (Nat.succ_pos _)) _ wave

theorem sweep_projector (p : Perm V) (z : ℂ) (d : ℕ) (dp : 0<d) (clock : IsPrimitiveRoot z d)
    (periods : ∀x,∃m,0<m ∧ m≤d ∧ (p^m) x=x) : LinearMap.IsProj (modes p z) (sweep p z d d) := by
  have nz := clock.ne_zero dp.ne'
  constructor
  · intro f x
    obtain ⟨m,mp,le,closed⟩:=periods x
    exact swept p z nz d clock.pow_eq_one d m mp le f x closed
  · intro f hf
    exact sweep_fixes _ _ nz d dp _ f hf

theorem controlled_periods [Fintype V] (q : A→Perm V) (u : A×V) :
    ∃m,0<m ∧ m≤Fintype.card V ∧ ((controlled q)^m) u=u := by
  obtain ⟨a,x⟩:=u
  let p:=q a
  let m:=Function.minimalPeriod p x
  have orbit (t : ℕ) : ((controlled q)^t) (a,x)=(a,(p^t) x) := by
    induction t with
    | zero=>simp
    | succ t ih=>rw [pow_succ',mul_apply,ih,pow_succ']; rfl
  refine ⟨m,Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x),
    Function.minimalPeriod_le_card,?_⟩
  rw [orbit,Equiv.Perm.coe_pow,Function.isPeriodicPt_minimalPeriod p x]

def duration (d : ℕ) : ℕ → ℕ
  | 0=>0
  | i+1=>duration d i+d*(i+1)

theorem duration_le (d i : ℕ) (within : i≤d) : duration d i ≤ i*d^2 := by
  induction i with
  | zero=>simp [duration]
  | succ i ih=>
    rw [duration,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (by simpa [pow_two] using Nat.mul_le_mul_left d within)

end PhysicalPnp.PermutationPrimitiveWave
