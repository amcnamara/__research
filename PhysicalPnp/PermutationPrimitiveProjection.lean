import PhysicalPnp.PermutationPrimitiveFilter
import Mathlib.Analysis.Complex.Basic

/-! The finite forward-window product is the orthogonal projector for the
usual complex inner product. A localized site on any single d-cycle puts
exactly a 1/d fraction of its weight into the selected primitive line. -/
namespace PhysicalPnp.PermutationPrimitiveWave

open Equiv Equiv.Perm

noncomputable def correlation [Fintype V] (g f : V→ℂ) := ∑x,star (g x)*f x

theorem window_correlation [Fintype V] (p : Perm V) (z : ℂ) (unit : ‖z‖=1)
    (t : ℕ) (pos : 0<t) (g f : V→ℂ) (wave : IsWave p z g) :
    correlation g (window p z t f)=correlation g f := by
  have conjugate : star z=z⁻¹ := (Complex.inv_eq_conj unit).symm
  have each (i : ℕ) : (∑x,star (g x)*((z⁻¹)^i*f ((p^i) x)))=correlation g f := by
    rw [correlation,←Equiv.sum_comp (p^i) (fun y=>star (g y)*f y)]
    apply Finset.sum_congr rfl
    intro x _
    rw [wave_pow _ _ _ wave,star_mul',star_pow,conjugate]
    ring
  change (∑x,star (g x)*((t:ℂ)⁻¹*∑i∈Finset.range t,(z⁻¹)^i*f ((p^i) x)))=_
  simp_rw [mul_left_comm (star _) ((t:ℂ)⁻¹),Finset.mul_sum (Finset.range t)]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,each]
  simp [nsmul_eq_mul,←mul_assoc,pos.ne']

theorem sweep_correlation [Fintype V] (p : Perm V) (z : ℂ) (unit : ‖z‖=1)
    (d : ℕ) (dp : 0<d) (i : ℕ) (g f : V→ℂ) (wave : IsWave p z g) :
    correlation g (sweep p z d i f)=correlation g f := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change correlation g (window p z (d*(i+1)) (sweep p z d i f))=_
    rw [window_correlation _ _ unit _ (Nat.mul_pos dp (Nat.succ_pos _)) _ _ wave,ih]

theorem residual_orthogonal [Fintype V] (p : Perm V) (z : ℂ) (unit : ‖z‖=1)
    (d : ℕ) (dp : 0<d) (g f : V→ℂ) (wave : IsWave p z g) :
    correlation g (f-sweep p z d d f)=0 := by
  change (∑x,star (g x)*(f x-sweep p z d d f x))=0
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (sweep_correlation _ _ unit _ dp d g f wave).symm

theorem sector_window (q : A→Perm V) (z : ℂ) (t : ℕ) (f : A×V→ℂ) (a : A) (x : V) :
    window (controlled q) z t f (a,x)=window (q a) z t (fun v=>f (a,v)) x := by
  have step (i : ℕ) : ((controlled q)^i) (a,x)=(a,((q a)^i) x) := by
    induction i with
    | zero=>simp
    | succ i ih=>rw [pow_succ',mul_apply,ih,pow_succ']; rfl
  change (t:ℂ)⁻¹*_= (t:ℂ)⁻¹*_
  simp only [step]

theorem sector_sweep (q : A→Perm V) (z : ℂ) (d i : ℕ) (f : A×V→ℂ) (a : A) :
    (fun x=>sweep (controlled q) z d i f (a,x))=sweep (q a) z d i (fun v=>f (a,v)) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    funext x
    change window (controlled q) z (d*(i+1)) (sweep (controlled q) z d i f) (a,x)=_
    rw [sector_window,ih]; rfl

/-- On a full cycle of length d, the first window already projects. -/
theorem single_sweep [Fintype V] (p : Perm V) (z : ℂ) (dp : 0<Fintype.card V)
    (prim : IsPrimitiveRoot z (Fintype.card V)) (cycle : p.IsCycleOn Set.univ)
    (f : V→ℂ) (i : ℕ) : sweep p z (Fintype.card V) (i+1) f=window p z (Fintype.card V) f := by
  let d:=Fintype.card V
  have fin : p.IsCycleOn (Finset.univ : Finset V) := by simpa using cycle
  have wave : IsWave p z (window p z d f) := fun x=>window_closed _ _ (prim.ne_zero dp.ne')
    d prim.pow_eq_one _ x (by simpa [d] using fin.pow_card_apply (Finset.mem_univ x))
  induction i with
  | zero=>simp [sweep]
  | succ i ih=>
    change window p z (d*(i+1+1)) (sweep p z d (i+1) f)=window p z d f
    rw [ih]
    exact window_fixes _ _ (prim.ne_zero dp.ne') _ (Nat.mul_pos dp (Nat.succ_pos _)) _ wave

theorem localized [Fintype V] [DecidableEq V] (p : Perm V) (z : ℂ) (base : V) (c : ℂ)
    (prim : IsPrimitiveRoot z (Fintype.card V)) (cycle : p.IsCycleOn Set.univ) (x : V) :
    ‖window p z (Fintype.card V) (fun v=>if v=base then c else 0) x‖=‖c‖/(Fintype.card V:ℝ) := by
  let d:=Fintype.card V
  have dp : 0<d := Fintype.card_pos_iff.mpr ⟨base⟩
  have fin : p.IsCycleOn (Finset.univ : Finset V) := by simpa using cycle
  obtain ⟨k,small,hit⟩:=fin.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ base)
  have unique (i : ℕ) (hin : i∈Finset.range d) (ne : i≠k) : (p^i) x≠base := by
    intro other
    have eq := (fin.pow_apply_eq_pow_apply (Finset.mem_univ x)).1 (other.trans hit.symm)
    exact ne (eq.eq_of_lt_of_lt (by simpa [d] using hin) small)
  change ‖(d:ℂ)⁻¹*(∑i∈Finset.range d,(z⁻¹)^i*(if (p^i) x=base then c else 0))‖=_
  rw [Finset.sum_eq_single k]
  · simp [hit,norm_mul,norm_pow,prim.norm'_eq_one dp.ne',div_eq_inv_mul,d]
  · intro b hb ne; simp [unique b hb ne]
  · intro outside; exact False.elim (outside (Finset.mem_range.mpr (by simpa [d] using small)))

end PhysicalPnp.PermutationPrimitiveWave
