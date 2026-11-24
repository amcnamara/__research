import PhysicalPnp.PermutationCycleGapReadout
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! One Fourier wave around a connected orbit has energy
`4 sin²(π/N)`. It gives a matching inverse-square upper bound on the
variational gap for every cycle and every labeling. -/
namespace PhysicalPnp.PermutationCycleGap

variable {V : Type*} [Fintype V]

theorem chord (angle : ℝ) :
    ‖Complex.exp ((angle:ℂ)*Complex.I)-1‖^2=4*Real.sin (angle/2)^2 := by
  let z := Complex.exp ((angle:ℂ)*Complex.I)
  have circle : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I angle
  have proj : z.re=Real.cos angle := by simp [z,Complex.exp_re]
  change ‖z-1‖^2=_
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,circle]
  simp only [Complex.normSq_one,map_one,mul_one,one_pow,proj]
  have double := Real.cos_two_mul' (angle/2)
  rw [show 2*(angle/2)=angle by ring] at double
  linarith [Real.sin_sq_add_cos_sq (angle/2)]

/-- The phase increases by one primitive root on each arrow. Distinct
legal original label numberings give the same trial energy. -/
theorem fourier_mode (p : Equiv.Perm V) (connected : p.IsCycleOn Set.univ) (size : 2≤Fintype.card V) :
    ∃g : V→ℂ, (∑x,g x)=0 ∧ normSq g=1 ∧
      energy p g=4*Real.sin (Real.pi/(Fintype.card V:ℝ))^2 := by
  classical
  let N:=Fintype.card V
  have pos : 0<N := by dsimp [N]; omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
  have cycle : p.IsCycleOn (↑(Finset.univ : Finset V)) := by simpa using connected
  let visit : Fin N→V := fun i=>(p^i.val) a
  have back : Function.Injective visit := by
    intro i j h
    have same := (cycle.pow_apply_eq_pow_apply (Finset.mem_univ a)).1 h
    exact Fin.ext (same.eq_of_lt_of_lt i.isLt j.isLt)
  have onto : Function.Surjective visit := by
    intro y
    obtain ⟨k,hk,eq⟩ := cycle.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ y)
    exact ⟨⟨k,hk⟩,eq⟩
  let e:=Equiv.ofBijective visit ⟨back,onto⟩
  let angle:=2*Real.pi/(N:ℝ)
  let z:=Complex.exp ((angle:ℂ)*Complex.I)
  have primitive : IsPrimitiveRoot z N := by
    convert Complex.isPrimitiveRoot_exp N pos.ne' using 2
    dsimp [angle]
    push_cast
    ring
  let f : V→ℂ := fun y=>z^(e.symm y).val
  have image (i : Fin N) : f (visit i)=z^i.val := by
    change z^(e.symm (e i)).val=_
    simp
  have zero : ∑y,f y=0 := by
    rw [←e.sum_comp f]
    change (∑i : Fin N,f (visit i))=0
    simp only [image]
    rw [Fin.sum_univ_eq_sum_range]
    exact primitive.geom_sum_eq_zero size
  have atOrigin : f a=1 := by simpa [visit] using image ⟨0,pos⟩
  have nonzero : 0<normSq f := normSq_pos f a (by rw [atOrigin]; exact one_ne_zero)
  have closes : (p^N) a=a := by
    have same : (p^N) a=(p^0) a := (cycle.pow_apply_eq_pow_apply (Finset.mem_univ a)).2
      (by simp [N,Nat.ModEq])
    simpa using same
  have wave (y : V) : f (p y)=z*f y := by
    obtain ⟨i,rfl⟩ := onto y
    have next : p (visit i)=(p^(i.val+1)) a := by simp [visit,pow_succ',Equiv.Perm.mul_apply]
    rw [next,image]
    by_cases h : i.val+1<N
    · exact (image ⟨i.val+1,h⟩).trans (pow_succ' z i.val)
    · have last : i.val+1=N := by omega
      rw [last,closes,atOrigin,←pow_succ',last,primitive.pow_eq_one]
  have law (i : V) : normalize f (p i)-normalize f i=(z-1)*normalize f i := by
    simp only [normalize,wave]
    ring
  have normalized := normalize_norm f nonzero
  refine ⟨normalize f,normalize_sum f zero,normalized,?_⟩
  calc
    energy p (normalize f) = ‖z-1‖^2*normSq (normalize f) := by
      simp only [energy,normSq,law,norm_mul,mul_pow,Finset.mul_sum]
    _ = 4*Real.sin (angle/2)^2 := by rw [normalized,mul_one]; exact chord angle
    _ = _ := by dsimp [angle,N]; ring_nf

theorem gap_upper (p : Equiv.Perm V) (connected : p.IsCycleOn Set.univ) (size : 2≤Fintype.card V) :
    gap p≤4*(Real.pi/(Fintype.card V:ℝ))^2 := by
  obtain ⟨g,zero,normalized,wave⟩ := fourier_mode p connected size
  exact (gap_le_test p g zero normalized).trans (wave.le.trans
    (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (by norm_num)))

end PhysicalPnp.PermutationCycleGap
