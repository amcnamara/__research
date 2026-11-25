import PhysicalPnp.WiringIntegerGround

/-! Penalize every reduced exact-one equation by its squared residual, at
unit strength. On the full integer lattice the minimum can reach one third
of the station count precisely at a Boolean feasible assignment. -/

namespace PhysicalPnp.WiringSoftGround

open SharingCircle (Order Reduced word)
open WiringNinePhase (Affine)

def row {K : Type*} [CommRing K] (e p : Order n) (x : Fin n→K) (i : Fin n) : K :=
  x i+x (e i)+x (p i)-1

def penalty {K : Type*} [CommRing K] (e p : Order n) (x : Fin n→K) : K := ∑i,(row e p x i)^2

def energy {K : Type*} [CommRing K] (e p : Order n) (x : Fin n→K) : K := WiringIntegerGround.energy x+penalty e p x

theorem row_sum {K : Type*} [CommRing K] (e p : Order n) (x : Fin n→K) :
    (∑i,row e p x i)=3*(∑i,x i)-(n:K) := by
  simp only [row,Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_one]
  ring

theorem identity {K : Type*} [CommRing K] (e p : Order n) (x : Fin n→K) :
    3*energy e p x=(n:K)+3*(∑i,x i*(x i-1))+
      ∑i,(3*(row e p x i)^2+row e p x i) := by
  simp only [energy,WiringIntegerGround.energy,penalty,mul_sub,mul_one,←sq,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,row_sum]
  ring

theorem penalty_nonneg (e p : Order n) (x : Fin n→ℤ) : 0≤penalty e p x :=
  Finset.sum_nonneg (fun i _=>sq_nonneg (row e p x i))

theorem energy_nonneg (e p : Order n) (x : Fin n→ℤ) : 0≤energy e p x :=
  add_nonneg (Finset.sum_nonneg (fun i _=>sq_nonneg (x i))) (penalty_nonneg e p x)

theorem site_nonneg (z : ℤ) : 0≤z*(z-1) := by
  by_cases h : z≤0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem residual_nonneg (r : ℤ) : 0≤3*r^2+r := by
  nlinarith only [site_nonneg (-r),sq_nonneg r]

theorem residual_gap (r : ℤ) (h : r≠0) : 2≤3*r^2+r := by
  have sq : 1≤r^2 := by have pos := sq_pos_of_ne_zero h;omega
  nlinarith only [site_nonneg (-r),sq]

theorem lower (e p : Order n) (x : Fin n→ℤ) : (n:ℤ)≤3*energy e p x := by
  have a := Finset.sum_nonneg (s:=Finset.univ) (fun i _=>site_nonneg (x i))
  have b := Finset.sum_nonneg (s:=Finset.univ) (fun i _=>residual_nonneg (row e p x i))
  linarith only [identity e p x,a,b]

/-- Zero total defect forces both the exact row sum and binary site values,
even though neither condition is imposed on the domain of the energy. -/
theorem exact_iff (e p : Order n) (x : Fin n→ℤ) :
    3*energy e p x=(n:ℤ) ↔ Affine ℤ e p x ∧ ∀i,x i=0 ∨ x i=1 := by
  have id_ := identity e p x
  constructor
  · intro hit
    have a (i : Fin n) (_ : i∈Finset.univ) := site_nonneg (x i)
    have b (i : Fin n) (_ : i∈Finset.univ) := residual_nonneg (row e p x i)
    have a0 := Finset.sum_nonneg a
    have b0 := Finset.sum_nonneg b
    constructor
    · intro i
      have bounded := Finset.single_le_sum b (Finset.mem_univ i)
      have zero : row e p x i=0 := by
        by_contra nz
        linarith only [hit,id_,a0,bounded,residual_gap (row e p x i) nz]
      exact sub_eq_zero.mp zero
    · intro i
      have bounded := Finset.single_le_sum a (Finset.mem_univ i)
      have zero : x i*(x i-1)=0 := by linarith only [hit,id_,b0,bounded,site_nonneg (x i)]
      exact (mul_eq_zero.mp zero).imp_right sub_eq_zero.mp
  · rintro ⟨ok,binary⟩
    have site_zero (i) : x i*(x i-1)=0 := by rcases binary i with h|h <;> simp [h]
    have row_zero (i) : row e p x i=0 := sub_eq_zero.mpr (ok i)
    simpa [site_zero,row_zero] using id_

def bits (a : Fin n→Bool) (i : Fin n) : ℤ := (a i).toNat

def read (x : Fin n→ℤ) (i : Fin n) := decide (x i=1)

theorem bits_affine (e p : Order n) (a : Fin n→Bool) :
    Affine ℤ e p (bits a) ↔ Reduced e p a := by
  constructor <;> intro h i <;> have h' := h i <;> unfold bits at * <;> exact_mod_cast h'

theorem attains (e p : Order n) (a : Fin n→Bool) (good : Reduced e p a) :
    3*energy e p (bits a)=(n:ℤ) := by
  refine (exact_iff ..).mpr ⟨(bits_affine ..).mpr good,?_⟩
  intro i;cases h : a i <;> simp [bits,h]

theorem read_exact (e p : Order n) (x : Fin n→ℤ) (hit : 3*energy e p x=(n:ℤ)) :
    Reduced e p (read x) ∧ bits (read x)=x := by
  obtain ⟨ok,binary⟩ := (exact_iff ..).mp hit
  have same : bits (read x)=x := by
    funext i;rcases binary i with h|h <;> simp [bits,read,h]
  have good : Affine ℤ e p (bits (read x)) := by rw [same];exact ok
  exact ⟨(bits_affine ..).mp good,same⟩

theorem min_iff (e p : Order n) :
    (∃ x : Fin n→ℤ,3*energy e p x=(n:ℤ)) ↔ HistoryCNF.BinarySAT (word e p) := by
  rw [SharingCircle.word_iff]
  exact ⟨fun ⟨x,h⟩=>⟨read x,(read_exact e p x h).1⟩,fun ⟨a,h⟩=>⟨bits a,attains e p a h⟩⟩

private theorem site_even (z : ℤ) : 2∣z*(z-1) := by
  let k := z/2
  have alternatives : z=2*k ∨ z=2*k+1 := by dsimp [k];omega
  rcases alternatives with h|h
  · exact ⟨k*(z-1),by rw [show 2*(k*(z-1))=(2*k)*(z-1) by ring,←h]⟩
  · refine ⟨z*k,?_⟩;linear_combination z*h

private theorem row_even (z : ℤ) : 2∣3*z^2+z := by
  obtain ⟨k,h⟩ := site_even z
  exact ⟨2*z^2-k,by nlinarith only [h]⟩

theorem defect_even (e p : Order n) (x : Fin n→ℤ) : 2∣3*energy e p x-(n:ℤ) := by
  obtain ⟨u,hu⟩ := Finset.dvd_sum (s:=Finset.univ) (fun i _=>site_even (x i))
  obtain ⟨v,hv⟩ := Finset.dvd_sum (s:=Finset.univ) (fun i _=>row_even (row e p x i))
  refine ⟨3*u+v,?_⟩
  rw [identity,hu,hv];ring

theorem gap_at (e p : Order n) (size : n=3*m) (no : ¬HistoryCNF.BinarySAT (word e p))
    (x : Fin n→ℤ) : (m:ℤ)+2≤energy e p x := by
  have ge := lower e p x
  have unequal : 3*energy e p x≠(n:ℤ) := fun h=>no ((min_iff e p).mp ⟨x,h⟩)
  obtain ⟨u,even_⟩ := defect_even e p x
  have amount : (n:ℤ)=3*(m:ℤ) := by exact_mod_cast size
  omega

theorem gap (e p : Order (3*m)) (no : ¬HistoryCNF.BinarySAT (word e p)) (x : Fin (3*m)→ℤ) :
    (m:ℤ)+2≤energy e p x := gap_at e p rfl no x

/-- Three stations already attain the NO gap, at an all-zero vector
whose three row residuals are all negative one. Both wiring maps are
permutations, and the public successor has no fixed point. -/
theorem sharp_three :
    ¬HistoryCNF.BinarySAT (word (SharingCircle.rot 3) (SharingCircle.rot 3)) ∧
    energy (SharingCircle.rot 3) (SharingCircle.rot 3) (fun _=>(0:ℤ))=3 := by
  constructor
  · rw [SharingCircle.word_iff]
    change ¬∃a : Fin 3→Bool,∀i,(a i).toNat+(a (SharingCircle.rot 3 i)).toNat+
      (a (SharingCircle.rot 3 i)).toNat=1
    decide
  · decide

end PhysicalPnp.WiringSoftGround
