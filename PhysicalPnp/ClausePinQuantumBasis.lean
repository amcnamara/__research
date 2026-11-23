import PhysicalPnp.ClausePinQuantum

/-! A computational-basis encoding attains the exact quantum storage
dimension. The query selects the coordinate subspace of all yes programs. -/

namespace PhysicalPnp.ClausePinQuantum

open ClauseTriplePins (Program Position reply)
open scoped InnerProductSpace

noncomputable section

abbrev BasisSpace (n k : ℕ) := EuclideanSpace ℂ (Program n k)

def ket (P : Program n k) : BasisSpace n k := EuclideanSpace.single P 1

def accepting (s : Position n k) : Submodule ℂ (BasisSpace n k) where
  carrier := {v | ∀P,reply P s=false → v P=0}
  zero_mem' := by intro P _; rfl
  add_mem' := by intro a b ha hb P h; change a P+b P=0; simp [ha P h,hb P h]
  smul_mem' := by intro c a ha P h; change c*a P=0; simp [ha P h]

def basisReader (n k : ℕ) : Reader n k (BasisSpace n k) (BasisSpace n k) where
  prepare := ket
  normalized := fun P=>by simp [ket]
  process := fun _=>LinearIsometry.id
  yesSpace := accepting

theorem basis_probability (P : Program n k) (s : Position n k) :
    probability (basisReader n k) P s=if reply P s then (1:ℝ) else 0 := by
  change ‖(accepting s).orthogonalProjection (ket P)‖^2=_
  cases h : reply P s
  · have orth : ket P∈(accepting s)ᗮ := by
      intro v hv
      have zero : v P=0 := hv P h
      simp [ket,EuclideanSpace.inner_single_right,zero]
    rw [Submodule.orthogonalProjection_eq_zero_iff.mpr orth]
    simp
  · have mem : ket P∈accepting s := by
      intro Q no
      have ne : Q≠P := fun eq=>by subst Q; simp_all
      simp [ket,EuclideanSpace.single_apply,ne]
    have eig := Submodule.orthogonalProjection_eq_self_iff.mpr mem
    change ‖((accepting s).orthogonalProjection (ket P) : BasisSpace n k)‖^2=_
    rw [eig]
    simp [ket]

theorem basis_accurate (n k : ℕ) : Accurate (basisReader n k) 0 :=
  fun P s=>by rw [basis_probability]; simp

theorem basis_dimension (n k : ℕ) : Module.finrank ℂ (BasisSpace n k)=2^(n.choose k) := by
  simp [BasisSpace,Program,Fintype.card_fun,ClauseTriplePins.position_count]

end
end PhysicalPnp.ClausePinQuantum
