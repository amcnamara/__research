import PhysicalPnp.PairHiddenQuantumTensor
import Mathlib.Data.Rat.BigOperators

/-! The two-qubit partial trace of a tensor word keeps all sixteen entries.
Diagonal and off-diagonal entries are sums over the identical unobserved
bits in the two computational-basis strings. -/
namespace PhysicalPnp.PairHiddenQuantumTensor

private def edit (i : Site b) (c : Bool) (s : Fin b) (x : PairHiddenQuantumBlock.Word) :
    PairHiddenQuantumBlock.Word := if s=i.1 then Function.update x i.2 c else x

def put (x : Word b) (i : Site b) (c : Bool) : Word b := fun s => edit i c s (x s)

theorem put_apply (x : Word b) (i j : Site b) (c : Bool) :
    put x i c j.1 j.2=if j=i then c else x j.1 j.2 := by
  by_cases block : j.1=i.1 <;> by_cases bit : j.2=i.2 <;>
    simp [put, edit, block, Function.update_apply, bit, Prod.ext_iff]

def traceNumerator (m : Word t) (i j : Site t) (a b c d : Bool) : ℤ :=
  ∑ x : Word t, if x i.1 i.2=a ∧ x j.1 j.2=b then amp m x*amp m (put (put x i c) j d) else 0

/-- The common density-operator denominator is the squared norm of the integer word vector. -/
def two (m : Word t) (i j : Site t) (a b c d : Bool) : ℚ :=
  (traceNumerator m i j a b c d:ℚ)/32^t

private def term (m : Word t) (i j : Site t) (a b c d : Bool) (s : Fin t)
    (x : PairHiddenQuantumBlock.Word) : ℤ :=
  if (s=i.1 → x i.2=a) ∧ (s=j.1 → x j.2=b) then
    PairHiddenQuantumBlock.amp (m s) x * PairHiddenQuantumBlock.amp (m s) (edit j d s (edit i c s x))
  else 0

private theorem factored (m : Word t) (i j : Site t) (a b c d : Bool) :
    traceNumerator m i j a b c d=∏ s, ∑ x, term m i j a b c d s x := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold term
  rw [Fintype.prod_ite_zero, Finset.prod_mul_distrib]
  have gate : (∀s, (s=i.1 → x s i.2=a) ∧ (s=j.1 → x s j.2=b)) ↔ x i.1 i.2=a ∧ x j.1 j.2=b :=
    ⟨fun h => ⟨(h i.1).1 rfl,(h j.1).2 rfl⟩,fun h _ => ⟨fun eq => eq ▸ h.1,fun eq => eq ▸ h.2⟩⟩
  by_cases hit : x i.1 i.2=a ∧ x j.1 j.2=b
  · simp only [if_pos hit, if_pos (gate.mpr hit)]
    rfl
  · simp only [if_neg hit, if_neg (fun mask => hit (gate.mp mask))]

private def half (a c : Bool) : ℚ := if a=c then 1/2 else 0

private theorem local_factor (m : Word t) (i j : Site t) (ne : i≠j) (a b c d : Bool) (s : Fin t) :
    ((∑ x : PairHiddenQuantumBlock.Word, term m i j a b c d s x : ℤ):ℚ)/32 =
      (if s=i.1 then half a c else 1) * (if s=j.1 then half b d else 1) := by
  by_cases first : s=i.1 <;> by_cases last : s=j.1
  · have different : i.2≠j.2 := fun eq => ne (Prod.ext (first.symm.trans last) eq)
    have h := PairHiddenQuantumBlock.two_eq (m s) i.2 j.2 different a b c d
    simp only [term, edit, eq_true first, eq_true last, true_implies, if_true]
    change ((PairHiddenQuantumBlock.two (m s) i.2 j.2 a b c d:ℤ):ℚ)/32=_
    rw [h]
    by_cases left : a=c <;> by_cases right : b=d <;> norm_num [half,left,right]
  · have h := PairHiddenQuantumBlock.one_eq (m s) i.2 a c
    simp only [term, edit, eq_true first, eq_false last, true_implies, false_implies, and_true, if_true, if_false,
      mul_one]
    change ((PairHiddenQuantumBlock.one (m s) i.2 a c:ℤ):ℚ)/32=_
    rw [h]
    by_cases eq : a=c <;> norm_num [half,eq]
  · have h := PairHiddenQuantumBlock.one_eq (m s) j.2 b d
    simp only [term, edit, eq_false first, eq_true last, true_implies, false_implies, true_and, if_true, if_false,
      one_mul]
    change ((PairHiddenQuantumBlock.one (m s) j.2 b d:ℤ):ℚ)/32=_
    rw [h]
    by_cases eq : b=d <;> norm_num [half,eq]
  · simp [term, edit, first, last, PairHiddenQuantumBlock.amp_sq, PairHiddenQuantumBlock.Word, Fintype.card_fun]

/-- The partial trace is maximally mixed for pairs in a common pentagon and
for pairs straddling two pentagons. -/
theorem two_eq (m : Word t) (i j : Site t) (ne : i≠j) (a b c d : Bool) :
    two m i j a b c d=if a=c ∧ b=d then 1/4 else 0 := by
  rw [two, factored, Int.cast_prod]
  have den : (32:ℚ)^t=∏ _ : Fin t, (32:ℚ) := by simp
  rw [den, ← Finset.prod_div_distrib]
  simp only [local_factor m i j ne, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  by_cases left : a=c <;> by_cases right : b=d <;> norm_num [half,left,right]

/-- Density operator of the normalized tensor word in the computational basis. -/
noncomputable def pure (m : Word t) : Matrix (Word t) (Word t) ℂ :=
  fun x y => ((amp m x:ℂ)*(amp m y:ℂ))/32^t

theorem ket_outer (m x y : Word t) : ket m x*starRingEnd ℂ (ket m y)=pure m x y := by
  unfold ket
  rw [map_prod, ← Finset.prod_mul_distrib]
  simp [PairHiddenQuantumBlock.ket_outer, PairHiddenQuantumBlock.density_entry,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, pure, amp]

/-- Standard partial trace with the row bits fixed and the same exterior in both entries. -/
noncomputable def reducedDensity (m : Word t) (i j : Site t) : Matrix (Bool×Bool) (Bool×Bool) ℂ :=
  fun r c => ∑ x : Word t, if x i.1 i.2=r.1 ∧ x j.1 j.2=r.2 then
    pure m x (put (put x i c.1) j c.2) else 0

theorem reduced_entry (m : Word t) (i j : Site t) (r c : Bool×Bool) :
    reducedDensity m i j r c=(two m i j r.1 r.2 c.1 c.2:ℂ) := by
  unfold reducedDensity pure two traceNumerator
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Int.cast_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hit : x i.1 i.2=r.1 ∧ x j.1 j.2=r.2 <;> simp [hit]

theorem reduced_eq (m : Word t) (i j : Site t) (ne : i≠j) :
    reducedDensity m i j=(1/4:ℂ) • (1 : Matrix (Bool×Bool) (Bool×Bool) ℂ) := by
  ext r c
  rw [reduced_entry, two_eq m i j ne]
  by_cases same : r=c
  · subst c
    norm_num [Matrix.one_apply]
  · simp [← Prod.ext_iff, same, Matrix.one_apply]

/-- The classical lower bound permits arbitrary real preparation laws and a
public exact decoder. The quantum measurement is the full pentagon phase basis. -/
theorem hundred :
    Fintype.card (Site 20)=100 ∧ Fintype.card (Word 20)=2^100 ∧
    (∀m n : Word 20, read m n=if m=n then 1 else 0) ∧
    (∀(m : Word 20) (i j : Site 20), i≠j →
      reducedDensity m i j=(1/4:ℂ) • (1 : Matrix (Bool×Bool) (Bool×Bool) ℂ)) ∧
    PairHiddenOptimum.Feasible 7 100 ∧
    ∀(N : ℕ) (p : PairGroundIdentifiability.Bits (Fin 100) → PairGroundIdentifiability.Law (Fin N) ℝ)
      (d : PairGroundIdentifiability.Bits (Fin N) → PairGroundIdentifiability.Bits (Fin 100)),
      (∀v, PairGroundIdentifiability.SamePairs (p v) (PairGroundIdentifiability.uniform (Fin N) ℝ)) →
      (∀v x, 0<(p v).mass x → d x=v) → 107≤N :=
  ⟨site_count 20, word_count 20, read_eq, reduced_eq, PairHiddenOptimum.hundred⟩

end PhysicalPnp.PairHiddenQuantumTensor
