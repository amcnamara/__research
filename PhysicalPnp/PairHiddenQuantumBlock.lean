import PhysicalPnp.ClauseWalshCharacters
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.Basic

/-! Five-qubit cycle graph states with message-dependent local Z signs.
Integer amplitudes share the normalization factor 1/√32. All reduced
matrix sums retain off-diagonal terms. A primary reference is M. Hein,
J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*,
Phys. Rev. A 69, 062311 (2004), https://doi.org/10.1103/PhysRevA.69.062311. -/
namespace PhysicalPnp.PairHiddenQuantumBlock
open ClauseWalsh (parity character)
open CubicEncoding (sign)

abbrev Word := Fin 5→Bool

def cycle (x : Word) : Bool :=
  (x 0 && x 1) ^^ (x 1 && x 2) ^^ (x 2 && x 3) ^^ (x 3 && x 4) ^^ (x 4 && x 0)

def mask (m : Word) := Finset.univ.filter (fun i=>m i)

def amp (m x : Word) : ℤ := sign (cycle x)*character (mask m) x

theorem amp_phase (m x : Word) : amp m x=sign (cycle x ^^ parity (mask m) x) :=
  (CubicEncoding.sign_xor ..).symm

private theorem sign_sq (a : Bool) : sign a*sign a=1 := by cases a <;> rfl

theorem amp_sq (m x : Word) : amp m x*amp m x=1 := by rw [amp_phase,sign_sq]

theorem amp_sign (m x : Word) : amp m x=1 ∨ amp m x=(-1) := by
  rw [amp_phase]
  cases cycle x ^^ parity (mask m) x <;> decide

private theorem mask_injective : Function.Injective mask := by
  intro m n same
  funext i
  have h : (i∈mask m) ↔ (i∈mask n) := by rw [same]
  apply Bool.eq_iff_iff.mpr
  simpa [mask] using h

private theorem character_swap (m x : Word) : character (mask m) x=character (mask x) m := by
  have h : parity (mask m) x=parity (mask x) m := by
    rw [ClauseWalsh.parity_reply,ClauseWalsh.parity_reply]
    exact ParityQueries.reply_comm ..
  simp only [character,h]

def overlap (m n : Word) : ℤ := ∑x,amp m x*amp n x

theorem overlap_eq (m n : Word) : overlap m n=if m=n then 32 else 0 := by
  have atWord (x : Word) : amp m x*amp n x=character (mask m) x*character (mask n) x := by
    calc _=(sign (cycle x)*sign (cycle x))*(character (mask m) x*character (mask n) x) := by unfold amp; ring
         _=_ := by rw [sign_sq,one_mul]
  simp only [overlap,atWord,ClauseWalsh.orthogonal,mask_injective.eq_iff]
  norm_num

/-- Column orthogonality gives the resolution of the identity in the
computational basis, hence completeness as well as distinctness. -/
theorem complete_eq (x y : Word) : (∑m : Word,amp m x*amp m y)=if x=y then 32 else 0 := by
  have atWord (m : Word) : amp m x*amp m y=
      (sign (cycle x)*sign (cycle y))*(character (mask x) m*character (mask y) m) := by
    rw [amp,amp,character_swap m x,character_swap m y]
    ring
  simp only [atWord,←Finset.mul_sum,ClauseWalsh.orthogonal,mask_injective.eq_iff]
  by_cases eq : x=y
  · subst y
    simp [sign_sq]
  · simp [eq]

/-- Explicit synthesis of an arbitrary complex amplitude vector using the
32 message vectors and their inner-product coefficients. -/
theorem reconstruct (f : Word→ℂ) (x : Word) :
    (∑m : Word,(∑y : Word,f y*(amp m y:ℂ))*(amp m x:ℂ))/32=f x := by
  have columns (y : Word) : (∑m : Word,(amp m y:ℂ)*(amp m x:ℂ))=if y=x then 32 else 0 := by
    have h := congrArg (fun z : ℤ=>(z:ℂ)) (complete_eq y x)
    push_cast at h
    exact h
  have terms (y : Word) : (∑m : Word,f y*(amp m y:ℂ)*(amp m x:ℂ))=f y*(if y=x then 32 else 0) := by
    simp only [mul_assoc,←Finset.mul_sum,columns]
  apply (div_eq_iff (by norm_num : (32:ℂ)≠0)).mpr
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [terms,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem stable_character (s : Finset (Fin 5)) (x y : Word) (same : ∀i∈s,x i=y i) :
    character s x=character s y := by
  simp only [ClauseWalsh.character_product]
  exact Finset.prod_congr rfl (fun i h=>congrArg sign (same i h))

theorem character_update (m x : Word) (i : Fin 5) (c : Bool) :
    character (mask m) (Function.update x i c)=character (mask m) x*sign (m i && (x i ^^ c)) := by
  by_cases mem : i∈mask m
  · have present : m i=true := by simpa [mask] using mem
    have factor (z : Word) : character (mask m) z=sign (z i)*character ((mask m).erase i) z := by
      simpa [ClauseWalsh.toggle,Finset.insert_erase mem] using
        (ClauseWalsh.character_toggle i ((mask m).erase i) z)
    have same : character ((mask m).erase i) (Function.update x i c)=character ((mask m).erase i) x :=
      stable_character _ _ _ (fun j hj=>Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
    rw [factor (Function.update x i c),factor x,same,Function.update_self,present]
    cases h : x i <;> cases c <;> simp [sign,h]
  · have absent : m i=false := by simpa [mask] using mem
    rw [absent]
    rw [show sign (false && (x i ^^ c))=1 from rfl,mul_one]
    apply stable_character
    intro j h
    have diff : j≠i := by rintro rfl; exact mem h
    exact Function.update_of_ne diff _ _

end PhysicalPnp.PairHiddenQuantumBlock
