import PhysicalPnp.ClauseWalshCharacters
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt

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

/-- The index x ranges once over completions of the left local row. Overwriting
the observed sites gives the right row with the same unobserved coordinates. -/
def one (m : Word) (i : Fin 5) (a c : Bool) : ℤ :=
  ∑x : Word,if x i=a then amp m x*amp m (Function.update x i c) else 0

def two (m : Word) (i j : Fin 5) (a b c d : Bool) : ℤ :=
  ∑x : Word,if x i=a ∧ x j=b then amp m x*amp m (Function.update (Function.update x i c) j d) else 0

private def baseOne (i : Fin 5) (a c : Bool) : ℤ :=
  ∑x : Word,if x i=a then sign (cycle x)*sign (cycle (Function.update x i c)) else 0

private def baseTwo (i j : Fin 5) (a b c d : Bool) : ℤ :=
  ∑x : Word,if x i=a ∧ x j=b then sign (cycle x)*sign (cycle (Function.update (Function.update x i c) j d)) else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem base_one : ∀(i : Fin 5) (a c : Bool),baseOne i a c=if a=c then 16 else 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem base_two : ∀(i j : Fin 5),i≠j→∀a b c d,baseTwo i j a b c d=if a=c ∧ b=d then 8 else 0 := by
  decide +kernel

private theorem char_sq (m x : Word) : character (mask m) x*character (mask m) x=1 :=
  sign_sq (parity (mask m) x)

private theorem one_product (m x : Word) (i : Fin 5) (c : Bool) :
    amp m x*amp m (Function.update x i c)=
      sign (m i && (x i ^^ c))*(sign (cycle x)*sign (cycle (Function.update x i c))) := by
  simp only [amp,character_update]
  calc _=sign (m i && (x i ^^ c))*(sign (cycle x)*sign (cycle (Function.update x i c)))*
      (character (mask m) x*character (mask m) x) := by ring
       _=_ := by rw [char_sq,mul_one]

private theorem two_product (m x : Word) (i j : Fin 5) (ne : i≠j) (c d : Bool) :
    amp m x*amp m (Function.update (Function.update x i c) j d)=
      (sign (m i && (x i ^^ c))*sign (m j && (x j ^^ d)))*
        (sign (cycle x)*sign (cycle (Function.update (Function.update x i c) j d))) := by
  simp only [amp,character_update,Function.update_of_ne (Ne.symm ne)]
  calc _=(sign (m i && (x i ^^ c))*sign (m j && (x j ^^ d)))*
        (sign (cycle x)*sign (cycle (Function.update (Function.update x i c) j d)))*
        (character (mask m) x*character (mask m) x) := by ring
       _=_ := by rw [char_sq,mul_one]

theorem one_eq (m : Word) (i : Fin 5) (a c : Bool) : one m i a c=if a=c then 16 else 0 := by
  calc _=sign (m i && (a ^^ c))*baseOne i a c := by
         simp only [one,baseOne,Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro x _
         by_cases hit : x i=a <;> simp [hit,one_product]
       _=_ := by rw [base_one]; by_cases equal : a=c <;> simp [equal,sign]

theorem two_eq (m : Word) (i j : Fin 5) (ne : i≠j) (a b c d : Bool) :
    two m i j a b c d=if a=c ∧ b=d then 8 else 0 := by
  calc _=(sign (m i && (a ^^ c))*sign (m j && (b ^^ d)))*baseTwo i j a b c d := by
         simp only [two,baseTwo,Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro x _
         by_cases hit : x i=a ∧ x j=b
         · simp [hit.1,hit.2,two_product m x i j ne]
         · simp [hit]
       _=_ := by
         rw [base_two i j ne]
         by_cases equal : a=c ∧ b=d
         · simp [equal.1,equal.2,sign]
         · simp [equal]

/-- The normalized complex pure-state density entries retain conjugation,
although the chosen computational amplitudes happen to be real integers. -/
noncomputable def density (m x y : Word) : ℂ := (amp m x:ℂ)*starRingEnd ℂ (amp m y:ℂ)/32

theorem density_entry (m x y : Word) : density m x y=((amp m x*amp m y:ℤ):ℂ)/32 := by
  simp [density]

noncomputable def ket (m x : Word) : ℂ := (amp m x:ℂ)/(Real.sqrt 32:ℂ)

private theorem norm_sq : ((Real.sqrt 32:ℝ):ℂ)*((Real.sqrt 32:ℝ):ℂ)=32 := by
  rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤32)]
  norm_num

theorem ket_outer (m x y : Word) : ket m x*starRingEnd ℂ (ket m y)=density m x y := by
  simp [ket,density,div_mul_div_comm,norm_sq]

theorem ket_overlap (m n : Word) : (∑x : Word,starRingEnd ℂ (ket m x)*ket n x)=if m=n then 1 else 0 := by
  have sum : (∑x : Word,(amp m x:ℂ)*(amp n x:ℂ))=if m=n then 32 else 0 := by
    have h := congrArg (fun z : ℤ=>(z:ℂ)) (overlap_eq m n)
    simp only [overlap] at h
    push_cast at h
    exact h
  simp [ket,div_mul_div_comm,norm_sq,←Finset.sum_div,sum]
  split <;> norm_num

theorem trace_one (m : Word) (i : Fin 5) (a c : Bool) :
    (∑x : Word,if x i=a then density m x (Function.update x i c) else 0)=if a=c then (1/2:ℂ) else 0 := by
  have term : (∑x : Word,if x i=a then density m x (Function.update x i c) else 0)=(one m i a c:ℂ)/32 := by
    simp only [one,Int.cast_sum,Finset.sum_div,density_entry]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hit : x i=a <;> simp [hit]
  rw [term,one_eq]
  by_cases equal : a=c <;> norm_num [equal]

theorem trace_two (m : Word) (i j : Fin 5) (ne : i≠j) (a b c d : Bool) :
    (∑x : Word,if x i=a ∧ x j=b then density m x (Function.update (Function.update x i c) j d) else 0)=
      if a=c ∧ b=d then (1/4:ℂ) else 0 := by
  have term : (∑x : Word,if x i=a ∧ x j=b then density m x (Function.update (Function.update x i c) j d) else 0)=
      (two m i j a b c d:ℂ)/32 := by
    simp only [two,Int.cast_sum,Finset.sum_div,density_entry]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hit : x i=a ∧ x j=b <;> simp [hit]
  rw [term,two_eq m i j ne]
  by_cases equal : a=c ∧ b=d <;> norm_num [equal]

end PhysicalPnp.PairHiddenQuantumBlock
