import PhysicalPnp.VerifierMaskHornPaddingMassSign
import PhysicalPnp.VerifierMaskHornPaddingMassSlots

/-! Tautological rows ensure a multiplicative number of accepting masks,
even when a partial suffix mask leaves several possible assignments. Rows
sharing the same name must all use its common value. The latter gives a
factor of at most two over three choices per row, independently of r. -/
namespace PhysicalPnp.VerifierMaskHornPaddingMass

open BinarySATRaw (code)
open VerifierMaskHornPadding (records block)
open VerifierProjectionLine (Fiber)
open VerifierMaskSlotSuperposition (h born born_count)
open private none_zero from PhysicalPnp.VerifierMaskHornPaddingMass

theorem prepend_lower (ds : Word) (R : BinarySATRaw.Formula) :
    3*Nat.card (Fiber (code R) true)≤Nat.card (Fiber (code (block ds::R)) true) := by
  have eq:=repeat_exact ds 0 R
  simp only [Nat.zero_add,List.replicate_one,List.singleton_append,pow_one] at eq
  rw [eq]
  exact Nat.mul_le_mul_left _ (compatible_bounds ds R).1

private theorem many_lower (names : List Word) (R : BinarySATRaw.Formula) :
    3^names.length*Nat.card (Fiber (code R) true)≤Nat.card (Fiber (code (names.map block++R)) true) := by
  induction names with
  | nil=>simp
  | cons ds ss ih=>
    simp only [List.map_cons,List.cons_append,List.length_cons,pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 3 ih).trans (prepend_lower ds _)

theorem records_lower (names : List Word) (x : Word) :
    3^names.length*Nat.card (Fiber x true)≤Nat.card (Fiber (records (names.map block)++x) true) := by
  cases ok:HistoryCNF.parse x with
  | none=>simp [none_zero x ok]
  | some F=>
    obtain ⟨R,rfl,_⟩:=(BinarySATRaw.parse_iff ..).mp ok
    rw [VerifierMaskHornPadding.concat]
    exact many_lower names R

theorem pad_lower (r : ℕ) (x : Word) : 3^r*Nat.card (Fiber x true)≤Nat.card (Fiber (VerifierMaskHornPadding.pad r x) true) := by
  simpa [VerifierMaskHornPadding.pad,VerifierMaskHornPadding.prefix_eq,VerifierMaskHornPadding.rawRows,
    List.map_map,Function.comp_def] using records_lower ((List.range r).map Nat.bits) x

theorem repeat_upper (ds : Word) (r : ℕ) (x : Word) :
    Nat.card (Fiber (records (List.replicate r (block ds))++x) true)≤(2*3^r)*Nat.card (Fiber x true) := by
  cases parsed:HistoryCNF.parse x with
  | none=>
    have full:HistoryCNF.parse (records (List.replicate r (block ds))++x)=none := by
      rw [VerifierMaskHornPadding.parse_records,parsed]; rfl
    simp [none_zero _ full,none_zero _ parsed]
  | some F=>
    obtain ⟨R,rfl,_⟩:=(BinarySATRaw.parse_iff ..).mp parsed
    rw [VerifierMaskHornPadding.concat]
    cases r with
    | zero=>simp; omega
    | succ r=>
      rw [repeat_exact]
      exact (Nat.mul_le_mul_left _ (compatible_bounds ds R).2).trans_eq (by ring)

theorem repeat_lower (ds : Word) (r : ℕ) (x : Word) :
    3^r*Nat.card (Fiber x true)≤Nat.card (Fiber (records (List.replicate r (block ds))++x) true) := by
  simpa using records_lower (List.replicate r ds) x

private theorem scale (m r s : ℕ) :
    ((3:ℝ)^r*m)/2^(4*r+s)=(3/16:ℝ)^r*((m:ℝ)/2^s) := by
  rw [pow_add,pow_mul,show (3/16:ℝ)=3/2^4 by norm_num,div_pow]
  ring

theorem repeat_born (ds : Word) (r : ℕ) (x : Word) :
    born (records (List.replicate r (block ds))++x)≤(2*(3/16:ℝ)^r)*born x := by
  let y:=records (List.replicate r (block ds))++x
  have hs:h y=4*r+h x := by simpa [y] using records_slots (List.replicate r ds) x
  have upper: (Nat.card (Fiber y true):ℝ)≤(2*(3:ℝ)^r)*(Nat.card (Fiber x true):ℝ) := by exact_mod_cast repeat_upper ds r x
  change born y≤_
  rw [born_count,born_count,hs]
  calc
    _ ≤ ((2*(3:ℝ)^r)*Nat.card (Fiber x true))/2^(4*r+h x) := div_le_div_of_nonneg_right upper (by positivity)
    _ = _ := by rw [mul_assoc,mul_div_assoc,scale,mul_assoc]

theorem records_born_lower (names : List Word) (x : Word) :
    (3/16:ℝ)^names.length*born x≤born (records (names.map block)++x) := by
  rw [born_count,born_count,records_slots,←scale]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast records_lower names x

theorem repeat_born_lower (ds : Word) (r : ℕ) (x : Word) :
    (3/16:ℝ)^r*born x≤born (records (List.replicate r (block ds))++x) := by
  simpa using records_born_lower (List.replicate r ds) x

/-- An empty source formula leaves the repeated padding name entirely free,
so the factor of two in `repeat_upper` is attained at every positive r. -/
theorem empty_exact (ds : Word) (r : ℕ) :
    Nat.card (Fiber (code (List.replicate (r+1) (block ds))) true)=2*3^(r+1) := by
  have choices (b : Bool) : Nat.card (Fixed ds b [])=1 := by
    haveI : Unique (Fixed ds b []) :=
      ⟨⟨⟨fun j=>Fin.elim0 j,fun _=>b,rfl,(fun j=>Fin.elim0 j),fun j=>Fin.elim0 j⟩⟩,
       fun _=>Subtype.ext (funext (fun j=>Fin.elim0 j))⟩
    exact Nat.card_unique
  simpa [compatibleCount,choices,Nat.mul_comm] using repeat_exact ds r []

end PhysicalPnp.VerifierMaskHornPaddingMass
