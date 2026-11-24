import PhysicalPnp.VerifierMaskHornPaddingMass
import PhysicalPnp.VerifierMaskHybrid

/-! The sign-slot scan recovers its top phase at the end of each complete
prefixed clause, even if the following bytes are malformed. Combined with
the six-choice bound, this gives a relative single-shot Born bound. -/
namespace PhysicalPnp.VerifierMaskHornPaddingMass

open VerifierMaskSlots (slots next)
open VerifierMaskSlotSuperposition (h born born_count)
open VerifierProjectionLine (Fiber)
open VerifierMaskHornPadding (records block)
open private frame from PhysicalPnp.HistoryCNF

private theorem digits (ds tail : Word) :
    (slots .tag (BinarySATRaw.digitsCode ds++tail)).count true=(slots .clause tail).count true := by
  induction ds with
  | nil=>simp [BinarySATRaw.digitsCode,frame,slots,next,List.count_cons]
  | cons b ds ih=>
    change (slots .tag (true::b::(BinarySATRaw.digitsCode ds++tail))).count true=_
    simp [slots,next,List.count_cons,ih]

private theorem clause (c : List BinarySATRaw.Literal) (tail : Word) :
    (slots .clause (BinarySATRaw.clauseCode c++tail)).count true=c.length+(slots .top tail).count true := by
  induction c with
  | nil=>simp [BinarySATRaw.clauseCode,frame,slots,next,List.count_cons]
  | cons l c ih=>
    change (slots .clause (true::l.2::((BinarySATRaw.digitsCode l.1++BinarySATRaw.clauseCode c)++tail))).count true=_
    simp [List.append_assoc,slots,next,List.count_cons,digits,ih]
    omega

private theorem row_slots (c : List BinarySATRaw.Literal) (x : Word) :
    h ((true::BinarySATRaw.clauseCode c)++x)=c.length+h x := by
  simp [h,slots,next,List.count_cons,clause]

theorem records_count (R : BinarySATRaw.Formula) (x : Word) : h (records R++x)=(R.map List.length).sum+h x := by
  induction R with
  | nil=>simp [records]
  | cons c R ih=>
    change h (((true::BinarySATRaw.clauseCode c)++records R)++x)=_
    rw [List.append_assoc,row_slots,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem records_slots (names : List Word) (x : Word) : h (records (names.map block)++x)=4*names.length+h x := by
  rw [records_count]
  simp [List.map_map,Function.comp_def,block,Nat.mul_comm]

theorem one_slots (ds x : Word) : h ((true::BinarySATRaw.clauseCode (block ds))++x)=4+h x :=
  row_slots (block ds) x

theorem pad_slots (r : ℕ) (x : Word) : h (VerifierMaskHornPadding.pad r x)=4*r+h x := by
  simpa [VerifierMaskHornPadding.pad,VerifierMaskHornPadding.prefix_eq,VerifierMaskHornPadding.rawRows,
    List.map_map,Function.comp_def] using records_slots ((List.range r).map Nat.bits) x

private theorem ratio (a b t s : ℕ) (bound : a≤6^t*b) :
    (a:ℝ)/2^(4*t+s)≤(3/8:ℝ)^t*((b:ℝ)/2^s) := by
  have real_ : (a:ℝ)≤(6:ℝ)^t*(b:ℝ) := by exact_mod_cast bound
  calc
    _ ≤ ((6:ℝ)^t*b)/2^(4*t+s) := div_le_div_of_nonneg_right real_ (by positivity)
    _ = _ := by
      rw [pow_add,pow_mul,show (3/8:ℝ)=6/2^4 by norm_num,div_pow]
      ring

theorem records_born (names : List Word) (x : Word) :
    born (records (names.map block)++x)≤(3/8:ℝ)^names.length*born x := by
  simp only [born_count,records_slots]
  exact ratio _ _ _ _ (records_upper names x)

theorem pad_born (r : ℕ) (x : Word) : born (VerifierMaskHornPadding.pad r x)≤(3/8:ℝ)^r*born x := by
  simp only [born_count,pad_slots]
  exact ratio _ _ _ _ (pad_upper r x)

private theorem capacity (x : Word) : Nat.card (Fiber x true)≤2^(h x) := by
  have parts:=VerifierMaskHybrid.rejected_card x
  omega

theorem pad_mass (r : ℕ) (x : Word) : Nat.card (Fiber (VerifierMaskHornPadding.pad r x) true)≤6^r*2^(h x) :=
  (pad_upper r x).trans (Nat.mul_le_mul_left _ (capacity x))

theorem pad_probability (r : ℕ) (x : Word) : born (VerifierMaskHornPadding.pad r x)≤(3/8:ℝ)^r := by
  have unit:born x≤1 := by
    rw [born_count,div_le_one (by positivity)]
    exact_mod_cast capacity x
  exact (pad_born r x).trans (by simpa using mul_le_mul_of_nonneg_left unit (by positivity : 0≤(3/8:ℝ)^r))

end PhysicalPnp.VerifierMaskHornPaddingMass
