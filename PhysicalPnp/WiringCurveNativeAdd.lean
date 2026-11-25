import PhysicalPnp.BinarySATWindows
import PhysicalPnp.BinarySATRaw
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-! Digit-by-digit comparison of canonical numeric names to a saved name
plus a bounded offset. The carry has the same fixed width as the public
offset, regardless of the lengths of either input name. -/
namespace PhysicalPnp.WiringCurve.Native

abbrev Offset := Fin 32

def num (ds : Word) := ds.foldr Nat.bit 0
def Canonical (ds : Word) : Prop := ds=(num ds).bits

theorem num_cons (b : Bool) (ds : Word) : num (b::ds)=b.toNat+2*num ds := by
  cases b <;> simp [num,Nat.bit_true,Nat.bit_false]
  omega

theorem num_bits (n : ℕ) : num n.bits=n := by
  induction n using Nat.binaryRec' with
  | z=>simp [num]
  | f b n hn ih=>rw [Nat.bits_append_bit n b hn];change Nat.bit b (num n.bits)=_;rw [ih]

theorem canonical_bits (n : ℕ) : Canonical n.bits := by simp [Canonical,num_bits]

private theorem canonical_zero {xs : Word} (h : Canonical xs) : num xs=0 ↔ xs=[] := by
  constructor
  · intro eq;simpa [Canonical,eq] using h
  · rintro rfl;rfl

theorem canonical_tail {d : Bool} {ds : Word} (ok : Canonical (d::ds)) : Canonical ds := by
  change d::ds=(Nat.bit d (num ds)).bits at ok
  by_cases z:Nat.bit d (num ds)=0
  · simp [z] at ok
  · have valid : num ds=0 → d=true:=by intro zero;cases d <;> simp_all [Nat.bit_false]
    rw [Nat.bits_append_bit _ _ valid] at ok;exact (List.cons.inj ok).2

/-- The empty numeral is canonical for zero; a nonempty one must end in a one. -/
def lastDigit : Bool→Word→Bool | init,[]=>init | _,d::ds=>lastDigit d ds

theorem last_canonical (ds : Word) : lastDigit true ds=true ↔ Canonical ds := by
  induction ds with
  | nil=>simp [lastDigit,Canonical,num]
  | cons d ds ih=>
    cases ds with
    | nil=>cases d <;> simp [lastDigit,Canonical,num,Nat.bit_true,Nat.bit_false]
    | cons v vs=>
      change lastDigit true (v::vs)=true ↔ _
      rw [ih];constructor
      · intro ok
        have nonzero : num (v::vs)≠0:=fun z=>List.noConfusion ((canonical_zero ok).mp z)
        have nz : num (v::vs)=0 → d=true:=fun h=>(nonzero h).elim
        change d::v::vs=(Nat.bit d (num (v::vs))).bits
        rw [Nat.bits_append_bit _ _ nz];exact congrArg (List.cons d) ok
      · exact canonical_tail

def half (c : Offset) (b : Bool) : Offset := ⟨(c.val+b.toNat)/2,by cases b <;> simp <;> omega⟩
def low (c : Offset) (ref out : Bool) := decide ((c.val+ref.toNat)%2=out.toNat)

def compare (carry : Offset) : Word→Word→Bool
  | [],ref=>decide (ref=[] ∧ carry.val=0)
  | d::ds,ref=>
    let b:=ref.headD false
    low carry b d && compare (half carry b) ds ref.tail

/-- All reference bits are accounted for, including a carry past its last digit. -/
theorem compare_iff (carry : Offset) (out ref : Word) (ok : Canonical ref) :
    compare carry out ref=true ↔ num out=num ref+carry.val := by
  induction out generalizing carry ref with
  | nil=>simp only [compare,decide_eq_true_eq,show num []=0 by rfl]
         rw [←canonical_zero ok];omega
  | cons d ds ih=>
    have hdt:d.toNat≤1:=by cases d <;> decide
    cases ref with
    | nil=>
      simp only [compare,List.headD_nil,List.tail_nil,Bool.and_eq_true,low,decide_eq_true_eq,ih _ _ ok,num_cons]
      change ((carry.val+0)%2=d.toNat ∧ num ds=0+(carry.val+0)/2) ↔ d.toNat+2*num ds=0+carry.val
      omega
    | cons b bs=>
      simp only [compare,List.headD_cons,List.tail_cons,Bool.and_eq_true,low,decide_eq_true_eq,ih _ _ (canonical_tail ok),num_cons]
      change ((carry.val+b.toNat)%2=d.toNat ∧ num ds=num bs+(carry.val+b.toNat)/2) ↔ _
      omega

end PhysicalPnp.WiringCurve.Native
