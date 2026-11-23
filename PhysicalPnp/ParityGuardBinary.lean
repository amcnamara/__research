import PhysicalPnp.CubicEncodingPhase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common signed parity program can be implemented by changing only
unit and double-unit positive strengths on a fixed set of measurements.
The source outcomes may obey arbitrary dependencies. -/
namespace PhysicalPnp.ParityGuardBinary

open CubicEncoding (sign)

def pinCount (I : Type*) [Fintype I] (R : ℕ) := 2*R*Fintype.card I+1
abbrev Site (I : Type*) [Fintype I] (R : ℕ) := (I × (Bool × Fin R)) ⊕ Fin (pinCount I R)

theorem site_count (I : Type*) [Fintype I] (R : ℕ) : Fintype.card (Site I R)=4*R*Fintype.card I+1 := by
  simp [Site,pinCount]; ring

def raise (z : ℤ) (b : Bool) := (if b then -z else z).toNat
def level (a : ℕ) (j : Fin R) : ℕ := 1+if j.val<a then 1 else 0

def strength [Fintype I] (c : I→ℤ) : Site I R→ℕ
  | .inl (i,b,j) => level (raise (c i) b) j
  | .inr _ => 1

theorem binary_strength [Fintype I] (c : I→ℤ) (s : Site I R) : strength c s=1 ∨ strength c s=2 := by
  rcases s with ⟨i,b,j⟩|j
  · by_cases h : j.val<raise (c i) b <;> simp [strength,level,h]
  · exact .inl rfl

/-- The programmed strength never changes what any mounted measurement reads. -/
def outcome [Fintype I] (q : I→Bool) (g : Bool) : Site I R→Bool
  | .inl (i,false,_) => q i
  | .inl (i,true,_) => g ^^ q i
  | .inr _ => g

def source [Fintype I] (offset : ℤ) (c : I→ℤ) (q : I→Bool) := offset+∑i,c i*sign (q i)

/-- Every physical measurement prefers the value true, whose sign is −1. -/
def energy [Fintype I] (R : ℕ) (offset : ℤ) (c : I→ℤ) (q : I→Bool) (g : Bool) :=
  offset+∑s : Site I R,(strength c s:ℤ)*sign (outcome q g s)

private theorem below (a R : ℕ) (bound : a≤R) :
    (Finset.univ.filter (fun j : Fin R=>j.val<a)).card=a := by
  let e : ↥(Finset.univ.filter (fun j : Fin R=>j.val<a)) ≃ Fin a :=
    { toFun := fun j=>⟨j.val.val,(Finset.mem_filter.mp j.property).2⟩
      invFun := fun j=>⟨⟨j.val,lt_of_lt_of_le j.isLt bound⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

theorem levels (a R : ℕ) (bound : a≤R) : (∑j : Fin R,(level a j:ℤ))=R+(a:ℤ) := by
  have h (j : Fin R) : (level a j:ℤ)=1+if j.val<a then (1:ℤ) else 0 := by
    by_cases small : j.val<a <;> simp [level,small]
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Finset.sum_boole,below a R bound]

def group (R : ℕ) (z : ℤ) (b : Bool) : ℤ := R+(raise z b:ℕ)

theorem difference (R : ℕ) (z : ℤ) : group R z false-group R z true=z := by
  simp only [group,raise,Bool.false_eq_true,if_false,if_true]
  linarith [Int.toNat_sub_toNat_neg z]

theorem raised_le (R : ℕ) (z : ℤ) (h : |z|≤R) (b : Bool) : raise z b≤R := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  cases b <;> simp [raise] <;> omega

theorem group_range (R : ℕ) (z : ℤ) (h : |z|≤R) (b : Bool) :
    0≤group R z b ∧ group R z b≤2*(R:ℤ) := by
  have bound := raised_le R z h b
  unfold group
  omega

theorem grouped [Fintype I] (R : ℕ) (offset : ℤ) (c : I→ℤ)
    (cap : ∀i,|c i|≤R) (q : I→Bool) (g : Bool) :
    energy R offset c q g=offset+
      (∑i,(group R (c i) false*sign (q i)+group R (c i) true*sign (g ^^ q i)))+
      (pinCount I R:ℤ)*sign g := by
  have terms (i : I) (b : Bool) (v : ℤ) :
      (∑j : Fin R,(level (raise (c i) b) j:ℤ)*v)=group R (c i) b*v := by
    rw [←Finset.sum_mul,levels _ R (raised_le R _ (cap i) b)]
    rfl
  simp only [energy,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    strength,outcome,Nat.cast_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,terms]
  rw [←add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm ..

theorem active [Fintype I] (R : ℕ) (offset : ℤ) (c : I→ℤ) (cap : ∀i,|c i|≤R) (q : I→Bool) :
    energy R offset c q true=source offset c q-pinCount I R := by
  rw [grouped R offset c cap]
  have term (i : I) : group R (c i) false*sign (q i)+group R (c i) true*sign (true ^^ q i)=c i*sign (q i) := by
    calc
      _ = (group R (c i) false-group R (c i) true)*sign (q i) := by
        rw [CubicEncoding.sign_xor,show sign true=(-1:ℤ) from rfl]; ring
      _ = _ := by rw [difference]
  simp only [term,source,show sign true=(-1:ℤ) from rfl]
  ring

theorem inactive_gap [Fintype I] (R : ℕ) (offset : ℤ) (c : I→ℤ) (cap : ∀i,|c i|≤R) (q : I→Bool) :
    energy R offset c q true+2≤energy R offset c q false := by
  rw [grouped R offset c cap,grouped R offset c cap]
  have one (i : I) :
      group R (c i) false*sign (q i)+group R (c i) true*sign (true ^^ q i) ≤
      (group R (c i) false*sign (q i)+group R (c i) true*sign (false ^^ q i))+4*R := by
    obtain ⟨lo,hi⟩ := group_range R (c i) (cap i) true
    cases h : q i <;> simp [sign] <;> omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total ⊢
  simp only [show sign true=(-1:ℤ) from rfl,show sign false=(1:ℤ) from rfl,pinCount,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith

/-- A state x may generate correlated, duplicate, or constant source
outcomes. Minimization over this arbitrary source state space commutes
with the lift and forces the added guard true. -/
theorem minimum_iff [Fintype I] (R : ℕ) (offset : ℤ) (c : I→ℤ) (cap : ∀i,|c i|≤R)
    (q : X→I→Bool) (x : X) (g : Bool) :
    (∀y h,energy R offset c (q x) g≤energy R offset c (q y) h) ↔
    g=true ∧ ∀y,source offset c (q x)≤source offset c (q y) := by
  constructor
  · intro opt
    have pinned : g=true := by
      cases g with
      | true => rfl
      | false => have h := opt x true; have bad := inactive_gap R offset c cap (q x); omega
    subst g
    exact ⟨rfl,fun y=>by have h := opt y true; simpa only [active R offset c cap,sub_le_sub_iff_right] using h⟩
  · rintro ⟨rfl,best⟩ y h
    have base : energy R offset c (q x) true≤energy R offset c (q y) true := by
      simpa only [active R offset c cap,sub_le_sub_iff_right] using best y
    cases h with
    | false => have gap := inactive_gap R offset c cap (q y); omega
    | true => exact base

end PhysicalPnp.ParityGuardBinary
