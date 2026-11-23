import PhysicalPnp.ClauseWalshCharacters
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Positivity

/-! A fixed parity row and its XOR with a fresh guard can simulate either
sign of a public integer coefficient while every installed row prefers true.
Here `M` is an inclusive coefficient bound, so the padding `M+1` is positive
on unused slots too. The active guard has value true. -/
namespace PhysicalPnp.ParityGuard

open CubicEncoding (sign)

abbrev Cell (I : Type*) := Option (Bool × I)

def base (i : I) : Cell I := some (false,i)
def guarded (i : I) : Cell I := some (true,i)
def guard : Cell I := none

def outcome (q : I → Bool) (g : Bool) : Cell I → Bool
  | none => g
  | some (false,i) => q i
  | some (true,i) => g ^^ q i

def padding (M : ℕ) : ℤ := (M:ℤ)+1

def guardCoefficient (I : Type*) [Fintype I] (M : ℕ) : ℤ :=
  1+(Fintype.card I:ℤ)*padding M

def weight [Fintype I] (c : I→ℤ) (M : ℕ) : Cell I → ℤ
  | none => guardCoefficient I M
  | some (false,i) => padding M+c i
  | some (true,_) => padding M

def source [Fintype I] (offset : ℤ) (c : I→ℤ) (q : I→Bool) :=
  offset+∑i,c i*sign (q i)

def energy [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (q : I→Bool) (g : Bool) :=
  offset+guardCoefficient I M+∑e,weight c M e*sign (outcome q g e)

def penalty [Fintype I] (M : ℕ) (q : I→Bool) : ℤ :=
  1+∑i,padding M*(1+sign (q i))

theorem cell_count (I : Type*) [Fintype I] : Fintype.card (Cell I)=2*Fintype.card I+1 := by
  simp [Cell]

theorem cell_sum [Fintype I] (f : Cell I→ℤ) :
    (∑e,f e)=f guard+∑i,(f (base i)+f (guarded i)) := by
  simp [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,guard,base,guarded,
    Finset.sum_add_distrib,add_comm,add_left_comm]

theorem weight_pos [Fintype I] (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ)) (e : Cell I) :
    0<weight c M e := by
  cases e with
  | none => simp only [weight,guardCoefficient,padding]; positivity
  | some e =>
    rcases e with ⟨b,i⟩
    obtain ⟨lo,_⟩ := abs_le.mp (bound i)
    cases b <;> simp only [weight,padding] <;> omega

theorem preferred [Fintype I] (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ)) (e : Cell I) :
    ClauseWalsh.preferred (weight c M e)=true := decide_eq_true (weight_pos c M bound e)

theorem penalty_pos [Fintype I] (M : ℕ) (q : I→Bool) : 1≤penalty M q := by
  have h (i : I) : 0≤padding M*(1+sign (q i)) := by
    cases b : q i <;> simp [b,sign,padding]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>h i))

theorem identity [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (q : I→Bool) (g : Bool) :
    energy offset c M q g=source offset c q+(1+sign g)*penalty M q := by
  have pad : penalty M q=guardCoefficient I M+∑i,padding M*sign (q i) := by
    simp [penalty,guardCoefficient,mul_add,Finset.sum_add_distrib,add_assoc]
  have pairs : (∑i,((padding M+c i)*sign (q i)+padding M*(sign g*sign (q i))))=
      (∑i,c i*sign (q i))+(1+sign g)*(∑i,padding M*sign (q i)) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [energy,cell_sum,pad,source]
  simp only [base,guarded,guard,weight,outcome,CubicEncoding.sign_xor,pairs]
  ring

theorem active [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (q : I→Bool) :
    energy offset c M q true=source offset c q := by simp [identity,sign]

theorem inactive_gap [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (q : I→Bool) :
    source offset c q+2≤energy offset c M q false := by
  rw [identity]; have h := penalty_pos M q
  change _≤_+(1+1)*_; omega

theorem dominates [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (q : I→Bool) (g : Bool) :
    source offset c q≤energy offset c M q g := by
  cases g
  · have h := inactive_gap offset c M q; omega
  · rw [active]

/-- Outcomes may obey arbitrary constraints, including consistency as the
parities of one shared data assignment. Projection and active extension
preserve every minimizing data assignment, uniquely on the guard bit. -/
theorem minimizer_iff [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (rows : X→I→Bool) (x : X) (g : Bool) :
    (∀u h,energy offset c M (rows x) g≤energy offset c M (rows u) h) ↔
      g=true ∧ ∀u,source offset c (rows x)≤source offset c (rows u) := by
  constructor
  · intro best
    have fixed := best x true
    rw [active] at fixed
    have on : g=true := by
      cases g
      · have h := inactive_gap offset c M (rows x); omega
      · rfl
    refine ⟨on,fun u=>(dominates offset c M (rows x) g).trans ?_⟩
    simpa only [active] using best u true
  · rintro ⟨rfl,best⟩ u h
    rw [active]
    exact (best u).trans (dominates offset c M (rows u) h)

theorem threshold [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (rows : X→I→Bool) (cut : ℤ) :
    (∃x g,energy offset c M (rows x) g≤cut) ↔ ∃x,source offset c (rows x)≤cut := by
  constructor
  · rintro ⟨x,g,h⟩; exact ⟨x,(dominates ..).trans h⟩
  · rintro ⟨x,h⟩; exact ⟨x,true,by rwa [active]⟩

end PhysicalPnp.ParityGuard
