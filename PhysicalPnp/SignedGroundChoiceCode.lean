import PhysicalPnp.SignedGroundMedian

/-! Two raw spins per block with one attractive bond have exactly three
ground configurations. A local decoder exposes the three alternatives.
This changes the output map in the literal-port lower bound. -/

namespace PhysicalPnp.SignedGroundChoiceCode

open SignedGroundMedian (Covers energy)

abbrev Site (b : ℕ) := Fin b × Bool
abbrev State (b : ℕ) := Site b → Bool

def network (b : ℕ) : SignedCut.Network (Site b) (Fin b) :=
  ⟨fun i => (i,false), fun i => (i,true), fun _ => false⟩

def bias (p : Site b) (spin : Bool) : ℝ := if p.2 = spin then 0 else 1

def cost (s : State b) := energy (network b) (fun _ => 1) bias s

def encode (u : Fin 3) (i : Bool) : Bool := if i then decide (u≠0) else decide (u=2)

def decode (a b : Bool) : Option (Fin 3) :=
  match a,b with
  | false,false => some 0
  | false,true => some 1
  | true,true => some 2
  | true,false => none

private theorem law : ∀ u : Fin 3, decode (encode u false) (encode u true) = some u := by decide

private theorem inverse : ∀ a b : Bool, ∀ u : Fin 3, decode a b=some u →
    encode u false=a ∧ encode u true=b := by decide

def state (u : Fin b → Fin 3) (p : Site b) := encode (u p.1) p.2

def invalid (s : State b) := Finset.univ.filter (fun i => (decode (s (i,false)) (s (i,true))).isNone)

theorem count_cost (s : State b) : cost s=(b:ℝ)+2*((invalid s).card:ℝ) := by
  have block (i : Fin b) :
      (IsingSignedPatch.edgeCost false (s (i,false)) (s (i,true)) : ℝ) +
      (bias (i,false) (s (i,false)) + bias (i,true) (s (i,true))) =
      1+2*(if (decode (s (i,false)) (s (i,true))).isNone then (1:ℝ) else 0) := by
    cases a : s (i,false) <;> cases c : s (i,true) <;>
      norm_num [IsingSignedPatch.edgeCost,HotChain.mismatch,bias,decode]
  have sums := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin b))=Finset.univ) (fun i _ => block i)
  simp only [cost,energy,SignedCut.cost,network,one_mul,Fintype.sum_prod_type,Fintype.sum_bool]
  simpa only [invalid,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Finset.mul_sum,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,add_comm (bias (_,true) _)] using sums

theorem legal (s : State b) : cost s=b ↔ ∀ i, ∃ u, decode (s (i,false)) (s (i,true))=some u := by
  rw [count_cost]
  have zero : ((b:ℝ)+2*((invalid s).card:ℝ)=b) ↔ (invalid s).card=0 := by
    constructor
    · intro h
      exact_mod_cast (show ((invalid s).card:ℝ)=0 by linarith only [h])
    · intro h
      simp [h]
  rw [zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem]
  simp only [invalid,Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'
  intro i
  cases h : decode (s (i,false)) (s (i,true)) <;> simp

theorem state_cost (u : Fin b→Fin 3) : cost (state u)=b :=
  (legal _).mpr (fun i => ⟨u i,law (u i)⟩)

def groundEquiv (b : ℕ) : {s : State b // cost s=b} ≃ (Fin b → Fin 3) where
  toFun s i := (decode (s.1 (i,false)) (s.1 (i,true))).getD 0
  invFun u := ⟨state u,state_cost u⟩
  left_inv s := by
    apply Subtype.ext
    funext p
    obtain ⟨i,v⟩ := p
    obtain ⟨u,hu⟩ := (legal _).mp s.property i
    obtain ⟨hl,hr⟩ := inverse _ _ _ hu
    cases v <;> simp [state,hu,hl,hr]
  right_inv u := funext fun i => by simp [state,law]

theorem ground_count (b : ℕ) [Fintype {s : State b // cost s=b}] :
    Fintype.card {s : State b // cost s=b}=3^b := by
  simpa using Fintype.card_congr (groundEquiv b)

theorem no_pins (b : ℕ) : Covers (network b) (Fin.elim0 : Fin 0 → Site b) := by
  intro e neg
  contradiction

theorem counts (b : ℕ) : Fintype.card (Site b)=2*b ∧ Fintype.card (Fin b)=b := by
  simp [Nat.mul_comm]

end PhysicalPnp.SignedGroundChoiceCode
