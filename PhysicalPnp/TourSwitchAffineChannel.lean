import PhysicalPnp.TourSwitchAffinePrime
import Mathlib.FieldTheory.Finite.Basic

/-! A public two-layer graph on a prime number of lanes. Each participant
knows one affine pair, including its two offsets. Only a single exact
deterministic message crosses the cut. The sharp alphabet size is p−1. -/
namespace PhysicalPnp.TourSwitchAffineChannel

open TourSwitchAffinePrime (Chart Tour)
variable {p : ℕ} [Fact p.Prime]

structure Port (p : ℕ) where
  scale : (ZMod p)ˣ
  b : ZMod p
  c : ZMod p
  different : b ≠ c

def pair (u v : Port p) : Chart 1 p where
  a := ![u.scale.val,v.scale.val]
  b := ![u.b,v.b]
  c := ![u.c,v.c]
  nonzero := by intro i; fin_cases i; exact u.scale.ne_zero; exact v.scale.ne_zero
  different := by intro i; fin_cases i; exact u.different; exact v.different

theorem tour_pair (u v : Port p) : Tour (pair u v) ↔ u.scale*v.scale=1 := by
  rw [TourSwitchAffinePrime.tour_iff_slope]
  change (List.ofFn (![u.scale.val,v.scale.val] : Fin 2 → ZMod p)).prod=1 ↔ _
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

def standard (a : (ZMod p)ˣ) : Port p := ⟨a,0,1,zero_ne_one⟩

def Exact {Γ : Type*} (send : Port p → Γ) (receive : Γ → Port p → Bool) : Prop :=
  ∀ u v, receive (send u) v=true ↔ Tour (pair u v)

theorem same_message_same_scale {Γ : Type*} {send : Port p → Γ} {receive : Γ → Port p → Bool}
    (works : Exact send receive) {u v : Port p} (same : send u=send v) : u.scale=v.scale := by
  let tail := standard u.scale⁻¹
  have accepted : receive (send u) tail=true := (works ..).2 ((tour_pair ..).2 (mul_inv_cancel _))
  rw [same] at accepted
  have other : v.scale*u.scale⁻¹=1 := (tour_pair ..).1 ((works ..).1 accepted)
  exact (mul_inv_eq_one.mp other).symm

theorem natural_protocol : Exact (fun u : Port p => u.scale) (fun a v => decide (a*v.scale=1)) := by
  intro u v; simp [tour_pair]

theorem alphabet_iff (Γ : Type*) [Fintype Γ] :
    (∃ (s : Port p → Γ) (r : Γ → Port p → Bool), Exact s r) ↔ p-1 ≤ Fintype.card Γ := by
  rw [←ZMod.card_units p]
  constructor
  · rintro ⟨s,r,correct⟩
    exact Fintype.card_le_of_injective (s ∘ standard) (fun _ _ eq => same_message_same_scale correct eq)
  · intro room
    classical
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
    refine ⟨fun u => e u.scale,fun msg v => decide (msg=e v.scale⁻¹),?_⟩
    intro u v
    simp [e.injective.eq_iff,tour_pair,eq_inv_iff_mul_eq_one]

theorem bits_iff (h : ℕ) : (∃ (s : Port p → Fin h → Bool) (r : (Fin h → Bool) → Port p → Bool),
    Exact s r) ↔ p-1 ≤ 2^h := by simpa using alphabet_iff (p := p) (Fin h → Bool)

end PhysicalPnp.TourSwitchAffineChannel
