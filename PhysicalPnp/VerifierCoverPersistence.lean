import PhysicalPnp.VerifierCoverTypes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! Persistency for the half-integral cover relaxation. Move an integral
cover onto the integral coordinates of a minimum half cover. A second
feasible half assignment pays for every changed coordinate, so the
integral cost cannot go up. The argument also preserves all earlier pins. -/
namespace PhysicalPnp.VerifierCoverRelax

def label (b : Bool) : Fin 3 := if b then 2 else 0
def integral (a : Fin n → Bool) : Half n := fun i => label (a i)
def selected (a : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => a i=true)

private theorem label_val (b : Bool) : (label b).val=(if b then 2 else 0) := by cases b <;> rfl

theorem cost_integral (a : Fin n → Bool) : cost (integral a)=2*(selected a).card := by
  change (∑ i, (label (a i)).val)=_
  simp only [label_val,selected,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
  simp

theorem bit_injective : Function.Injective label := by decide

def pin (p : Pins n) (i : Fin n) (b : Bool) : Pins n := Function.update p i (some b)

theorem pin_iff {E : Edges n} {p : Pins n} {u : Half n} {i : Fin n} (free : p i=none) (b : Bool) :
    Feasible E (pin p i b) u ↔ Feasible E p u ∧ u i=label b := by
  constructor
  · rintro ⟨edges,agrees⟩
    constructor
    · refine ⟨edges,fun j v h => ?_⟩
      have ne : j≠i := by rintro rfl; rw [free] at h; contradiction
      exact agrees j v (by simpa [pin,Function.update_of_ne ne] using h)
    · exact Fin.ext ((agrees i b (by simp [pin])).trans (label_val b).symm)
  · rintro ⟨⟨edges,agrees⟩,atI⟩
    refine ⟨edges,fun j v h => ?_⟩
    by_cases ne : j=i
    · subst j
      have bv : b=v := by simpa [pin] using h
      simp [atI,bv,label_val]
    · exact agrees j v (by simpa [pin,Function.update_of_ne ne] using h)

/-- Resolve integral coordinates of the half cover in the target cover. -/
private def round (u : Fin 3) (b : Bool) := if u=1 then b else u=2

/-- On an integral coordinate, average half and integral inputs. On a
fractional coordinate, retain one half. -/
private def mix (u : Fin 3) (b : Bool) : Fin 3 :=
  if u=1 then 1 else if u=0 then (if b then 1 else 0) else (if b then 2 else 1)

private theorem per_edge : ∀ (u v : Fin 3) (a b : Bool),
    2≤u.val+v.val → 2≤(label a).val+(label b).val →
    2≤(label (round u a)).val+(label (round v b)).val ∧ 2≤(mix u a).val+(mix v b).val := by decide

private theorem balance : ∀ (u : Fin 3) (b : Bool),
    2*(mix u b).val+(label (round u b)).val=2*u.val+(label b).val := by decide

private theorem agree_round : ∀ b a : Bool, round (label b) a=b := by decide
private theorem agree_mix : ∀ b : Bool, mix (label b) b=label b := by decide

def Optimal (E : Edges n) (p : Pins n) (u : Half n) := Feasible E p u ∧ ∀ v, Feasible E p v → cost u≤cost v

/-- Every cover respecting the current pins can take all integral coordinates
of an optimum half cover simultaneously without increasing cardinality. -/
theorem persistent {E : Edges n} {p : Pins n} {u : Half n} (opt : Optimal E p u)
    (a : Fin n → Bool) (ok : Feasible E p (integral a)) :
    ∃ b : Fin n → Bool, Feasible E p (integral b) ∧ cost (integral b)≤cost (integral a) ∧
      ∀ i v, u i=label v → b i=v := by
  let b (i : Fin n) := round (u i) (a i)
  let w (i : Fin n) := mix (u i) (a i)
  have edges (e) (he : e∈E) := per_edge (u e.1) (u e.2) (a e.1) (a e.2) (opt.1.1 e he) (ok.1 e he)
  have pins (i v) (hv : p i=some v) : u i=label v ∧ a i=v := by
    refine ⟨Fin.ext ((opt.1.2 i v hv).trans (label_val v).symm),bit_injective ?_⟩
    exact Fin.ext ((ok.2 i v hv).trans (label_val v).symm)
  have rwOk : Feasible E p w := by
    refine ⟨fun e he => (edges e he).2,fun i v hv => ?_⟩
    obtain ⟨hu,ha⟩ := pins i v hv
    simp [w,hu,ha,agree_mix,label_val]
  have fixed (i v) (h : u i=label v) : b i=v := by simp [b,h,agree_round]
  have bOk : Feasible E p (integral b) := by
    refine ⟨fun e he => (edges e he).1,fun i v hv => ?_⟩
    rw [integral,fixed i v (pins i v hv).1,label_val]
  have total : 2*cost w+cost (integral b)=2*cost u+cost (integral a) := by
    simp only [cost,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => balance (u i) (a i))
  have least := opt.2 w rwOk
  exact ⟨b,bOk,by omega,fixed⟩

/-- A child whose relaxation price does not rise can absorb any integral
solution from the parent, with the same integer budget. -/
theorem keeps_budget {E : Edges n} {p : Pins n} {u v : Half n} {i : Fin n} {b : Bool}
    (free : p i=none) (opt : Optimal E p u) (child : Feasible E (pin p i b) v) (same : cost v=cost u)
    {a : Fin n → Bool} (ok : Feasible E p (integral a)) :
    ∃ a', Feasible E (pin p i b) (integral a') ∧ cost (integral a')≤cost (integral a) := by
  obtain ⟨parent,fixed⟩ := (pin_iff free b).mp child
  have optV : Optimal E p v := ⟨parent,fun y hy => same ▸ opt.2 y hy⟩
  obtain ⟨a',good,cap,coords⟩ := persistent optV a ok
  exact ⟨a',(pin_iff free b).mpr ⟨good,by simp [integral,coords i b fixed]⟩,cap⟩

end PhysicalPnp.VerifierCoverRelax
