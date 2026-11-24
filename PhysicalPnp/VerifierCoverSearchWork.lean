import PhysicalPnp.VerifierCoverSearch
import Mathlib.Tactic.Ring

/-! Charge every half-cover oracle call, including both speculative child
tests at nodes where only one branch is ultimately taken. The available
measure is the doubled integer budget minus the doubled relaxation price. -/
namespace PhysicalPnp.VerifierCoverSearch

open VerifierCoverRelax
open private empty carry both same choose Domain smaller from PhysicalPnp.VerifierCoverSearch

private def allowance (t B : ℕ) (o : Option (Half n)) := match o with
  | none => 0
  | some u => if cost u≤B then 2*t*2^(B-cost u) else 0

private theorem child_price {E : Edges n} {O : Solver n} (cert : Certified E O)
    {p : Pins n} {i : Fin n} (free : p i=none) {u : Half n} (opt : Optimal E p u) (b : Bool)
    {v : Half n} (found : O (pin p i b)=some v) : cost u≤cost v :=
  opt.2 _ (((pin_iff free b).mp (cert.optimal _ _ found).1).1)

private theorem child_cap {E : Edges n} {O : Solver n} (cert : Certified E O)
    {p : Pins n} {i : Fin n} (free : p i=none) {u : Half n} (opt : Optimal E p u)
    (t B : ℕ) (b : Bool) : allowance t B (O (pin p i b))≤2*t*2^(B-cost u) := by
  cases h : O (pin p i b) with
  | none => simp [allowance]
  | some v =>
    have le := child_price cert free opt b h
    by_cases inside : cost v≤B
    · simp only [allowance,inside,↓reduceIte]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    · simp [allowance,inside]

private theorem strict_cap {E : Edges n} {O : Solver n} (cert : Certified E O)
    {p : Pins n} {i : Fin n} (free : p i=none) {u : Half n} (opt : Optimal E p u)
    (t B : ℕ) (b : Bool) (more : same u (O (pin p i b))=false) :
    2*allowance t B (O (pin p i b))≤2*t*2^(B-cost u) := by
  cases h : O (pin p i b) with
  | none => simp [allowance]
  | some v =>
    have le := child_price cert free opt b h
    have ne : cost v≠cost u := by simpa [same,h] using more
    by_cases inside : cost v≤B
    · simp only [allowance,inside,↓reduceIte]
      calc
        _ = 2*t*2^(B-cost v+1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    · simp [allowance,inside]

private theorem walk_work {E : Edges n} {O : Solver n} (cert : Certified E O) (B : ℕ)
    (is : List (Fin n)) (p : Pins n) (nd : is.Nodup) (dom : Domain p is) :
    (walk O B is p (O p)).probes≤allowance is.length B (O p) := by
  induction is generalizing p with
  | nil =>
    cases O p with
    | none => rfl
    | some u => by_cases cap : cost u≤B <;> simp [walk,allowance,cap,empty]
  | cons i is ih =>
    cases got : O p with
    | none => rfl
    | some u =>
      by_cases cap : cost u≤B
      · have free := (dom i).mpr List.mem_cons_self
        have opt := cert.optimal _ _ got
        have rec (b : Bool) := ih (pin p i b) (List.nodup_cons.mp nd).2 (smaller dom nd b)
        let A:=2*is.length*2^(B-cost u)
        have weak (b : Bool) : (walk O B is (pin p i b) (O (pin p i b))).probes≤A :=
          (rec b).trans (child_cap cert free opt _ _ b)
        have strong (b : Bool) (h : same u (O (pin p i b))=false) :
            2*(walk O B is (pin p i b) (O (pin p i b))).probes≤A :=
          (Nat.mul_le_mul_left 2 (rec b)).trans (strict_cap cert free opt _ _ b h)
        have room : 2+A≤2*(is.length+1)*2^(B-cost u) := by
          have positive : 1≤2^(B-cost u) := Nat.one_le_pow _ _ (by decide)
          calc
            2+A ≤ 2*2^(B-cost u)+A := Nat.add_le_add_right (by omega) _
            _ = _ := by dsimp [A]; ring
        simp only [walk,allowance,cap,↓reduceIte,List.length_cons]
        apply le_trans _ room
        cases low : same u (O (pin p i false)) with
        | true => simpa only [choose,low,↓reduceIte,carry] using Nat.add_le_add_left (weak false) 2
        | false =>
          cases high : same u (O (pin p i true)) with
          | true => simpa only [choose,low,high,↓reduceIte,carry] using Nat.add_le_add_left (weak true) 2
          | false =>
            have l := strong false low
            have r := strong true high
            simp only [choose,low,high,↓reduceIte,both,Bool.false_eq_true]
            omega
      · simp [walk,allowance,cap,empty]

/-- At doubled budget B, any common lower bound base on the root's
fractional cost gives one initial flow and at most 2n·2^(B-base) more. -/
theorem probes_le {E : Edges n} {O : Solver n} (cert : Certified E O) (B base : ℕ)
    (lower : ∀ u, Feasible E (fun _ => none) u → base≤cost u) :
    (run O B).probes≤1+2*n*2^(B-base) := by
  let p : Pins n := fun _ => none
  have h := walk_work cert B (List.finRange n) p (List.nodup_finRange _) (by intro i; simp [p])
  have core : (walk O B (List.finRange n) p (O p)).probes≤2*n*2^(B-base) := by
    apply h.trans
    cases root : O p with
    | none => simp [allowance]
    | some u =>
      have price:=lower u (cert.optimal _ _ root).1
      by_cases fits : cost u≤B
      · simp only [allowance,fits,↓reduceIte,List.length_finRange]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      · simp [allowance,fits]
  change (walk O B (List.finRange n) p (O p)).probes+1≤_
  omega

end PhysicalPnp.VerifierCoverSearch
