import PhysicalPnp.VerifierMaskSingletonReader
import PhysicalPnp.VerifierMaskParityRepair

/-! Search for a physical preimage by repairing a bounded number of even
clause counts. Each such clause in any satisfying model independently gives
at least three compatible physical markings. -/
namespace PhysicalPnp.VerifierMaskBoundedRepair

open Std.Sat VerifierMaskPropagation VerifierMaskParityRepair
open private lift_model models residual_mem from PhysicalPnp.VerifierMaskPropagation

def defects (F : CNF ℕ) (v : ℕ → Bool) :=
  F.countP (fun c => decide (Even (c.countP (fun l => v l.1 == l.2))))

private def setLiteral (l : Lit) (a : ℕ → Bool) (i : ℕ) := if i=l.1 then l.2 else a i

/-- Try the odd-clause linear system first. Each recursive branch fixes a
literal occurring in the residual file. Guesses need no supplied model. -/
def search : ℕ → CNF ℕ → Option (ℕ → Bool)
  | 0, F => oddModel F
  | t+1, F => match oddModel F with
    | some a => some a
    | none => F.flatten.findSome? (fun l => (search t (residual F l)).map (setLiteral l))

theorem sound (t : ℕ) (F : CNF ℕ) (a : ℕ → Bool) (hit : search t F=some a) : F.eval a=true := by
  induction t generalizing F a with
  | zero => exact oddModel_sound F a hit
  | succ t ih =>
    cases initial : oddModel F with
    | some v =>
      have eq : v=a := by simpa [search,initial] using hit
      exact eq ▸ oddModel_sound F v initial
    | none =>
      simp only [search,initial] at hit
      obtain ⟨l,_,h⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp h
      exact lift_model (ih _ v found)

private def bad (v : ℕ → Bool) (c : CNF.Clause ℕ) := decide (Even (c.countP (fun l => v l.1 == l.2)))

/-- In a surviving clause any occurrence of the assigned name was false,
so deletion preserves its true-occurrence count, including its parity. -/
private theorem count_keep (v : ℕ → Bool) (l : Lit) (agrees : v l.1=l.2) (c : CNF.Clause ℕ) (miss : l∉c) :
    (c.filter (fun k => k.1 != l.1)).countP (fun k => v k.1 == k.2) =
      c.countP (fun k => v k.1 == k.2) := by
  rw [List.countP_filter]
  apply List.countP_congr
  intro k hk
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  refine ⟨And.left,fun yes => ⟨yes,?_⟩⟩
  intro same
  have eq : k=l := Prod.ext same (by rw [←yes,same,agrees])
  exact miss (eq ▸ hk)

private theorem compatible_residual (F : CNF ℕ) (l : Lit) (v : ℕ → Bool) (hv : F.eval v=true)
    (agrees : v l.1=l.2) : (residual F l).eval v=true := by
  apply (models ..).mpr
  intro d hd
  obtain ⟨c,hc,miss,rfl⟩ := (residual_mem ..).mp hd
  obtain ⟨k,hk,hit⟩ := (models ..).mp hv c hc
  refine ⟨k,List.mem_filter.mpr ⟨hk,?_⟩,hit⟩
  apply bne_iff_ne.mpr
  intro same
  exact miss ((show k=l from Prod.ext same (by rw [←hit,same,agrees])) ▸ hk)

theorem defects_decrease (F : CNF ℕ) (l : Lit) (v : ℕ → Bool) (agrees : v l.1=l.2)
    (deleted : ∃ c ∈ F, l∈c ∧ bad v c=true) : defects (residual F l) v < defects F v := by
  have shape : defects (residual F l) v = ((F.filter (bad v)).filter (fun c => !c.contains l)).length := by
    change ((F.filter _).map _).countP (bad v) = _
    rw [List.countP_map]
    have same : (F.filter (fun c => !c.contains l)).countP (bad v ∘ fun c => c.filter (fun k => k.1 != l.1))
        = (F.filter (fun c => !c.contains l)).countP (bad v) := by
      apply List.countP_congr
      intro c hc
      have miss : l∉c := by simpa using (List.mem_filter.mp hc).2
      simp only [Function.comp_apply,bad,count_keep v l agrees c miss]
    rw [same,List.countP_eq_length_filter,List.filter_filter,List.filter_filter]
    simp only [Bool.and_comm]
  rw [shape]
  change _ < F.countP (bad v)
  rw [List.countP_eq_length_filter]
  obtain ⟨c,hc,hl,even⟩ := deleted
  exact List.length_filter_lt_length_iff_exists.mpr ⟨c,List.mem_filter.mpr ⟨hc,even⟩,by simp [hl]⟩

private theorem no_defects (F : CNF ℕ) (v : ℕ → Bool) (zero : defects F v=0) : OddRows F v := by
  intro c hc
  have h := List.countP_eq_zero.mp zero c hc
  simpa [Nat.not_even_iff_odd] using h

/-- A satisfying model with at most t even clauses guarantees a successful
search, although the search never sees that model or its exceptional rows. -/
theorem complete (t : ℕ) (F : CNF ℕ) (v : ℕ → Bool) (sat : F.eval v=true) (small : defects F v≤t) :
    (search t F).isSome=true := by
  induction t generalizing F with
  | zero => exact oddModel_complete F v (no_defects F v (by omega))
  | succ t ih =>
    cases initial : oddModel F with
    | some a => simp [search,initial]
    | none =>
      have pos : 0<defects F v := by
        by_contra! h
        have yes := oddModel_complete F v (no_defects F v (by omega))
        simp [initial] at yes
      obtain ⟨c,hc,even⟩ := List.countP_pos_iff.mp pos
      obtain ⟨l,hl,agrees⟩ := (models ..).mp sat c hc
      have better := defects_decrease F l v agrees ⟨c,hc,hl,even⟩
      simp only [search,initial,List.findSome?_isSome_iff,Option.isSome_map]
      obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp (ih _ (compatible_residual F l v sat agrees) (by omega))
      exact ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,by simp [found]⟩

def recover (t : ℕ) (x : Word) : Option Word := do
  let F ← HistoryCNF.parse x
  let a ← search t F
  return VerifierMaskRigidity.fullMask x a

theorem recover_sound (t : ℕ) (x w : Word) (hit : recover t x=some w) : BinarySATVerifier.accepts x w=true := by
  cases parsed : HistoryCNF.parse x with
  | none => simp [recover,parsed] at hit
  | some F =>
    cases found : search t F with
    | none => simp [recover,parsed,found] at hit
    | some a =>
      have eq : VerifierMaskRigidity.fullMask x a=w := by simpa [recover,parsed,found] using hit
      exact eq ▸ VerifierMaskRigidity.fullMask_accepts x F parsed a (sound t F a found)

/-- Depth t suffices on every yes file with fewer than 3^(t+1) compatible
physical preparations. On every no file the search rejects at every depth. -/
theorem small_fiber (t : ℕ) (x : Word) (small : Nat.card (VerifierProjectionLine.Fiber x true)<3^(t+1)) :
    (recover t x).isSome=true ↔ HistoryCNF.binarySATLanguage x=true := by
  constructor
  · intro yes
    obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp yes
    exact (BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp (recover_sound t x w ok)⟩
  · intro yes
    obtain ⟨F,parsed,a,sat⟩ := (HistoryCNF.binarySATLanguage_correct x).mp yes
    have bound := VerifierMaskRigidity.even_bound x F parsed a sat
    change 3^(defects F a) ≤ _ at bound
    have e : defects F a ≤ t := by
      by_contra! big
      have := Nat.pow_le_pow_right (n:=3) (by decide) big
      omega
    obtain ⟨u,found⟩ := Option.isSome_iff_exists.mp (complete t F a sat e)
    simp [recover,parsed,found]

/-- The entire tree before the short-circuiting parity tests. Thus it bounds
the number of Gaussian calls without assigning a unit price to a call. -/
def nodes : ℕ → CNF ℕ → ℕ
  | 0, _ => 1
  | t+1, F => 1+(F.flatten.map (fun l => nodes t (residual F l))).sum

theorem nodes_le (t : ℕ) (F : CNF ℕ) : nodes t F ≤ (literals F+1)^t := by
  induction t generalizing F with
  | zero => simp [nodes]
  | succ t ih =>
    have each (l : Lit) := (ih (residual F l)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (residual_literals F l) 1) t)
    have level := List.sum_le_sum (l:=F.flatten) (fun l _ => each l)
    have width : F.flatten.length=literals F := by simp [literals,List.length_flatten]
    have pos : 0 < (literals F+1)^t := Nat.pow_pos (by omega)
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,width] at level
    rw [nodes,pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ (literals F),Nat.add_comm _ ((literals F+1)^t)]
    exact Nat.add_le_add pos level

end PhysicalPnp.VerifierMaskBoundedRepair
