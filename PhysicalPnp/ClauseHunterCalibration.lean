import PhysicalPnp.ClauseHunterControls
import PhysicalPnp.ClauseHunterScore
import PhysicalPnp.ClauseFrontierAffineMixed

/-! Formal finite calibrations. The parity files differ in their third
intersection while agreeing on the complete initial single/pair summary. -/
namespace PhysicalPnp.ClauseHunter

open Std.Sat
open ClauseFrontierFlatCount (affineCount failureCount space)
open ClauseFrontierAffine (constraints residual)
open ClauseLocalBlocks (Narrow ByScopeAffine scope fiber groups)
open ClauseLocalAffine (Bits Closed Satisfies xor3)

private def core (odd : Bool) : CNF (Fin 6) := (matched odd).take 7
def wideRows : CNF (Fin 6) := (matched false).drop 7

private theorem append_eq (odd : Bool) : core odd++wideRows=matched odd := by cases odd <;> rfl

private def par (x : Bits 6) := x 0 ^^ x 1 ^^ x 2

def candidateBits (odd : Bool) (x : Bits 6) := (par x == odd) && !x 3 && !x 4 && !x 5

private theorem fiber_spec (odd : Bool) (s : Finset (Fin 6)) (x : Bits 6) :
    (fiber (core odd) s).eval x = (if s={0,1,2} then par x==odd else if s={3} then !x 3
      else if s={4} then !x 4 else if s={5} then !x 5 else true) := by
  revert odd s x
  set_option maxRecDepth 18000 in set_option maxHeartbeats 2600000 in decide +kernel

private theorem core_spec (odd : Bool) (x : Bits 6) : (core odd).eval x = candidateBits odd x := by
  revert odd x; decide +kernel

private theorem core_affine (odd : Bool) : ByScopeAffine (core odd) := by
  intro s x y z hx hy hz
  simp only [fiber_spec] at hx hy hz ⊢
  by_cases t : s={0,1,2}
  · have eq : par (xor3 x y z) = (par x ^^ par y ^^ par z) := by
      simp only [par,xor3,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    simp only [t,if_true,beq_iff_eq] at hx hy hz ⊢
    rw [eq,hx,hy,hz]
    cases odd <;> rfl
  · by_cases a : s={3} <;> by_cases b : s={4} <;> by_cases c : s={5} <;>
      simp_all [xor3]

private theorem core_narrow (odd : Bool) : Narrow (core odd) := by unfold Narrow; cases odd <;> decide +kernel
private theorem wide : ∀c∈wideRows,3<(scope c).card := by decide +kernel

theorem matched_residual (odd : Bool) : residual (matched odd)=wideRows := by
  rw [←append_eq odd]
  exact ClauseFrontierAffine.residual_append _ _ (core_narrow odd) (core_affine odd) wide

private theorem wide_groups (F tail : CNF (Fin n)) (wide : ∀c∈tail,3<(scope c).card) (B) :
    B∈groups (F++tail) ↔ B∈groups F := by
  have clean (s : Finset (Fin n)) (small : s.card≤3) : fiber (F++tail) s = fiber F s := by
    have eq : fiber tail s=[] := List.filter_eq_nil_iff.mpr (fun c hc same=>by
      have bad := wide c hc; have h := of_decide_eq_true same; rw [h] at bad; omega)
    simp only [fiber,List.filter_append] at eq ⊢
    rw [eq,List.append_nil]
  simp only [ClauseLocalBlocks.group_mem,ClauseLocalBlocks.key_mem,List.mem_append]
  constructor
  · rintro ⟨s,⟨c,h,cs⟩,small,rfl⟩
    have inF := h.resolve_right (fun tail=>(Nat.not_lt_of_ge small) (cs ▸ wide c tail))
    exact ⟨s,⟨c,inF,cs⟩,small,by rw [clean s small]⟩
  · rintro ⟨s,⟨c,h,cs⟩,small,rfl⟩
    exact ⟨s,⟨c,Or.inl h,cs⟩,small,by rw [clean s small]⟩

theorem matched_space (odd : Bool) :
    space (constraints (matched odd))=Finset.univ.filter (fun x=>candidateBits odd x) := by
  ext x
  simp only [ClauseFrontierFlatCount.mem_space,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←append_eq odd,←core_spec]
  have same : Satisfies (constraints (core odd++wideRows)) x ↔ Satisfies (constraints (core odd)) x := by
    simp only [constraints,ClauseLocalAffine.system_iff,wide_groups (core odd) wideRows wide]
  exact same.trans ((ClauseLocalAffine.affine_exact _ (ClauseLocalBlocks.groups_affine _ (core_affine odd)) x).trans
    (ClauseLocalBlocks.exact _ (core_narrow odd) x))

def pairSummary (q : ClauseFrontierForest.Query V) (cs : List V) :=
  (q [],cs.map (fun c=>q [c]),cs.zipIdx.flatMap (fun (c,i)=>(cs.drop (i+1)).map fun d=>q [c,d]))

theorem matched_counts (odd : Bool) :
    let q := failureCount (constraints (matched odd))
    let cs := residual (matched odd)
    pairSummary q cs=(4,[2,2,2],[1,1,1]) ∧ q cs=(if odd then 0 else 1) := by
  dsimp only
  rw [matched_residual,show failureCount (constraints (matched odd))=
    ClauseFrontierForest.actual (space (constraints (matched odd))) ClauseFrontierForest.fails
    from funext (ClauseFrontierForest.query_exact _),matched_space]
  cases odd <;> set_option maxRecDepth 18000 in decide +kernel

theorem matched_estimate (odd : Bool) : estimate (matched odd)=0 := by
  unfold estimate plan ClauseFrontierForest.lower
  rw [matched_residual,ClauseFrontierFlatCount.affineCount_eq,
    show failureCount (constraints (matched odd))=
      ClauseFrontierForest.actual (space (constraints (matched odd))) ClauseFrontierForest.fails
    from funext (ClauseFrontierForest.query_exact _),matched_space]
  cases odd <;> set_option maxRecDepth 18000 in decide +kernel

end PhysicalPnp.ClauseHunter
