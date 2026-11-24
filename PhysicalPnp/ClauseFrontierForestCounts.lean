import PhysicalPnp.ClauseFrontierForest
import PhysicalPnp.ClauseFrontierFlatCount
import PhysicalPnp.ClauseFrontierAffineProjection

/-! Affine measures for clause-failure forests. Every computed contribution
counts a set (the child failure minus its parent), so it splits additively
under any binary pin, including when the plan is only an upper bound. -/
namespace PhysicalPnp.ClauseFrontierForest

open Std.Sat
open ClauseLocalAffine (Bits Equation Satisfies)
open ClauseFrontierFlatCount (space affineCount failureCount failures)
open ClauseFrontierAffine (constraints residual)

def fragment [DecidableEq Ω] (sets : ι → Finset Ω) (a : ι) (p : Option ι) : Finset Ω :=
  p.elim (sets a) (fun b => sets a \ sets b)

theorem charge [DecidableEq Ω] (S : Finset Ω) (sets : ι → Finset Ω) (a : ι) (p : Option ι) :
    actual S sets [a] - p.elim 0 (fun b => actual S sets [a,b]) = (fragment sets a p ∩ S).card := by
  cases p with
  | none => simp [actual,meet,fragment]
  | some p =>
    have sub : meet S sets [a,p] ⊆ meet S sets [a] := by
      intro x h
      simp only [meet,Finset.mem_inter] at h ⊢
      exact ⟨h.1,h.2.2⟩
    have eq : meet S sets [a] \ meet S sets [a,p] = fragment sets a (some p) ∩ S := by
      ext x
      simp only [fragment,Option.elim_some,meet,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    rw [Option.elim_some,actual,actual,←Finset.card_sdiff sub,eq]

theorem volume_split [DecidableEq Ω] (L R : Finset Ω) (disjoint : Disjoint L R)
    (sets : ι → Finset Ω) (links : List (ι × Option ι)) :
    volume (actual (L ∪ R) sets) links = volume (actual L sets) links + volume (actual R sets) links := by
  induction links with
  | nil => rfl
  | cons edge links ih =>
    obtain ⟨a,p⟩ := edge
    simp only [volume,charge,Finset.inter_union_distrib_left,ih]
    rw [Finset.card_union_of_disjoint (disjoint.mono Finset.inter_subset_right Finset.inter_subset_right)]
    omega

def fails (c : CNF.Clause (Fin n)) : Finset (Bits n) := Finset.univ.filter fun x => c.eval x = false

@[simp] theorem mem_fails (c : CNF.Clause (Fin n)) (x : Bits n) : x ∈ fails c ↔ c.eval x = false := by simp [fails]

theorem intersections (es : List (Equation n)) (ids : List (CNF.Clause (Fin n))) :
    failures es ids = meet (space es) fails ids := by
  induction ids with
  | nil => exact ClauseFrontierFlatCount.failures_nil _
  | cons c ids ih =>
    rw [ClauseFrontierFlatCount.failures_cons,ih]
    ext x
    simp [meet,and_comm]

theorem query_exact (es : List (Equation n)) (ids : List (CNF.Clause (Fin n))) :
    failureCount es ids = actual (space es) fails ids := by
  rw [ClauseFrontierFlatCount.failureCount_eq,intersections,actual]

def solutions (es : List (Equation n)) (F : CNF (Fin n)) : Finset (Bits n) :=
  (space es).filter fun x => F.eval x = true

theorem remaining (es : List (Equation n)) (F : CNF (Fin n)) :
    solutions es F = space es \ covered (space es) fails F := by
  ext x
  simp only [solutions,Finset.mem_filter,Finset.mem_sdiff,mem_covered,mem_fails,CNF.eval,List.all_eq_true]
  constructor
  · rintro ⟨h,ok⟩
    exact ⟨h,fun ⟨_,c,mem,no⟩ => Bool.noConfusion ((ok c mem).symm.trans no)⟩
  · rintro ⟨h,ok⟩
    refine ⟨h,fun c mem => Bool.eq_true_of_not_eq_false (fun no => ok ⟨h,c,mem,no⟩)⟩

def lower (plan : Plan (CNF.Clause (Fin n))) (es : List (Equation n)) :=
  affineCount es - volume (failureCount es) plan.links

theorem lower_spec (es cur : List (Equation n)) (subset : space cur ⊆ space es) (F : CNF (Fin n)) :
    let P := prepare (failureCount es) F
    lower P cur ≤ (solutions cur F).card ∧ (P.certified = true → lower P cur = (solutions cur F).card) := by
  have count := plan_volume _ _ subset fails _ _ (query_exact es) (query_exact cur) F
  have sub : covered (space cur) fails F ⊆ space cur := fun _ h => ((mem_covered ..).mp h).1
  simp only [lower,ClauseFrontierFlatCount.affineCount_eq,remaining,Finset.card_sdiff sub]
  exact ⟨Nat.sub_le_sub_left count.1 _,fun h => by rw [count.2 h]⟩

def fit (es : List (Equation n)) (i : Fin n) (b : Bool) := ClauseFrontierFlatCount.pinned es [(i,b)]

theorem fit_space (es : List (Equation n)) (i : Fin n) (b : Bool) :
    space (fit es i b) = (space es).filter fun x => x i = b := by
  ext x
  simp [fit,ClauseFrontierFlatCount.pinned_iff]

theorem fit_subset (es : List (Equation n)) (i : Fin n) (b : Bool) : space (fit es i b) ⊆ space es := by
  rw [fit_space]
  exact Finset.filter_subset ..

theorem fit_pins (es : List (Equation n)) (i : Fin n) (b : Bool) {x : Bits n}
    (mem : x ∈ space (fit es i b)) : x i = b := by
  rw [fit_space] at mem
  exact (Finset.mem_filter.mp mem).2

/-- A strictly positive lower count in a parent implies a strictly positive
lower count in at least one child. This also works with uncertified plans. -/
theorem positive_child (P : Plan (CNF.Clause (Fin n))) (es : List (Equation n)) (i : Fin n)
    (yes : 0 < lower P es) : 0 < lower P (fit es i false) ∨ 0 < lower P (fit es i true) := by
  let L := space (fit es i false)
  let R := space (fit es i true)
  have union : L ∪ R = space es := by
    ext x
    cases h : x i <;> simp [L,R,fit_space,h]
  have disjoint : Disjoint L R := Finset.disjoint_left.mpr (fun x left right =>
    Bool.noConfusion ((fit_pins es i false left).symm.trans (fit_pins es i true right)))
  have mass := Finset.card_union_of_disjoint disjoint
  have split := volume_split L R disjoint fails P.links
  rw [union] at mass split
  simp only [lower,ClauseFrontierFlatCount.affineCount_eq,show ∀ e, failureCount (n:=n) e = actual (space e) fails from
    fun e => funext (query_exact e)] at yes ⊢
  change 0 < L.card - volume (actual L fails) P.links ∨ 0 < R.card - volume (actual R fails) P.links
  omega

end PhysicalPnp.ClauseFrontierForest
