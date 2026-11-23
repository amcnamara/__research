import PhysicalPnp.ParityBasisCut
import PhysicalPnp.ParityMinimum

/-! Suffix membership in an ordered binary syndrome trellis. Transpose the
public suffix columns, eliminate the resulting rows once, and reuse that plan
for every proposed residual. The plan test never enumerates suffix subsets. -/
namespace PhysicalPnp.ParityTrellisSearch

open ParityMinimum (Bits)
open ParityCutRank (Space word bit columnMap)
open ParityBasis (Plan masked)

def before (t d : ℕ) := Finset.univ.filter (fun i : Fin t=>i.val<d)
def after (t d : ℕ) := Finset.univ.filter (fun i : Fin t=>d ≤ i.val)

def vectorSum (C : Fin t→Bits k) (S : Finset (Fin t)) : Space k := ∑i∈S, word k (C i)
def weightSum (w : Fin t→ℕ) (S : Finset (Fin t)) := ∑i∈S,w i

def Reaches (C : Fin t→Bits k) (S : Finset (Fin t)) (z : Space k) :=
  ∃ q : Finset (Fin t),q⊆S ∧ vectorSum C q=z

theorem selection_map (C : Fin t→Bits k) (S : Finset (Fin t)) (e : Bits t) :
    columnMap (masked C S) (word t e)=vectorSum C (S.filter (fun i=>e i)) := by
  funext j
  change (∑i,bit (e i)*bit (masked C S i j))=_
  have eq : S.filter (fun i=>e i) = Finset.univ.filter (fun i=>i∈S ∧ e i=true) := by ext i; simp
  rw [eq]
  simp only [vectorSum,Finset.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases mem : i∈S <;> cases present : e i <;> simp [masked,mem,present,ParityBasis.zero,word,Equiv.piCongrRight]

theorem reaches_iff (C : Fin t→Bits k) (S : Finset (Fin t)) (z : Space k) :
    Reaches C S z ↔ z∈LinearMap.range (columnMap (masked C S)) := by
  constructor
  · rintro ⟨q,sub,rfl⟩
    refine ⟨word t (fun i=>decide (i∈q)),?_⟩
    rw [selection_map]
    apply congrArg (vectorSum C)
    ext i
    simp [and_iff_right_of_imp (show i∈q → i∈S from fun hi=>sub hi)]
  · rintro ⟨x,rfl⟩
    obtain ⟨e,rfl⟩ := (word t).surjective x
    exact ⟨_,Finset.filter_subset _ _,(selection_map C S e).symm⟩

/-- One target evaluation of the stored elimination plan. A pivot's residual
materializes the remaining target bits once, and a zero row tests its head. -/
def zeroCheck : (P : Plan t k)→Bits k→Bool
  | .done,_ => true
  | .check rest,y => !y 0 && zeroCheck rest (Fin.tail y)
  | .pivot _ _ m rest,y =>
    let head := y 0
    let tail := Vector.ofFn (fun i=>y i.succ ^^ (m[i.val] && head))
    zeroCheck rest (fun i=>tail[i.val])

theorem zeroCheck_iff (P : Plan t k) (y : Bits k) :
    zeroCheck P y=true ↔ P.syndrome y=ParityBasis.zero P.checks := by
  induction P with
  | done => exact ⟨fun _=>funext (fun i=>Fin.elim0 i),fun _=>rfl⟩
  | check rest ih =>
    simp only [zeroCheck,Bool.and_eq_true,Bool.not_eq_true',ih,Plan.syndrome,Plan.checks]
    constructor
    · rintro ⟨h,tail⟩
      funext i
      induction i using Fin.cases with
      | zero => exact h
      | succ i => exact congrFun tail i
    · intro h
      exact ⟨congrFun h 0,funext (fun i=>congrFun h i.succ)⟩
  | pivot p s mask rest ih => exact ih _

def allowed (P : Plan t k) (z : Space k) := zeroCheck P ((word k).symm z)

theorem allowed_iff (C : Fin t→Bits k) (S : Finset (Fin t)) (z : Space k) :
    allowed (ParityBasis.rankReport C S).plan z=true ↔ Reaches C S z := by
  rw [allowed,zeroCheck_iff,ParityBasis.rankReport_plan,ParityBasis.build_consistent_iff,reaches_iff]
  constructor
  · rintro ⟨e,eq⟩
    refine ⟨word t e,?_⟩
    rw [←ParityBasis.coordinateRows_map,eq,Equiv.apply_symm_apply]
  · rintro ⟨v,eq⟩
    obtain ⟨e,rfl⟩ := (word t).surjective v
    exact ⟨e,(word k).injective (by rw [ParityBasis.coordinateRows_map,eq,Equiv.apply_symm_apply])⟩

def live (C : Fin t→Bits k) (target : Space k) (d : ℕ) :=
  ParityCutStates.live (columnMap (masked C (before t d))) (fun x=>target-columnMap (masked C (after t d)) x)

theorem live_iff (C : Fin t→Bits k) (target : Space k) (d : ℕ) (s : Space k) :
    s∈live C target d ↔ Reaches C (before t d) s ∧ Reaches C (after t d) (target-s) := by
  rw [live,ParityCutRank.live_iff,reaches_iff,reaches_iff]

end PhysicalPnp.ParityTrellisSearch
