import PhysicalPnp.ParityCliqueCut
import PhysicalPnp.ClauseWalshCliqueCoordinates
import PhysicalPnp.ClauseParitySearch
import PhysicalPnp.ParityTrellisSearch

/-! Distinguishable clique prefixes occupy different live rows in the
actual minimum-weight trellis compiled from the public supports. Translating
by any desired signs preserves this injection. -/
namespace PhysicalPnp.ParityCliqueTrellis

abbrev Word := ParityBasis.Word
open ParityBasis (Plan add zero)
open ParityCutRank (Space columnMap word)
open ParityCliqueCut (Edge outcome observe Consistent)
open ParityTrellisSearch (before after report)

def supports (es : List (Edge (n+1))) := es.map ClauseWalshClique.support
def plan (es : List (Edge (n+1))) := ParityBasis.compile (supports es)

private def edgeAt (es : List (Edge (n+1))) (i : Fin (supports es).length) : Edge (n+1) :=
  es[i.val]'(by simpa [supports] using i.isLt)

private theorem support_edgeAt (es : List (Edge (n+1))) (i : Fin (supports es).length) :
    (supports es)[i]=ClauseWalshClique.support (edgeAt es i) := by
  change (es.map ClauseWalshClique.support)[i.val]'i.isLt=_
  simp [edgeAt]

private def measured (es : List (Edge (n+1))) (x : Word (n+1)) : Word (supports es).length :=
  fun i=>outcome x (edgeAt es i)

private theorem evaluated (es : List (Edge (n+1))) (a : Word n) (i : Fin (supports es).length) :
    ParityBasis.evalRows (supports es) a i=outcome (Fin.cons false a) (edgeAt es i) := by
  rw [ParityBasis.evalRows_apply,support_edgeAt]
  exact ClauseWalshClique.measured _ a

private theorem measured_valid (es : List (Edge (n+1))) (x : Word (n+1)) :
    (plan es).syndrome (measured es x)=zero (plan es).checks := by
  let a : Word n := fun i=>x i.succ ^^ x 0
  have eq : ParityBasis.evalRows (supports es) a=measured es x := by
    funext i
    rw [ParityBasis.evalRows_apply,support_edgeAt]
    exact ClauseWalshClique.gauge _ x
  rw [←eq]
  exact ParityBasis.generated _ _

private def splice (d : ℕ) (a b : Word t) : Word t := fun i=>if i.val<d then a i else b i
private def left (P : Plan n t) (d : ℕ) (a : Word t) : Space P.checks :=
  columnMap (ParityBasis.masked P.columns (before t d)) (word t a)
private def right (P : Plan n t) (d : ℕ) (a : Word t) : Space P.checks :=
  columnMap (ParityBasis.masked P.columns (after t d)) (word t a)

private theorem splice_sum (P : Plan n t) (d : ℕ) (a b : Word t) :
    word P.checks (P.syndrome (splice d a b))=left P d a+right P d b := by
  rw [←ClauseParitySearch.column_syndrome,ParityCutRank.syndrome_map]
  funext j
  change (∑i,ParityCutRank.bit (splice d a b i)*ParityCutRank.bit (P.columns i j))=
    (∑i,ParityCutRank.bit (a i)*ParityCutRank.bit (ParityBasis.masked P.columns (before t d) i j))+
    ∑i,ParityCutRank.bit (b i)*ParityCutRank.bit (ParityBasis.masked P.columns (after t d) i j)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases past : i.val<d
  · have future : ¬ (d ≤ i.val) := by omega
    simp [splice,before,after,ParityBasis.masked,zero,past,future]
  · have future : d ≤ i.val := by omega
    simp [splice,before,after,ParityBasis.masked,zero,past,future]

@[simp] private theorem splice_self (a : Word t) (d : ℕ) : splice d a a=a := by funext i; simp [splice]

private theorem in_bank (P : Plan n t) (d : ℕ) (a : Word t) (goal : Word P.checks) (hit : P.syndrome a=goal) :
    left P d a∈ParityTrellisSearch.live P.columns (word P.checks goal) d := by
  apply (ParityCutStates.mem_live ..).2
  refine ⟨⟨word t a,rfl⟩,word t a,?_⟩
  have sum := splice_sum P d a a
  rw [splice_self,hit] at sum
  change word P.checks goal-right P d a=left P d a
  rw [sum]; abel

private theorem error_valid (es : List (Edge (n+1))) (want : Word (supports es).length) (x : Word (n+1)) :
    (plan es).syndrome (add want (measured es x))=(plan es).syndrome want := by
  rw [Plan.syndrome_add,measured_valid]
  funext i; simp [add,zero]

private theorem mixed_valid (es : List (Edge (n+1))) (d : ℕ) (want : Word (supports es).length)
    (x y : Word (n+1)) (eq : left (plan es) d (add want (measured es x))=left (plan es) d (add want (measured es y))) :
    ∃a,ParityBasis.evalRows (supports es) a=splice d (measured es x) (measured es y) := by
  let A := measured es x
  let B := measured es y
  let P := plan es
  have linear : splice d (add want A) (add want B)=add want (splice d A B) := by
    funext i; by_cases h : i.val<d <;> simp [splice,add,h]
  have sa := splice_sum P d (add want A) (add want B)
  have sb := splice_sum P d (add want B) (add want B)
  rw [linear,eq,←sb,splice_self] at sa
  have one := (word P.checks).injective sa
  rw [Plan.syndrome_add,show P.syndrome (add want B)=P.syndrome want from error_valid es want y] at one
  apply (ParityBasis.consistent_iff (supports es) _).1
  funext j
  have same := congrFun one j
  change ((P.syndrome want j) ^^ (P.syndrome (splice d A B) j))=P.syndrome want j at same
  change P.syndrome (splice d A B) j=false
  cases u : P.syndrome want j <;> cases v : P.syndrome (splice d A B) j <;> simp_all

private theorem consistent_of_mixed (pre post : List (Edge (n+1))) (x y : Word (n+1))
    (mix : ∃a,ParityBasis.evalRows (supports (pre++post)) a=splice pre.length (measured (pre++post) x) (measured (pre++post) y)) :
    Consistent pre post (observe pre x) (observe post y) := by
  obtain ⟨a,eq⟩ := mix
  refine ⟨Fin.cons false a,?_,?_⟩
  · funext j
    let i : Fin (supports (pre++post)).length := ⟨j.val,by simp [supports]; omega⟩
    have at_i := (evaluated (pre++post) a i).symm.trans (congrFun eq i)
    simpa [observe,splice,measured,edgeAt,i,j.isLt,List.getElem_append_left] using at_i
  · funext j
    let i : Fin (supports (pre++post)).length := ⟨pre.length+j.val,by simp [supports]⟩
    have at_i := (evaluated (pre++post) a i).symm.trans (congrFun eq i)
    simpa [observe,splice,measured,edgeAt,i,List.getElem_append_right] using at_i

/-- At one cut common to all sign prescriptions and all cost vectors,
every distinguished source pattern occupies a different viable key. -/
theorem all_orders (es : List (Edge (n+1))) (hn : 1≤n) (all : ∀e,e∈es) :
    ∃d<es.length,∀ (want : Word (supports es).length) (weight : Fin (supports es).length→ℕ),
      2^(n-1)≤(report (plan es).columns weight ((plan es).syndrome want) d).rows.length := by
  obtain ⟨pre,e,rest,rfl,_,hr,hs⟩ := ParityCliqueCut.first_bridge es (by omega) all
  let post := e::rest
  let full := pre++post
  let P := plan full
  refine ⟨pre.length,by simp,?_⟩
  intro want weight
  let key (a : ↥(ParityCliqueCut.free e)→Bool) := left P pre.length (add want (measured full (ParityCliqueCut.pinned e a)))
  let bank := ParityTrellisSearch.live P.columns (word P.checks (P.syndrome want)) pre.length
  have inc (a) : key a∈bank := in_bank P _ _ _ (error_valid full want (ParityCliqueCut.pinned e a))
  have inject : Function.Injective (fun a=> (⟨key a,inc a⟩ : bank)) := by
    intro a b same
    apply (ParityCliqueCut.distinguish hr hs a b).1
    apply consistent_of_mixed pre post
    exact mixed_valid full pre.length want _ _ (congrArg Subtype.val same)
  have low := Fintype.card_le_of_injective _ inject
  have size : n+1-2=n-1 := by omega
  rw [ParityTrellisSearch.layer_card _ _ _ _ (by simp [supports])]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,ParityCliqueCut.free_card,size] using low

private theorem next_attempts (C : Fin t→Word k) (w : Fin t→ℕ) (y : Word k) (d : ℕ) (small : d<t) :
    (report C w y (d+1)).attempts=(report C w y d).attempts+2*(report C w y d).rows.length := by
  simp [ParityTrellisSearch.report_eq,ParityTrellisSearch.layers,small]

private theorem attempts_mono (C : Fin t→Word k) (w : Fin t→ℕ) (y : Word k) :
    Monotone (fun d=>(report C w y d).attempts) := by
  apply monotone_nat_of_le_succ
  intro d
  by_cases h : d<t
  · simpa only [next_attempts C w y d h] using Nat.le_add_right (report C w y d).attempts (2*(report C w y d).rows.length)
  · simp [ParityTrellisSearch.report_eq,ParityTrellisSearch.layers,h]

/-- The next layer tries both bit values from every one of the certified
rows. The full execution records all of those attempts. -/
theorem full_attempts (es : List (Edge (n+1))) (hn : 1≤n) (all : ∀e,e∈es)
    (want : Word (supports es).length) (weight : Fin (supports es).length→ℕ) :
    2^n≤(report (plan es).columns weight ((plan es).syndrome want) es.length).attempts := by
  obtain ⟨d,hd,width⟩ := all_orders es hn all
  let C := (plan es).columns
  let y := (plan es).syndrome want
  have double := Nat.mul_le_mul_left 2 (width want weight)
  have next := next_attempts C weight y d (by simpa [supports] using hd)
  have grow := attempts_mono C weight y (show d+1≤es.length from hd)
  have exp : 2^n=2*(2^(n-1)) := by
    calc
      _ = 2^((n-1)+1) := congrArg (2^·) (by omega)
      _ = _ := by rw [pow_succ,Nat.mul_comm]
  rw [exp]
  have localBound : 2*(report C weight y d).rows.length ≤ (report C weight y (d+1)).attempts := by
    rw [next]; exact Nat.le_add_left ..
  exact double.trans (localBound.trans grow)

end PhysicalPnp.ParityCliqueTrellis
