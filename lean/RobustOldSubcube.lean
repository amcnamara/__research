import IntactFrameSums
import RobustIntactReference

/-! A scored old assignment fixes at most one true literal per satisfied clause. -/
namespace RobustLift.Positive
open RobustLift

def trueSite (x : Nat → Bool) (c : Clause) : Option Nat :=
  if failedLit x c.1 = false then some c.1.site
  else if failedLit x c.2.1 = false then some c.2.1.site
  else if failedLit x c.2.2 = false then some c.2.2.site else none

def witnessSites (F : Formula n) (x : Nat → Bool) :=
  (List.finRange n).filterMap (fun i => trueSite x (F i))

private theorem site_count (x : Nat → Bool) (c : Clause) :
    (trueSite x c).toList.length+failed x c=1 := by
  cases a : failedLit x c.1 <;> cases b : failedLit x c.2.1 <;> cases d : failedLit x c.2.2 <;>
    simp [trueSite,failed,a,b,d]

theorem witness_budget (F : Formula n) (x : Nat → Bool) :
    (witnessSites F x).length+oldLoss F x=n := by
  have loop (is : List (Fin n)) :
      (is.filterMap (fun i => trueSite x (F i))).length+total (fun i => failed x (F i)) is=is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have one := site_count x (F i)
      cases hit : trueSite x (F i) <;> simp only [hit,Option.toList] at one <;>
        simp only [List.filterMap_cons,hit,total,List.length_cons,Option.toList,List.length_nil] at * <;> omega
  simpa only [witnessSites,oldLoss,List.length_finRange] using loop (List.finRange n)

theorem distinct_pin_budget (F : Formula n) (x : Nat → Bool) :
    (firsts (witnessSites F x)).length≤n-oldLoss F x := by
  have sub (ks : List Nat) : (firsts ks).length≤ks.length := by
    induction ks with
    | nil => decide
    | cons k ks ih =>
      simp only [firsts,List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ih)
  have full := witness_budget F x
  have limit := sub (witnessSites F x)
  omega

private theorem chosen_preserves (x y : Nat → Bool) (c : Clause)
    (agree : ∀ k, trueSite x c=some k → y k=x k) : failed y c≤failed x c := by
  have kept (l : Literal) (hit : trueSite x c=some l.site) : failedLit y l=failedLit x l := by
    simp only [failedLit,agree _ hit]
  cases a : failedLit x c.1 with
  | false =>
    have ok := kept c.1 (by simp [trueSite,a])
    simp [failed,ok,a]
  | true =>
    cases b : failedLit x c.2.1 with
    | false =>
      have ok := kept c.2.1 (by simp [trueSite,a,b])
      simp [failed,ok,b]
    | true =>
      cases d : failedLit x c.2.2 with
      | false =>
        have ok := kept c.2.2 (by simp [trueSite,a,b,d])
        simp [failed,ok,d]
      | true =>
        simp only [failed,a,b,d,Bool.and_self,Bool.toNat_true]
        cases failedLit y c.1 && failedLit y c.2.1 && failedLit y c.2.2 <;> decide

theorem protect_old_loss (F : Formula n) (x y : Nat → Bool)
    (agree : ∀ k ∈ witnessSites F x, y k=x k) : oldLoss F y≤oldLoss F x := by
  apply total_le; intro i hi
  exact chosen_preserves x y (F i) (fun k h => agree _ (List.mem_filterMap.mpr ⟨i,hi,h⟩))

/-- Prepend the forced values and enumerate all Boolean settings of the remaining named sites. -/
theorem old_subcube_words (F : Formula n) (x : Nat → Bool) (free : List Nat) :
    let pins := firsts (witnessSites F x)
    let names := pins++free
    let words := (cube free.length).map (fun tail => pins.map x++tail)
    words.length=2^free.length ∧ words.Nodup ∧
      (∀ word ∈ words, word.length=names.length ∧ oldLoss F (lookupTable false names word)≤oldLoss F x) := by
  let pins := firsts (witnessSites F x)
  have reads (k : Nat) (hit : k ∈ pins) (tail : List Bool) :
      lookupTable false (pins++free) (pins.map x++tail) k=x k := by
    have general (ks : List Nat) (member : k ∈ ks) :
        lookupTable false (ks++free) (ks.map x++tail) k=x k := by
      induction ks with
      | nil => cases member
      | cons j js ih =>
        by_cases eq : k=j
        · simp [lookupTable,eq]
        · simp [lookupTable,eq,ih ((List.mem_cons.mp member).resolve_left eq)]
    exact general pins hit
  dsimp only
  refine ⟨by rw [List.length_map,cube_length],?_,?_⟩
  · exact nodup_map_on _ _ (cube_unique _) (by intro a _ b _ eq; exact List.append_cancel_left eq)
  · intro word member
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
    refine ⟨by simp only [List.length_append,List.length_map,(cube_mem ..).mp ht],?_⟩
    apply protect_old_loss
    intro k hk
    exact reads _ ((mem_firsts ..).mpr hk) tail

end RobustLift.Positive
