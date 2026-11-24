import PhysicalPnp.ClauseConditionedFamilyRaw
import PhysicalPnp.ClauseHunterCalibration

/-! Raw one-pin recovery on the two 196-bit controls and on signed products
with an independently chosen parity on each triple and arbitrary private data. -/
namespace PhysicalPnp.ClauseConditioned.Matched

open Std.Sat (CNF)
open ClauseLocalAffine (Bits)
open ClauseFrontierAffine (constraints residual)
open Family (names word)

private def row (odd a b : Bool) : CNF.Clause (Fin 3) :=
  [(0,!a),(1,!b),(2,!((a ^^ b) ^^ (!odd)))]

def parity (odd : Bool) : CNF (Fin 3) :=
  [row odd false false,row odd false true,row odd true false,row odd true true]

theorem parity_eval (odd : Bool) (x : Bits 3) :
    (parity odd).eval x=true ↔ ((x 0 ^^ x 1) ^^ x 2)=odd := by
  revert odd x
  decide +kernel

theorem matched_formula (odd : Bool) :
    ClauseHunter.matched odd=Family.formula (names 3) (parity odd) (fun _=>true) := by
  cases odd <;> decide +kernel

theorem actual (odd : Bool) : (Raw.report (ClauseHunter.matchedWord odd)).value.isSome=odd := by
  rw [ClauseHunter.matchedWord,matched_formula]
  change (Raw.report (word (parity odd) _)).value.isSome=odd
  rw [Family.canonical]
  cases odd <;> decide +kernel

/-- One additional public pin on site zero separates the initially identical
two-row failure observations. The numbers refer to the actual extracted spaces. -/
theorem conditioned_pair (odd : Bool) :
    count (constraints (ClauseHunter.matched odd)) ((residual (ClauseHunter.matched odd)).drop 1)
        (0,false) = if odd then 0 else 1 := by
  have as_card {n} (es : List (ClauseLocalAffine.Equation n)) (cs : CNF (Fin n)) (l : Fin n×Bool) :
      count es cs l=((ClauseFrontierFlatCount.space es).filter
        (fun x=>(x l.1==l.2) && cs.all (fun c=> !c.eval x))).card := by
    rw [count,ClauseFrontierFlatCount.failureCount_eq]
    congr 1
    ext x
    simp [ClauseFrontierFlatCount.mem_failures,ClauseFrontierFlatCount.pinned_iff,and_assoc]
  rw [as_card,ClauseHunter.matched_residual,ClauseHunter.matched_space]
  cases odd <;> set_option maxRecDepth 18000 in decide +kernel

def site (i : Fin b) (j : Fin 3) : Fin (b*3) := finProdFinEquiv (i,j)

def product (odd : Bits b) : CNF (Fin (b*3)) :=
  (List.finRange b).flatMap (fun i=>(parity (odd i)).relabel (site i))

theorem product_eval (odd : Bits b) (x : Bits (b*3)) :
    (product odd).eval x=true ↔ ∀ i, ((x (site i 0) ^^ x (site i 1)) ^^ x (site i 2))=odd i := by
  constructor
  · intro all_ i
    apply (parity_eval _ (x∘site i)).mp
    rw [←CNF.eval_relabel]
    apply List.all_eq_true.mpr
    intro c hc
    exact List.all_eq_true.mp all_ c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hc⟩)
  · intro checks
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp hc
    have yes : ((parity (odd i)).relabel (site i)).eval x=true := by
      rw [CNF.eval_relabel]
      exact (parity_eval ..).mpr (checks i)
    exact List.all_eq_true.mp yes c here

theorem recover (odd : Bits b) (want : Bits (b*3)) :
    (Raw.report (word (product odd) want)).value.isSome=true ↔
      ∀i, ((want (site i 0) ^^ want (site i 1)) ^^ want (site i 2))=odd i := by
  rw [Family.canonical,product_eval]

theorem compatible (want : Bits (b*3)) :
    (Raw.report (word (product (fun i=>((want (site i 0) ^^ want (site i 1)) ^^ want (site i 2)))) want)).value.isSome=true :=
  (recover ..).mpr (fun _=>rfl)

theorem opposite (want : Bits (b*3)) (i : Fin b) (odd : Bits b)
    (different : ((want (site i 0) ^^ want (site i 1)) ^^ want (site i 2))≠odd i) :
    (Raw.report (word (product odd) want)).value=none := by
  apply Option.isNone_iff_eq_none.mp
  cases found : (Raw.report (word (product odd) want)).value with
  | none => rfl
  | some v => exact (different (((recover ..).mp (by simp [found])) i)).elim

theorem product_records (odd : Bits b) : LocalCNF.records (product odd)=16*b := by
  have per (i : Fin b) : LocalCNF.records ((parity (odd i)).relabel (site i))=16 := by
    simp [LocalCNF.records,parity,row,CNF.relabel,CNF.Clause.relabel]
  have sum (is : List (Fin b)) :
      LocalCNF.records (is.flatMap (fun i=>(parity (odd i)).relabel (site i)))=16*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,LocalCNF.records_append,per,ih,List.length_cons]
      omega
  simpa [product] using sum (List.finRange b)

theorem size (odd : Bits b) (want : Bits (b*3)) :
    (word (product odd) want).length≤1+(2*(b*3+3).size+3)*(31*b+6) := by
  convert Family.word_size (product odd) want using 1
  rw [product_records]
  ring

/-- All choices of private data and programmed parities retain the same literal
addresses in the same order and hence the same serialized bit length. -/
theorem positions (oa ob : Bits b) (x y : Bits (b*3)) :
    (Family.formula (names _) (product oa) x).map (List.map Prod.fst)=
      (Family.formula (names _) (product ob) y).map (List.map Prod.fst) := by
  simp [Family.formula,Family.wide,product,CNF.relabel,CNF.Clause.relabel,
    List.map_map,List.map_flatMap,Function.comp_def,parity,row]

theorem same_length (oa ob : Bits b) (x y : Bits (b*3)) :
    (word (product oa) x).length=(word (product ob) y).length := by
  have byName {n} (F : CNF (Fin n)) : (HistoryCNF.serialize F).length =
      1+((F.map (List.map Prod.fst)).map (fun vs=>2+(vs.map (fun i=>3+2*SerializedCNFSize.digits i.val)).sum)).sum := by
    rw [SerializedCNFSize.exact_size]
    simp [SerializedCNFSize.length,SerializedCNFSize.body,List.map_map,Function.comp_def]
  unfold word
  rw [byName,byName,positions oa ob x y]

end PhysicalPnp.ClauseConditioned.Matched
