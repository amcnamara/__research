import PhysicalPnp.ClauseConditionedSolve

/-! Three-coordinate tests suffice to recover the public affine space of the
bounded-scope extractor itself. All tests are nonadaptive. -/
namespace PhysicalPnp.ClauseConditioned

open Std.Sat (CNF)
open ClauseLocalAffine (Bits Equation Satisfies Block Closed xor3)
open ClauseLocalBlocks (scope fiber)
open ClauseFrontierFlatCount (Lit affineCount pinned)
open ClauseFrontierAffine (constraints)
open private extend_xor from PhysicalPnp.ClauseLocalBlocks

private theorem pos_pins (es : List (Equation n)) (ps : List (Lit n)) :
    0<affineCount (pinned es ps) ↔ ∃ x : Bits n, Satisfies es x ∧ ∀l∈ps,x l.1=l.2 := by
  simp [ClauseFrontierFlatCount.affineCount_eq,Finset.card_pos,Finset.Nonempty,ClauseFrontierFlatCount.pinned_iff]

/-- Every extracted equation lies on its originating table's at most three sites. -/
theorem constraints_width (F : CNF (Fin n)) (e : Equation n) (mem : e∈constraints F) : e.1.card≤3 := by
  obtain ⟨B,_,member⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp member
  simpa only [Block.lift,Finset.card_map] using (Finset.card_le_univ q.1).trans
    (show Fintype.card (Fin B.address.length)≤3 by simpa using B.small)

def queries (n : ℕ) : ℕ → List (List (Lit n))
  | 0 => [[]]
  | k+1 => []::(signed n).flatMap (fun l=>(queries n k).map (l::·))

theorem mem_queries (ps : List (Lit n)) (k : ℕ) : ps∈queries n k ↔ ps.length≤k := by
  induction k generalizing ps with
  | zero => simp [queries]
  | succ k ih =>
    cases ps with
    | nil => simp [queries]
    | cons l ls => simp [queries,ih]

theorem queries_count (n k : ℕ) : (queries n k).length≤(2*n+1)^k := by
  induction k with
  | zero => simp [queries]
  | succ k ih =>
    have e : (queries n (k+1)).length=1+2*n*(queries n k).length := by
      simp [queries,List.length_flatMap,Function.comp_def,Nat.add_comm,Nat.mul_comm]
    rw [e,pow_succ]
    have pos : 1≤(2*n+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.mul_le_mul_left (2*n) ih,pos]

/-- The answer table contains each ordered signed sequence of length at most k,
with a single bit recording whether that pinned candidate space is nonempty. -/
def baseTable (es : List (Equation n)) (k : ℕ) :=
  (queries n k).map (fun ps=>(ps,decide (0<affineCount (pinned es ps))))

def readBase (v : List (List (Lit n)×Bool)) (x : Bits n) :=
  v.all (fun row => !(row.1.all (fun l=>x l.1==l.2)) || row.2)

theorem base_exact (es : List (Equation n)) (k : ℕ) (width : ∀e∈es,e.1.card≤k) (x : Bits n) :
    readBase (baseTable es k) x=true ↔ Satisfies es x := by
  have view : readBase (baseTable es k) x=true ↔
      ∀ps : List (Lit n), ps.length≤k → (∀l∈ps,x l.1=l.2) → 0<affineCount (pinned es ps) := by
    have test (ps : List (Lit n)) (b : Bool) :
        (!(ps.all (fun l=>x l.1==l.2)) || b)=true ↔ ((∀l∈ps,x l.1=l.2) → b=true) := by
      by_cases a : ps.all (fun l=>x l.1==l.2)=true
      · have all_ : ∀l∈ps,x l.1=l.2 := by simpa only [List.all_eq_true,beq_iff_eq] using a
        simp only [a,Bool.not_true,Bool.false_or]
        exact ⟨fun hb _=>hb,fun hb=>hb all_⟩
      · have no : ¬(∀l∈ps,x l.1=l.2) := by simpa only [List.all_eq_true,beq_iff_eq] using a
        simp only [Bool.eq_false_iff.mpr a,Bool.not_false,Bool.true_or,true_iff]
        exact fun h=>(no h).elim
    simp only [readBase,baseTable,List.all_map,Function.comp_def,List.all_eq_true,mem_queries,test,decide_eq_true_eq]
  rw [view]
  constructor
  · intro all_ e he
    let ps := e.1.toList.map (fun i=>(i,x i))
    have len : ps.length≤k := by simpa [ps] using width e he
    have agree : ∀l∈ps,x l.1=l.2 := by simp [ps]
    obtain ⟨y,eqs,hy⟩ := (pos_pins ..).mp (all_ ps len agree)
    have same (i) (hi : i∈e.1) : y i=x i := hy (i,x i) (by simp [ps,hi])
    apply Eq.trans _ (eqs e he)
    have sets : (e.1.filter (fun i=>x i))=(e.1.filter (fun i=>y i)) :=
      Finset.filter_congr (fun i hi=>by rw [same i hi])
    unfold ClauseWalsh.parity
    rw [sets]
  · intro good ps _ yes
    exact (pos_pins ..).mpr ⟨x,good,yes⟩

/-- Reading only the ternary base table and the one-pin singleton-failure tables
reconstructs the full verdict on each candidate even if the equations are hidden. -/
theorem data_iff (F : CNF (Fin n)) (x : Bits n) :
    F.eval x=true ↔ readBase (baseTable (constraints F) 3) x=true ∧
      ∀c∈ClauseFrontierAffine.residual F,readTable (table (constraints F) [c]) x=false := by
  rw [base_exact _ _ (constraints_width F)]
  exact models_iff F x

end PhysicalPnp.ClauseConditioned
