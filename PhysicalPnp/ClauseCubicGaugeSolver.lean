import PhysicalPnp.ClauseCubicGauge
import PhysicalPnp.GroundReadoutBinarySolverCost

/-! Compile the two possible relative sign choices of each unordered pair to
ordinary two-literal constraints. The existing finite-table solver recovers a
single compatible orientation or certifies that all orientations fail. -/

namespace PhysicalPnp.ClauseCubicGauge

open CubicEncoding (sign)
open ClauseWalsh (Terms evaluate)
open GroundReadoutBinary (Clause clause holds)

/-- Equal orientation bits have face ceiling `p+r`, opposite bits `-p+r`. -/
def pairClauses (i j : Fin n) (p r : ℤ) : List (Clause n) :=
  (if 0<p+r then [((i,true),(j,true)),((i,false),(j,false))] else []) ++
  (if 0< -p+r then [((i,true),(j,false)),((i,false),(j,true))] else [])

theorem holds_pair (i j : Fin n) (p r : ℤ) (g : Bits n) :
    holds (pairClauses i j p r) g ↔ sign (g i)*sign (g j)*p+r≤0 := by
  by_cases same : 0<p+r <;> by_cases opp : 0< -p+r <;>
    cases hi : g i <;> cases hj : g j <;>
    simp [pairClauses,same,opp,holds,clause,hi,hj,sign] <;> omega

theorem pairClauses_length (i j : Fin n) (p r : ℤ) : (pairClauses i j p r).length≤4 := by
  unfold pairClauses
  split <;> split <;> simp

def constraintsFrom (get : Support n → ℤ) : List (Clause n) :=
  (List.finRange n).flatMap fun i=>(List.finRange n).flatMap fun j=>
    if i<j then pairClauses i j (get {i,j}) (∑ k ∈ other i j, |get (insert k {i,j})|) else []

def constraints (ts : Terms n) := constraintsFrom (ClauseWalsh.coeff ts)

theorem pair_small (i j : Fin n) : ({i,j} : Support n).card≤2 :=
  (Finset.card_insert_le i {j}).trans (by simp)

theorem triple_small (i j k : Fin n) : (insert k ({i,j} : Support n)).card≤3 :=
  (Finset.card_insert_le k {i,j}).trans (Nat.succ_le_succ (pair_small i j))

theorem constraintsFrom_congr (f h : Support n → ℤ) (same : ∀s,s.card≤3 → f s=h s) :
    constraintsFrom f=constraintsFrom h := by
  apply congrArg (fun fn=>(List.finRange n).flatMap fn)
  funext i
  apply congrArg (fun fn=>(List.finRange n).flatMap fn)
  funext j
  split
  · rw [same {i,j} ((pair_small i j).trans (by decide))]
    congr 1
    exact Finset.sum_congr rfl (fun k _=>congrArg abs (same _ (triple_small i j k)))
  · rfl

private theorem holds_flatMap (ls : List α) (f : α→List (Clause n)) (g : Bits n) :
    holds (ls.flatMap f) g ↔ ∀ i∈ls,holds (f i) g := by
  constructor
  · exact fun h i hi c hc=>h c (List.mem_flatMap.mpr ⟨i,hi,hc⟩)
  · intro h c hc
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hc
    exact h i hi c mem

theorem ceiling_swap (ts : Terms n) (i j : Fin n) (a b : Bool) :
    ceiling ts j i b a=ceiling ts i j a b := by
  have setEq : ({j,i} : Support n)={i,j} := by ext k; simp [or_comm]
  have others : other j i=other i j := by ext k; simp [and_comm]
  simp only [ceiling,pair,radius,triple,others,setEq,mul_comm (sign b) (sign a)]

theorem constraints_iff (ts : Terms n) (small : Cubic ts) (g : Bits n) :
    holds (constraints ts) g ↔ Submodular (fun x=>evaluate (switch g x) ts) := by
  rw [submodular_iff ts small g]
  simp only [constraints,constraintsFrom,holds_flatMap,List.mem_finRange,true_implies]
  constructor
  · intro h i j ne
    have forward (a b : Fin n) (order : a<b) : ceiling ts a b (g a) (g b)≤0 :=
      (holds_pair a b _ _ g).mp (by simpa only [if_pos order] using h a b)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact forward i j lt
    · rw [←ceiling_swap ts i j]
      exact forward j i gt
  · intro h i j
    by_cases order : i<j
    · simp only [if_pos order,holds_pair]
      exact h i j order.ne
    · simp [order,holds]

private theorem flatMap_bound (xs : List α) (f : α → List β) (B : ℕ) (h : ∀i,(f i).length≤B) :
    (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h i) ih).trans_eq (Nat.add_comm ..)

theorem constraint_bound (ts : Terms n) : (constraints ts).length≤4*n*n := by
  unfold constraints constraintsFrom
  apply (flatMap_bound _ _ (n*4) (fun i=>?_)).trans
  · simp [Nat.mul_comm,Nat.mul_assoc]
  · apply (flatMap_bound _ _ 4 (fun j=>?_)).trans
    · simp
    · split
      · apply pairClauses_length
      · simp

def findGauge (ts : Terms n) : Option (Vector Bool n) := GroundReadoutBinarySolver.solve (constraints ts)

theorem findGauge_sound (ts : Terms n) (small : Cubic ts) (g : Vector Bool n)
    (hit : findGauge ts=some g) : Submodular (fun x=>evaluate (switch (fun i=>g[i.val]) x) ts) :=
  (constraints_iff ts small _).mp (GroundReadoutBinarySolver.sound _ g hit)

theorem findGauge_complete (ts : Terms n) (small : Cubic ts) :
    (∃g,findGauge ts=some g) ↔ ∃g,Submodular (fun x=>evaluate (switch g x) ts) := by
  simp only [findGauge,GroundReadoutBinarySolver.complete,constraints_iff ts small]

theorem findGauge_none (ts : Terms n) (small : Cubic ts) :
    findGauge ts=none ↔ ¬∃g,Submodular (fun x=>evaluate (switch g x) ts) := by
  simp only [findGauge,GroundReadoutBinarySolver.none_iff,constraints_iff ts small]

end PhysicalPnp.ClauseCubicGauge
