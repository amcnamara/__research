import PhysicalPnp.EqualityChainCut
import PhysicalPnp.GroundReadoutBinarySolverCost

/-! Construct a negative cut of the routed physical verifier from binary
clause records. Keeping at most the first two literals gives a sound search
for arbitrary CNFs and a complete search on all clauses of width at most two. -/

namespace PhysicalPnp.BinaryFormulaImprovement

open LocalReferenceSpin (Formula)
open GroundReadoutBinary (Clause Lit holds clause)
open GroundReadoutBinarySolver (solve read)
open EqualityChainCut (candidate)

def firstPair (l : Lit n) (tail : List (Lit n)) : Clause n := (l,tail.headD l)

def shorten : Formula n → Option (List (Clause n))
  | [] => some []
  | []::_ => none
  | (l::ls)::rest => (shorten rest).map (firstPair l ls :: ·)

private theorem first_pass (l : Lit n) (ls : List (Lit n)) (x : Fin n → Bool)
    (ok : clause (firstPair l ls) x=true) : Std.Sat.CNF.Clause.eval x (l::ls)=true := by
  rcases l with ⟨i,s⟩
  cases ls with
  | nil => simpa [clause,firstPair] using ok
  | cons q tl =>
    rcases q with ⟨j,t⟩
    simp [clause,firstPair] at ok
    simp [Std.Sat.CNF.Clause.eval]
    tauto

theorem sound_pairs (F : Formula n) (cs : List (Clause n)) (made : shorten F=some cs)
    (x : Fin n → Bool) (pass : holds cs x) : F.eval x=true := by
  induction F generalizing cs with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | nil => simp [shorten] at made
    | cons l ls =>
      cases tail : shorten rest with
      | none => simp [shorten,tail] at made
      | some ds =>
        have eq : firstPair l ls :: ds = cs := Option.some.inj (by simpa [shorten,tail] using made)
        subst cs
        apply Bool.and_eq_true_iff.mpr
        exact ⟨first_pass _ _ x (pass _ (by simp)),ih ds tail (fun c hc => pass c (by simp [hc]))⟩

private theorem short_pass (l : Lit n) (ls : List (Lit n)) (x : Fin n → Bool)
    (short : (l::ls).length≤2) (sat : Std.Sat.CNF.Clause.eval x (l::ls)=true) :
    clause (firstPair l ls) x=true := by
  rcases l with ⟨i,s⟩
  cases ls with
  | nil => simpa [clause,firstPair] using sat
  | cons q tl =>
    have empty : tl=[] := List.length_eq_zero_iff.mp (by simpa using short)
    subst tl
    rcases q with ⟨j,t⟩
    simpa [clause,firstPair,Std.Sat.CNF.Clause.eval] using sat

theorem complete_pairs (F : Formula n) (short : ∀ c∈F, c.length≤2) (x : Fin n → Bool)
    (sat : F.eval x=true) : ∃ cs, shorten F=some cs ∧ holds cs x := by
  induction F with
  | nil => exact ⟨[],rfl,by simp [holds]⟩
  | cons c rest ih =>
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp sat
    obtain ⟨ds,gen,works⟩ := ih (fun d hd => short d (by simp [hd])) tail
    cases c with
    | nil => contradiction
    | cons l ls =>
      refine ⟨firstPair l ls::ds,by simp [shorten,gen],?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact short_pass l ls x (short _ (by simp)) here
      · exact works d hd

def assignment (F : Formula n) : Option (Vector Bool n) := (shorten F).bind solve

theorem returned (F : Formula n) (v : Vector Bool n) (hit : assignment F=some v) :
    IsingImprovement.weight F (candidate F (read v)) = -2 := by
  cases gen : shorten F with
  | none => simp [assignment,gen] at hit
  | some cs =>
    have result : solve cs=some v := by simpa [assignment,gen] using hit
    have sat := sound_pairs F cs gen (read v) (GroundReadoutBinarySolver.sound cs v result)
    rw [EqualityChainCut.candidate_weight, (EqualityChainCut.zero_violations ..).mpr sat]
    decide

/-- Returning none for a binary formula certifies nonnegative weight for
every physical flip of the actual routed device, including noncanonical cuts. -/
theorem complete (F : Formula n) (short : ∀ c∈F, c.length≤2) :
    (∃ v, assignment F=some v) ↔ ∃ mask, IsingImprovement.weight F mask<0 := by
  constructor
  · rintro ⟨v,hit⟩
    exact ⟨candidate F (read v),by rw [returned F v hit]; decide⟩
  · rintro ⟨mask,neg⟩
    let x := IsingImprovement.modelOfCut F mask neg
    obtain ⟨cs,gen,good⟩ := complete_pairs F short x.val x.property
    obtain ⟨v,hit⟩ := (GroundReadoutBinarySolver.complete cs).mpr ⟨x.val,good⟩
    exact ⟨v,by simp [assignment,gen,hit]⟩

theorem length_pairs (F : Formula n) (cs : List (Clause n)) (ok : shorten F=some cs) :
    cs.length = F.length := by
  induction F generalizing cs with
  | nil => simp [shorten] at ok; simp [←ok]
  | cons c rest ih =>
    cases c with
    | nil => simp [shorten] at ok
    | cons l ls =>
      cases gen : shorten rest with
      | none => simp [shorten,gen] at ok
      | some ds =>
        have eq : firstPair l ls::ds=cs := Option.some.inj (by simpa [shorten,gen] using ok)
        simp [←eq,ih ds gen]

/-- The binary solver's indexed work after one pass forming clause pairs.
The output assignment specifies the cut through the existing candidate map. -/
theorem solver_work (F : Formula n) (cs : List (Clause n)) (ok : shorten F=some cs) :
    GroundReadoutBinarySolver.work cs ≤ 32*(F.length+1)*(n+1)^2 + 128*(n+1)^3 := by
  simpa only [length_pairs F cs ok] using GroundReadoutBinarySolver.work_bound cs

/-- Charge the outer clause-list inspection and at most two literal-list
inspections per clause. An empty encountered clause stops the scan. -/
def scan : Formula n → Option (List (Clause n)) × ℕ
  | [] => (some [],1)
  | []::_ => (none,2)
  | (l::ls)::rest =>
    let tail := scan rest
    (tail.1.map (firstPair l ls :: ·),tail.2+3)

theorem scan_cost (F : Formula n) : (scan F).1=shorten F ∧ (scan F).2≤3*F.length+1 := by
  induction F with
  | nil => exact ⟨rfl,by simp [scan]⟩
  | cons c rest ih =>
    cases c with
    | nil => simp [scan,shorten]; omega
    | cons l ls =>
      simp only [scan,shorten,ih.1,List.length_cons,true_and]
      omega

def metered (F : Formula n) : Option (Vector Bool n) × ℕ :=
  let scanned := scan F
  match scanned.1 with
  | none => (none,scanned.2)
  | some cs =>
    let solved := GroundReadoutBinarySolver.metered cs
    (solved.value,scanned.2+solved.steps)

theorem metered_correct (F : Formula n) : (metered F).1=assignment F ∧
    (metered F).2 ≤ 3*F.length+1 + (32*(F.length+1)*(n+1)^2 + 128*(n+1)^3) := by
  obtain ⟨gen,time⟩ := scan_cost F
  cases result : (scan F).1 with
  | none =>
    simp [metered,assignment,←gen,result]
    omega
  | some cs =>
    have ok := gen.symm.trans result
    simp only [metered,assignment,result,ok,Option.bind_some,GroundReadoutBinarySolver.metered_solve,true_and]
    exact ⟨rfl,Nat.add_le_add time (solver_work F cs ok)⟩

def missed : Formula 3 := [[(0,true),(1,true),(2,true)],[(0,false)],[(1,false)]]

theorem missed_control : assignment missed=none ∧
    IsingImprovement.weight missed (candidate missed (fun i => decide (i=2))) = -2 := by
  refine ⟨by decide +kernel,?_⟩
  rw [EqualityChainCut.candidate_weight]
  have zero : EqualityChainCut.violations missed (fun i => decide (i=2))=0 := by decide
  rw [zero]
  decide

end PhysicalPnp.BinaryFormulaImprovement
