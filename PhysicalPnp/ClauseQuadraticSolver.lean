import PhysicalPnp.ClauseQuadratic
import PhysicalPnp.EqualityChainCut

/-! The fast promised decision reads the public CNF, interpolates its low
coefficients and checks the minimum-cut assignment against the clauses.
A second total interface checks the semantic promise before reporting
unsatisfiability. Its class test can expand exponentially in clause width. -/
namespace PhysicalPnp.ClauseQuadratic

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Answer)

def decideSAT (F : Formula n) := F.eval (minimum F)

theorem decide_sound (F : Formula n) (yes : decideSAT F=true) : F.eval (minimum F)=true := yes

theorem decide_complete (F : Formula n) (prom : IsSubmodularQuadratic F) :
    decideSAT F=true ↔ ∃ x,F.eval x=true := by
  refine ⟨fun h=>⟨minimum F,h⟩,?_⟩
  rintro ⟨x,hit⟩
  have le := optimal F prom x
  rw [(EqualityChainCut.zero_violations F x).mpr hit] at le
  exact (EqualityChainCut.zero_violations ..).mp (by omega)

theorem physical_cut (F : Formula n) (hit : decideSAT F=true) :
    IsingImprovement.weight F (EqualityChainCut.candidate F (minimum F)) = -2 := by
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr (decide_sound F hit)]
  decide

def solve (F : Formula n) : Answer n :=
  let x := minimum F
  if F.eval x then .found x else if recognize F then .unsat else .unknown

theorem found_iff (F : Formula n) (x : Fin n→Bool) :
    solve F=.found x ↔ F.eval x=true ∧ minimum F=x := by
  by_cases h : F.eval (minimum F)=true <;> simp [solve,h]
  · exact fun eq=>eq ▸ h
  · cases r : recognize F <;> simp [r]
    all_goals exact fun hx eq => h (eq.symm ▸ hx)

theorem unsat_iff (F : Formula n) :
    solve F=.unsat ↔ IsSubmodularQuadratic F ∧ ¬∃ x,F.eval x=true := by
  by_cases prom : IsSubmodularQuadratic F
  · have r := (recognize_iff F).mpr prom
    have decision := decide_complete F prom
    unfold decideSAT at decision
    by_cases y : F.eval (minimum F)=true <;> simp [solve,r,y,prom,←decision]
  · have r : recognize F=false := Bool.eq_false_iff.mpr (fun h=>prom ((recognize_iff F).mp h))
    cases y : F.eval (minimum F) <;> simp [solve,y,r,prom]

theorem found_cut (F : Formula n) (x : Fin n→Bool) (hit : solve F=.found x) :
    IsingImprovement.weight F (EqualityChainCut.candidate F x) = -2 := by
  have ok := ((found_iff F x).mp hit).1
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr ok]
  decide

/-- A pair of width-three clauses costs exactly one when the first bit
is false and the second true. Their cubic terms cancel. -/
def cancelledPair : Formula 3 :=
  [[(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

theorem cancelled_shape : recognize cancelledPair=true ∧
    sample cancelledPair {0,1} = -1 ∧ sample cancelledPair {0,2}=0 := by
  rw [sample_coeff _ _ (by decide),sample_coeff _ _ (by decide)]
  decide

theorem cancelled_found : decideSAT cancelledPair=true :=
  (decide_complete _ ((recognize_iff _).mp cancelled_shape.1)).mpr ⟨fun _=>true,by decide⟩

/-- Repeating a literal in an additional unit forces the first input false;
the second unit forces the second input true. -/
def opposed : Formula 3 := cancelledPair ++ [[(0,false),(0,false)],[(1,true)]]

theorem cancelled_no : solve opposed=.unsat :=
  (unsat_iff opposed).mpr ⟨(recognize_iff opposed).mp (by decide),by decide⟩

theorem no_variables : decideSAT ([] : Formula 0)=true ∧ solve ([[]] : Formula 0)=.unsat := by
  constructor
  · exact (decide_complete _ ((recognize_iff _).mp (by decide))).mpr ⟨fun _=>false,rfl⟩
  · exact (unsat_iff _).mpr ⟨(recognize_iff _).mp (by decide),by decide⟩

end PhysicalPnp.ClauseQuadratic
