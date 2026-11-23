import PhysicalPnp.IsingImprovement

/-! Polynomially verifiable certificates that a supplied reference configuration is
already optimal, for every compiled verifier word, characterize NP = coNP. -/

namespace PhysicalPnp.OptimalCertificates

def complement (L : Language) : Language := fun x => !(L x)

theorem twice (L : Language) : complement (complement L)=L := by
  funext x; simp [complement]

def InCoNP (L : Language) := InNP (complement L)

def NPEqualsCoNP := ∀ L : Language, InNP L ↔ InCoNP L

private def swapAnswer : Control q → Control q
  | .live s => .live s
  | .halt b => .halt (!b)

private def swapAction (a : Action q w) : Action q w := {a with control:=swapAnswer a.control}

private def dual (M : Machine) : Machine :=
  ⟨M.extraStates,M.workSymbols,fun s a => swapAction (M.transition s a)⟩

private def dualConfig (M : Machine) (c : M.Config) : (dual M).Config := ⟨c.pos,swapAnswer c.control,c.tape⟩

private theorem dualAction (M : Machine) (q : Control M.extraStates) (s : Symbol M.workSymbols) :
    (dual M).action (swapAnswer q) s=swapAction (M.action q s) := by cases q <;> rfl

private theorem dualStep (M : Machine) (c : M.Config) :
    (dual M).step (dualConfig M c)=dualConfig M (M.step c) := by
  simp only [Machine.step,dualConfig,dualAction,swapAction]

private theorem dualRun (M : Machine) (c : M.Config) (t : ℕ) :
    (dual M).run (dualConfig M c) t=dualConfig M (M.run c t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Machine.run,ih,dualStep]

/-- Flip only the two halting answers of the same finite transition table.
The time bound is exactly that of the original decider. -/
theorem p_complement {L : Language} (decider : InP L) : InP (complement L) := by
  obtain ⟨M,p,h⟩ := decider
  refine ⟨dual M,p,fun x => ?_⟩
  change ((dual M).run (dualConfig M (M.initial x [])) _).control=_
  rw [dualRun]
  change swapAnswer (M.run _ _).control=_
  rw [h]; rfl

theorem pnp_implies_npconp (eq : PEqualsNP) : NPEqualsCoNP := by
  intro L
  constructor
  · intro yes
    exact p_subset_np (p_complement ((eq L).mpr yes))
  · intro no
    have h := p_complement ((eq (complement L)).mpr no)
    rw [twice] at h
    exact p_subset_np h

private theorem all_improvements_np (V : Machine) (w t : Polynomial ℕ)
    (total : ∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) :
    InNP (IsingImprovement.language V w t) :=
  ⟨V,w,t,total,fun x => IsingImprovement.language_correct V w t x (total x)⟩

private theorem cover {L : Language} (h : InNP L) :
    ∃ (V : Machine) (w t : Polynomial ℕ),
      (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) ∧ IsingImprovement.language V w t=L := by
  obtain ⟨V,w,t,total,spec⟩ := h
  exact ⟨V,w,t,total,funext fun x => Bool.eq_iff_iff.mpr
    ((IsingImprovement.language_correct V w t x (total x)).trans (spec x).symm)⟩

def VerifiableOptima := ∀ (V : Machine) (w t : Polynomial ℕ),
  (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InNP (IsingImprovement.optimalLanguage V w t)

theorem npconp_iff_verifiable_optima : NPEqualsCoNP ↔ VerifiableOptima := by
  constructor
  · intro eq V w t total
    rw [IsingImprovement.optimalLanguage,IsingImprovement.no_improvement_complement]
    exact (eq _).mp (all_improvements_np V w t total)
  · intro certify
    have closed (L : Language) (h : InNP L) : InNP (complement L) := by
      obtain ⟨V,w,t,total,rep⟩ := cover h
      rw [← rep]
      have certified := certify V w t total
      rw [IsingImprovement.optimalLanguage,IsingImprovement.no_improvement_complement] at certified
      exact certified
    intro L
    refine ⟨closed L,fun h => ?_⟩
    simpa only [twice] using closed (complement L) h

theorem pnp_iff_decidable_optima : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (IsingImprovement.optimalLanguage V w t) := by
  rw [IsingImprovement.p_equals_np_iff_improvement]
  constructor
  · intro solve V w t total
    rw [IsingImprovement.optimalLanguage,IsingImprovement.no_improvement_complement]
    exact p_complement (solve V w t total)
  · intro solve V w t total
    have h := solve V w t total
    rw [IsingImprovement.optimalLanguage,IsingImprovement.no_improvement_complement] at h
    exact (twice _ ▸ p_complement (show InP (complement _) from h) : InP _)

end PhysicalPnp.OptimalCertificates
