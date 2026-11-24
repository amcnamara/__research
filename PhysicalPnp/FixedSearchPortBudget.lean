import PhysicalPnp.FixedSearchPhysicalRace

/-! A finite port record per physical query. Count the entire compiled
input image and every binary port in the readout's spacetime cone. The
original host is responsible for assembling the image and checking the
answer. This is an upper charge on storage, not a lower bound on entropy. -/
namespace PhysicalPnp.FixedSearch.PhysicalRace

open FixedProgram.Table (size)
open FixedProgram.Cone (rail)
open HistoryBoundaryCodeCapacity (Cells)

/-- Width of the entire finite preparation, including table and input bits. -/
def span (i u : ℕ) :=
  max (rail (states i u) (depth u)).length (size (states i u) (2*depth u+1))

set_option maxRecDepth 4096 in
theorem outside (i u : ℕ) (q : Word) (j : ℤ) (away : j<0 ∨ (span i u:ℤ)≤j) :
    loaded i u q j=FixedProcessorExact.portCode (FixedProgram.idle,false,none) :=
  congrArg FixedProcessorExact.portCode
    (FixedProgram.Cone.finite_seed (TimedGuest.machine i u).device (HistoryCNF.siteIndex _) q [] (depth u) j away)

def historySlots (t : ℕ) := ∑ r ∈ Finset.range (t+1), (2*r+1)

theorem history_square (t : ℕ) : historySlots t=(t+1)^2 := by
  induction t with
  | zero => simp [historySlots]
  | succ t ih =>
    unfold historySlots at *
    rw [Finset.sum_range_succ,ih]
    ring

def portCost (i u : ℕ) := 956*(span i u+historySlots (ticks i u))

def portCap (t : ℕ) := 956*(bound t+size (states t t) (2*depth t+1)+(bound t+1)^2)

private theorem port_cost_le {i u t : ℕ} (listed : i≤u) (within : u≤t) : portCost i u ≤ portCap t := by
  have choice := listed.trans within
  have product : (u+1)*(i+5)≤(t+1)*(t+5) := Nat.mul_le_mul (by omega) (by omega)
  have k : states i u ≤ states t t := by
    unfold states
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have d : 2*depth u+1 ≤ 2*depth t+1 := by unfold depth; omega
  have dataSize : size (states i u) (2*depth u+1)≤size (states t t) (2*depth t+1) := by
    unfold size
    gcongr
  have ⟨steps,rules⟩ := resources listed within
  have wide : span i u ≤ bound t+size (states t t) (2*depth t+1) := by unfold span; omega
  unfold portCost portCap
  rw [history_square]
  gcongr

/-- Actual port-slot charges accumulated only through the first successful candidate. -/
def record (b : Bench e s) (t : ℕ) (x : Word) := measure portCost b t x

theorem record_bound (b : Bench e s) (t : ℕ) (x : Word) :
    (record b t x).2 ≤ (t+1)^2*x.length*portCap t :=
  measure_bound b t x _ _ (fun _ _=>port_cost_le)

/-- Substitute an arbitrary polynomial horizon into the explicit finite
preparation and backwards-cone charges. The variable is original bit length. -/
noncomputable def costPolynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  let k := (4+(p+5))*(((p+1)*(p+5)+1)+2+1)*2
  let d := (p+1)+(p+1)+1
  let w := 2*d+1
  let data := 1+(k+(2*(4*k)+(w*4+((k*(k*k))*k+2*(w*k)))))
  let time := 4096*(k+1)^8*(d+1)^3
  (p+1)^2*Polynomial.X*(956*(time+data+(time+1)^2))

theorem cost_eval (p : Polynomial ℕ) (n : ℕ) :
    (costPolynomial p).eval n = (p.eval n+1)^2*n*portCap (p.eval n) := by
  simp [costPolynomial,portCap,bound,states,depth,size]

theorem polynomial_record_of_equality (same : PEqualsNP) :
    ∃ p r : Polynomial ℕ, ∀ (e s : ℕ), e+s≤239 → ∀ (b : Bench e s) (x : Word),
      ((record b (p.eval x.length) x).1.isSome=true ↔ HistoryCNF.BinarySAT x) ∧
      (record b (p.eval x.length) x).2 ≤ r.eval x.length := by
  obtain ⟨p,works⟩ := deadline_of_equality same
  refine ⟨p,costPolynomial p,fun e s ok b x=>⟨?_,?_⟩⟩
  · simpa only [record,measure_agrees portCost ok] using works x
  · rw [cost_eval]
    exact record_bound ..

/-- A lower bound on the finite physical record, uniformly over all
polynomials of raw input length, is sufficient for ordinary separation. -/
theorem port_obstruction {e s : ℕ} (ok : e+s≤239) (fails : ∀r : Polynomial ℕ, ∃x : Word,
    HistoryCNF.BinarySAT x ∧ ∃b : Bench e s, ∀t : ℕ, (record b t x).1.isSome=true →
      r.eval x.length < (record b t x).2) : ¬PEqualsNP := by
  intro same
  obtain ⟨p,r,upper⟩ := polynomial_record_of_equality same
  obtain ⟨x,yes,b,cost⟩ := fails r
  have ⟨found,within⟩ := upper e s ok b x
  exact (Nat.not_lt.mpr within) (cost _ (found.mpr yes))

end PhysicalPnp.FixedSearch.PhysicalRace
