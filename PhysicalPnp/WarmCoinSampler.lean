import PhysicalPnp.WarmCoinSamplerDie
import PhysicalPnp.WarmIsingInfluence
import Mathlib.Data.Finset.Sort

/-! Executable bounded-fair-bit heat-bath observations for a degree-four
unit signed graph at fugacity 3/4, conditional on arbitrary fixed spins. -/
namespace PhysicalPnp.WarmCoinSampler

open GibbsLastUpdate (Spins)
open WarmIsingInfluence (Free extend pinnedEnergy)
open GibbsPatterns (neighbors)
variable {V J : Type*} [DecidableEq V]

/-- A supplied incident-edge index can be stored once. Loops may occur in
this list and contribute a constant cost regardless of the value written. -/
def incidentCost (G : SignedCut.Network V J) (index : V→Finset J) (i : V) (x : Spins V) (b : Bool) : ℕ :=
  ∑ e∈index i,SignedCut.cost G (Function.update x i b) e

theorem incident_le (G : SignedCut.Network V J) (index : V→Finset J) (i : V) (x : Spins V) (b : Bool) :
    incidentCost G index i x b≤(index i).card := by
  calc
    _ ≤ ∑ _e∈index i,1 := Finset.sum_le_sum (fun e _=>by
      unfold SignedCut.cost IsingSignedPatch.edgeCost HotChain.mismatch
      split_ifs <;> decide)
    _ = _ := by simp

private theorem split_local [Fintype J] [DecidableEq J] (G : SignedCut.Network V J) (i : V) (x : Spins V) (b : Bool) :
    SignedCut.energy G (Function.update x i b) = incidentCost G (neighbors G) i x b +
      ∑ e∈(neighbors G i)ᶜ,SignedCut.cost G x e := by
  classical
  rw [SignedCut.energy,←Finset.sum_add_sum_compl (neighbors G i) (fun e=>SignedCut.cost G (Function.update x i b) e)]
  apply congrArg (_+·)
  apply Finset.sum_congr rfl
  intro e outside
  have notIn := Finset.mem_compl.mp outside
  have left : G.left e≠i := fun h=>notIn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩)
  have right : G.right e≠i := fun h=>notIn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)
  simp only [SignedCut.cost,Function.update_of_ne left,Function.update_of_ne right]

def pinnedQuota (G : SignedCut.Network V J) (index : V→Finset J) (pins : Finset V) (fixed : V→Bool)
    (i : Free pins) (x : Spins (Free pins)) : ℕ :=
  let c := incidentCost G index i.val (extend pins fixed x)
  quota (c false) (c true)

theorem quota_bound (G : SignedCut.Network V J) (index : V→Finset J) (pins : Finset V) (fixed : V→Bool)
    (degree : ∀i : Free pins,(index i.val).card≤4) (i : Free pins) (x : Spins (Free pins)) :
    pinnedQuota G index pins fixed i x≤die :=
  (table _ _ ((incident_le ..).trans (degree i)) ((incident_le ..).trans (degree i))).1

/-- Common exterior energy cancels exactly, even with parallel bonds, loops
and arbitrarily fixed exterior bits. -/
theorem quota_correct [Fintype J] (G : SignedCut.Network V J) (index : V→Finset J) (pins : Finset V) (fixed : V→Bool)
    (indexed : ∀i : Free pins,index i.val=neighbors G i.val) (degree : ∀i : Free pins,(index i.val).card≤4)
    (i : Free pins) (x : Spins (Free pins)) :
    (pinnedQuota G index pins fixed i x:ℝ)/die=(GibbsHeatCoins.coins (pinnedEnergy G pins fixed) (z:=3/4) (by norm_num)).prob i x true := by
  classical
  have near (b : Bool) : incidentCost G index i.val (extend pins fixed x) b=
      incidentCost G (neighbors G) i.val (extend pins fixed x) b := by simp only [incidentCost,indexed i]
  rw [pinnedQuota,(table _ _ ((incident_le ..).trans (degree i)) ((incident_le ..).trans (degree i))).2,
    WarmIsingInfluence.pinned_coin]
  simp only [near,GibbsHeatCoins.coins,split_local,pow_add,←add_mul]
  exact (mul_div_mul_right _ _ (by positivity)).symm

/-- One rational die selects a free index and writes the assigned spin.
The implementation computes two sums over at most four incident records. -/
def observe {P : ℕ} (G : SignedCut.Network V J) (index : V→Finset J) (pins : Finset V) (fixed : V→Bool)
    (address : Fin P ≃ Free pins) (T k : ℕ) (x : Spins (Free pins)) (u : Fin (slots P T k)→Bool) : Spins (Free pins) :=
  sample (move address (pinnedQuota G index pins fixed)) T k x u

theorem observe_error [Fintype V] [Fintype J] {P : ℕ} (G : SignedCut.Network V J)
    (index : V→Finset J) (pins : Finset V) [Nonempty (Free pins)] (fixed : V→Bool) (address : Fin P ≃ Free pins)
    (indexed : ∀i : Free pins,index i.val=neighbors G i.val) (degree : ∀i : Free pins,(index i.val).card≤4)
    (T k : ℕ) (f : Spins (Free pins)→ℝ) (band : ∀s,f s∈Set.Icc (0:ℝ) 1) (x : Spins (Free pins)) :
    |mean (fun u=>f (observe G index pins fixed address T k x u))-
      RandomScanLaws.atTime (GibbsSingleSpin.randomScan (pinnedEnergy G pins fixed) (z:=3/4) (by norm_num)
        (WarmScanCoupling.uniform (Free pins))) T f x|≤(1/2:ℝ)^k := by
  have npos : 0<P := by
    have eq := Fintype.card_congr address
    rw [Fintype.card_fin] at eq
    exact eq ▸ Fintype.card_pos
  have room : 0<P*die := Nat.mul_pos npos (by decide)
  rw [←exact_scan address (pinnedEnergy G pins fixed) _ (quota_bound G index pins fixed degree)
    (quota_correct G index pins fixed indexed degree)]
  exact sample_error room _ _ _ _ band x

/-- A canonical, executable numbering when input vertices are numbered. -/
def numbering {n : ℕ} (pins : Finset (Fin n)) : Fin (pinsᶜ.card) ≃ Free pins :=
  (((pinsᶜ).orderIsoOfFin rfl).toEquiv).trans (Equiv.subtypeEquivRight (fun _=>Finset.mem_compl))

/-- With an explicit numbered graph, the caller supplies only the bond
records, pin specification, starting state, schedule length and fair bits. -/
def fromRecords {n m : ℕ} (G : SignedCut.Network (Fin n) (Fin m)) (pins : Finset (Fin n)) (fixed : Fin n→Bool)
    (T k : ℕ) (x : Spins (Free pins)) (u : Fin (slots pinsᶜ.card T k)→Bool) :=
  observe G (neighbors G) pins fixed (numbering pins) T k x u

theorem records_event {n m : ℕ} (G : SignedCut.Network (Fin n) (Fin m)) (pins : Finset (Fin n))
    [Nonempty (Free pins)] (fixed : Fin n→Bool) (degree : ∀i : Free pins,(neighbors G i.val).card≤4)
    (T k : ℕ) (event : Spins (Free pins)→Prop) [DecidablePred event] (x : Spins (Free pins)) :
    |mean (fun u=>GibbsBarrier.mark event (fromRecords G pins fixed T k x u))-
      RandomScanLaws.atTime (GibbsSingleSpin.randomScan (pinnedEnergy G pins fixed) (z:=3/4) (by norm_num)
        (WarmScanCoupling.uniform (Free pins))) T (GibbsBarrier.mark event) x|≤(1/2:ℝ)^k :=
  observe_error G _ pins fixed _ (fun _=>rfl) degree T k _ (fun s=>by unfold GibbsBarrier.mark; split <;> norm_num) x

/-- With every spin locked, the returned free configuration is unique and
extending it always returns exactly the public boundary. -/
theorem all_pinned {n m : ℕ} (G : SignedCut.Network (Fin n) (Fin m)) (fixed : Fin n→Bool) (T k : ℕ)
    (x : Spins (Free (Finset.univ : Finset (Fin n)))) (u) :
    extend Finset.univ fixed (fromRecords G Finset.univ fixed T k x u) = fixed := by
  funext i
  exact WarmIsingInfluence.extend_pinned _ _ _ (Finset.mem_univ i)

/-- One polynomial in input size bounds all offered random bits whenever
the step count, number of free sites and precision parameter have polynomial bounds. -/
theorem polynomial_budget (sites steps precision : Polynomial ℕ) (n P T k : ℕ)
    (hs : P≤sites.eval n) (ht : T≤steps.eval n) (hp : k≤precision.eval n) :
    slots P T k ≤ (steps*((steps+1+precision)*(sites+21))).eval n := by
  have logle (a : ℕ) : FixedBathTickets.bits a≤a :=
    (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (Nat.lt_two_pow_self.le)
  apply (slots_le P T k).trans
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_natCast,Polynomial.eval_ofNat]
  exact Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.add_le_add ((logle (T+1)).trans (by omega)) hp)
    (Nat.add_le_add_right ((logle P).trans hs) 21))

end PhysicalPnp.WarmCoinSampler
