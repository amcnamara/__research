import PhysicalPnp.DetectorPlacementTrap
import PhysicalPnp.DetectorPlacementBalance
import PhysicalPnp.ClauseFrontierForestRawWork
import PhysicalPnp.ClauseFrontierForestControlRaw
import PhysicalPnp.IsingLocalHierarchy

/-! At any fixed temperature concentrating half the Gibbs mass on a unique
perfect layout, a uniform one-site Metropolis search can need exponentially
many attempts. The comparison is made on the same raw files that the
algebraic forest reader solves with polynomial indexed work. -/
namespace PhysicalPnp.DetectorPlacement.Kinetics

open Std.Sat Cooling
open scoped BigOperators
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

def valid (n : ℕ) (S : Pattern n) := S.card≤n+1
instance (n : ℕ) : DecidablePred (valid n) := fun _ => inferInstanceAs (Decidable (_≤_))

noncomputable def chain (F : CNF (Fin n)) (beta : ℝ) :=
  DetectorPlacementMetropolis.chain (valid n) (Trap.energy F) beta

noncomputable def found (F : CNF (Fin n)) (beta : ℝ) (t : ℕ) (x : Fin n→Bool) :=
  GibbsBarrier.hit (chain F beta) (fun S=>S∈ground F) t (spare x)

theorem trap_bound (F : CNF (Fin n)) (x : Fin n→Bool) (bad : F.eval x=false)
    (beta : ℝ) (nonneg : 0≤beta) (t : ℕ) : found F beta t x ≤ t*factor F beta := by
  have excluded : spare x∉ground F := by
    intro g
    have eq := (Finset.mem_filter.mp g).2
    simp [loss,spare_misses] at eq
  have step (i : Site n) (legal : valid n (DetectorPlacementMetropolis.toggle (spare x) i)) :
      1/((padded F).length:ℝ) ≤ Trap.energy F (DetectorPlacementMetropolis.toggle (spare x) i) -
        Trap.energy F (spare x) := Trap.activation F x bad i legal
  have b := DetectorPlacementMetropolis.trap_hit (valid n) (Trap.energy F) beta nonneg (spare x)
    (1/((padded F).length:ℝ)) step (fun S=>S∈ground F) excluded t
  simpa [found,chain,factor,div_eq_mul_inv] using b

theorem exponential (F : CNF (Fin n)) (x : Fin n→Bool) (bad : F.eval x=false)
    (unique : (ClauseFrontierForest.models F).card=1) (beta : ℝ) (nonneg : 0≤beta)
    (concentrated : 1/2≤success F (factor F beta)) (t : ℕ) :
    found F beta t x ≤ t/(2:ℝ)^n := by
  have low : 0≤factor F beta := (Real.exp_pos _).le
  have hi : factor F beta≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have wt := necessary F unique _ low hi concentrated
  have rate : factor F beta≤1/(2:ℝ)^n := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm] at wt)
  simpa [div_eq_mul_inv] using (trap_bound F x bad beta nonneg t).trans (mul_le_mul_of_nonneg_left rate (by positivity))

noncomputable def randomStart (F : CNF (Fin n)) (beta : ℝ) (t : ℕ) :=
  (∑ x : Fin n→Bool,found F beta t x)/(2:ℝ)^n

theorem random_bound (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (concentrated : 1/2≤success F (factor F beta)) (t : ℕ) :
    randomStart F beta t ≤ (t+1)/(2:ℝ)^n := by
  have bounds (x : Fin n→Bool) :
      found F beta t x ≤ (if F.eval x then (1:ℝ) else 0) + t/(2:ℝ)^n := by
    cases v : F.eval x with
    | false => simpa using exponential F x v unique beta nonneg concentrated t
    | true =>
      simp only [if_true]
      exact (GibbsBarrier.hit_mem _ _ _ _).2.trans (le_add_of_nonneg_right (by positivity))
  have total := Finset.sum_le_sum (fun x (_ : x∈Finset.univ)=>bounds x)
  have count : (∑ x : Fin n→Bool, if F.eval x then (1:ℝ) else 0) = 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast unique
  rw [Finset.sum_add_distrib,count] at total
  have repeated : (∑ _ : Fin n→Bool,t/(2:ℝ)^n)=t := by simp [div_eq_mul_inv]; field_simp
  rw [repeated,add_comm] at total
  exact div_le_div_of_nonneg_right total (by positivity)

def file (k : ℕ) := HistoryCNF.serialize (ClauseFrontierForestControl.formula k true)

private theorem packed (k : ℕ) :
    ∃ p,SpectralRawFormula.parse (file k)=some p ∧ p.names.length=k+5 ∧
      (ClauseFrontierForest.plan p.formula).certified=true ∧
      (ClauseFrontierForest.models p.formula).card=1 := by
  let F := ClauseFrontierForestControl.formula k true
  let f : Fin (ClauseFrontierForestControl.width k) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let p := SpectralRawFormula.pack (F.relabel f)
  obtain ⟨e,rn,_⟩ := ClauseOccurrenceQuotient.packing_names F (ClauseFrontierForestControl.full k true) f
  have h : SpectralRawFormula.parse (file k)=some p := by
    simp [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize,p,F,f]
  have dim := Fintype.card_congr e
  simp only [Fintype.card_fin] at dim
  obtain ⟨p',got,ok,minEq,_⟩ := ClauseFrontierForestControl.file k true
  obtain rfl : p=p' := Option.some.inj (h.symm.trans got)
  refine ⟨_,h,?_,ok,(ClauseFrontierForest.minimum_spec p.formula).2 ok ▸ minEq⟩
  change 4+(k+1)=p.names.length at dim
  omega

theorem same_file (k : ℕ) :
    ∃ p,SpectralRawFormula.parse (file k)=some p ∧
      (ClauseFrontierForest.RawWork.report (file k)).work≤1000000000*((file k).length+1)^7 ∧
      ∀ beta : ℝ, 0≤beta → 1/2≤success p.formula (factor p.formula beta) → ∀t,
        randomStart p.formula beta t ≤ (t+1)/(2:ℝ)^(k+5) := by
  obtain ⟨p,h,dim,ok,one⟩ := packed k
  exact ⟨p,h,ClauseFrontierForest.RawWork.certified_work _ _ h ok,fun b nonneg half t=>
    (random_bound p.formula one b nonneg half t).trans_eq (by rw [dim])⟩

private theorem length_bound (k : ℕ) : (file k).length+1≤64*(k+6)^3 := by
  let N := ClauseFrontierForestControl.width k
  have index : N.size≤N := Nat.size_le.mpr Nat.lt_two_pow_self
  have width : 2*N.size+3≤3*(k+6) := by change N.size≤4+(k+1) at index; omega
  have rows : 8*(k+3)*(k+6) ≤ 8*(k+6)^2 := by nlinarith [Nat.zero_le k]
  have both := Nat.mul_le_mul width rows
  have src : (file k).length ≤ 1+(2*N.size+3)*(8*(k+3)*(k+6)) := ClauseFrontierForestControl.file_bound k true
  nlinarith [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]

/-- Every fixed polynomial number of attempts in original file bits
eventually has less than half a chance, even after randomizing the signs
in the initial beacon installation. The public solver on those files is
metered all the way from the original word to its verified witness. -/
theorem cofinal (C d : ℕ) : ∃start : ℕ,∀k≥start,∃ p,SpectralRawFormula.parse (file k)=some p ∧
    (ClauseFrontierForest.RawWork.report (file k)).work≤1000000000*((file k).length+1)^7 ∧
    ∀beta : ℝ,0≤beta → 1/2≤success p.formula (factor p.formula beta) →
      randomStart p.formula beta (C*((file k).length+1)^d) < 1/2 := by
  obtain ⟨start,limit⟩ := Filter.eventually_atTop.mp (pow_dominates (4*(C+1)*64^d) (3*d))
  refine ⟨start,?_⟩
  intro k hk
  obtain ⟨p,got,work,cap⟩ := same_file k
  refine ⟨p,got,work,?_⟩
  intro beta nonneg half
  let B := 64^d*(k+6)^(3*d)
  have term : ((file k).length+1)^d≤B := by
    apply (Nat.pow_le_pow_left (length_bound k) d).trans_eq
    simp [B,mul_pow,pow_mul]
  have positive : 1≤B := Nat.succ_le_of_lt (by dsimp [B]; positivity : 0<B)
  have lhs : C*((file k).length+1)^d + 1 ≤ (C+1)*B := by
    rw [Nat.add_one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C term) positive
  have large := limit (k+6) (by omega)
  have growth : 4*((C+1)*B) < 2^(k+6) := by
    simpa only [B,Nat.mul_assoc] using large
  have rhs : 2^(k+6)=2*2^(k+5) := by rw [show k+6=k+5+1 by omega,pow_succ,Nat.mul_comm]
  rw [rhs] at growth
  have small : 2*(C*((file k).length+1)^d+1) < 2^(k+5) := by omega
  have castR : 2*((C*((file k).length+1)^d:ℕ):ℝ)+2 < 2^(k+5) := by
    exact_mod_cast (by omega : 2*(C*((file k).length+1)^d)+2<2^(k+5))
  apply (cap beta nonneg half _).trans_lt
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2^(k+5))).mpr
  linarith

/-- One polynomially specified inverse temperature for the whole file. -/
noncomputable def cold (w : Word) : ℝ := (4*(w.length:ℝ)+2)*((2*w.length+2)*Real.log 2)

private theorem cold_nonnegative (w : Word) : 0≤cold w := by
  unfold cold
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

/-- On the same parsed files and the same normalized transition kernel,
the stationary ground mass is already at least one half. Every prescribed
polynomial time horizon eventually fails to attain that hitting probability
from the explicitly sampled initial sign layouts. -/
theorem stationary_contrast (C d : ℕ) : ∃ start : ℕ,∀k≥start,
    let w := file k
    ∃ p,SpectralRawFormula.parse w=some p ∧
      (ClauseFrontierForest.RawWork.report w).work≤1000000000*(w.length+1)^7 ∧
      (1/2≤∑ S ∈ ground p.formula,Balance.equilibrium p.formula (cold w) S) ∧
      randomStart p.formula (cold w) (C*(w.length+1)^d) < 1/2 := by
  obtain ⟨start,series⟩ := cofinal C d
  refine ⟨start,?_⟩
  intro k hk
  obtain ⟨p,got,work,trapped⟩ := series k hk
  obtain ⟨known,parse,_,_,one⟩ := packed k
  have same : known=p := Option.some.inj (parse.symm.trans got)
  have oneHere : (ClauseFrontierForest.models p.formula).card=1 := same ▸ one
  have half := raw_sufficient (file k) p got (show 0<(ClauseFrontierForest.models p.formula).card by omega)
    (cold (file k)) le_rfl
  refine ⟨p,got,work,?_,trapped _ (cold_nonnegative _) half⟩
  rw [Balance.ground_probability]
  exact half

end PhysicalPnp.DetectorPlacement.Kinetics
