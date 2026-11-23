import PhysicalPnp.ClauseProductEncoding
import PhysicalPnp.SignedCut

/-! A fixed-temperature realization of programmable product fields. Each
exposed bit has h unit bonds to its own pinned reference. Its preparation
error at fugacity one half is exactly 1/(2^h+1). -/

namespace PhysicalPnp.ProductFieldGibbs

open LocalReferenceSpin (Formula)
open ClauseProductMean (bitMass mass mean Bounds)
open ClauseProductEncoding (errorAt passMass)

abbrev Assignment (n : ℕ) := Fin n → Bool

def rig (n h : ℕ) : SignedCut.Network (Fin n × Bool) (Fin n × Fin h) where
  left e := (e.1,false)
  right e := (e.1,true)
  negative _ := false

def state (w a : Assignment n) (i : Fin n × Bool) := if i.2 then w i.1 else a i.1
def charge (h : ℕ) (b want : Bool) := if b=want then 0 else h
def energy (h : ℕ) (w a : Assignment n) := ∑ i,charge h (a i) (w i)

theorem physical_energy (n h : ℕ) (w a : Assignment n) :
    SignedCut.energy (rig n h) (state w a) = energy h w a := by
  rw [SignedCut.energy,Fintype.sum_prod_type,energy]
  apply Finset.sum_congr rfl
  intro i _
  cases x : a i <;> cases y : w i <;>
    simp [SignedCut.cost,rig,state,IsingSignedPatch.edgeCost,HotChain.mismatch,charge,x,y]

theorem hardware (n h : ℕ) : Fintype.card (Fin n × Fin h)=n*h := by simp

def weight (z : ℚ) (h : ℕ) (w a : Assignment n) := z^(energy h w a)
def partition (z : ℚ) (h : ℕ) (w : Assignment n) := ∑ a, weight z h w a

def fields (z : ℚ) (h : ℕ) (w : Assignment n) (i : Fin n) : ℚ :=
  if w i then 1/(1+z^h) else z^h/(1+z^h)

private theorem site (z : ℚ) (pos : 0<z) (h : ℕ) (w : Assignment n) (i : Fin n) (b : Bool) :
    bitMass (fields z h w i) b=z^(charge h b (w i))/(1+z^h) := by
  have den : 1+z^h≠0 := by positivity
  cases s : w i <;> cases b <;> simp [bitMass,fields,charge,s] <;> field_simp

theorem law (z : ℚ) (pos : 0<z) (h : ℕ) (w a : Assignment n) :
    mass (fields z h w) a = weight z h w a/(1+z^h)^n := by
  simp only [mass,site z pos,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,weight,energy]

theorem total (z : ℚ) (pos : 0<z) (h : ℕ) (w : Assignment n) :
    partition z h w=(1+z^h)^n := by
  have h' := ClauseProductMean.mass_sum (fields z h w)
  simp_rw [law z pos] at h'
  rw [←Finset.sum_div,div_eq_iff (by positivity)] at h'
  simpa only [partition,one_mul] using h'

theorem valid (z : ℚ) (pos : 0<z) (h : ℕ) (w : Assignment n) : Bounds (fields z h w) := by
  intro i
  have den : 0<1+z^h := by positivity
  have term : 0≤z^h := by positivity
  cases s : w i <;> simp only [fields,s,if_true,Bool.false_eq_true,if_false]
  all_goals exact ⟨by positivity,(div_le_iff₀ den).mpr (by linarith)⟩

theorem exact_error (h : ℕ) (w : Assignment n) (i : Fin n) :
    errorAt (fields (1/2) h w) w i=1/((2:ℚ)^h+1) := by
  have powPos : 0 < (2:ℚ)^h := by positivity
  cases s : w i <;> simp [errorAt,fields,s,div_pow] <;> field_simp

def taps (F : Formula n) := ClauseProductEncoding.precision F.length
def prepare (F : Formula n) (w : Assignment n) := fields (1/2) (taps F) w

theorem calibrated (F : Formula n) (w : Assignment n) (i : Fin n) :
    errorAt (prepare F w) w i ≤ ClauseProductEncoding.budget F.length := by
  rw [prepare,exact_error,ClauseProductEncoding.budget]
  apply one_div_le_one_div_of_le (by positivity)
  have lower := (ClauseProductEncoding.denominator_bounds F.length).1
  simp only [ClauseProductEncoding.denominator,Nat.add_zero] at lower
  have h : 2*((F.length:ℚ)+1) < (2:ℚ)^(taps F) := by exact_mod_cast lower
  linarith

theorem ready (F : Formula n) (w : Assignment n) (sat : F.eval w=true) :
    mean F (prepare F w)<1/2 ∧ 1/2<passMass
      (fun a => weight (1/2) (taps F) w a/partition (1/2) (taps F) w) F := by
  have hit := ClauseProductEncoding.robust F w sat (prepare F w) (valid _ (by norm_num) _ w) (calibrated F w)
  have eq : mass (prepare F w) = fun a => weight (1/2) (taps F) w a / partition (1/2) (taps F) w := by
    funext a
    rw [prepare,law (1/2) (by norm_num),total (1/2) (by norm_num)]
  exact ⟨hit.1,eq ▸ hit.2⟩

end PhysicalPnp.ProductFieldGibbs
