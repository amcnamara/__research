import PhysicalPnp.ClauseThermalPinTomography
import PhysicalPnp.ClauseThermalPort

/-! Finite precision for the tomography experiment. On a proper ternary
device each conditional mean under independent fair free bits lies on
the one-eighth grid. Different energy functions must disagree by at least
one eighth in some experiment with at most three fixed sites. -/
namespace PhysicalPnp.ClauseThermalPinTomography

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseProductMean (mass bitMass clause mean)
open ClauseViolationMoments (Pins names Extends)
open ClauseSpectralSearch (raw)
open EqualityChainCut (violations)
open private first from PhysicalPnp.ClauseThermalPinTomography

def rates (s : Finset (Fin n)) (a : Fin n→Bool) (i : Fin n) : ℚ :=
  if i∈s then (if a i then 1 else 0) else 1/2

def observed (F : Formula n) (s : Finset (Fin n)) (a : Fin n→Bool) := mean F (rates s a)

private theorem single_mass (s : Finset (Fin n)) (a : Fin n→Bool) (i : Fin n) (b : Bool) :
    bitMass (rates s a i) b=if i∈s then (if b=a i then 1 else 0) else 1/2 := by
  by_cases h : i∈s <;> cases ha : a i <;> cases b <;> norm_num [rates,h,ha,bitMass]

private theorem sector_mass (s : Finset (Fin n)) (a x : Fin n→Bool) :
    mass (rates s a) x=if ∀i∈s,x i=a i then (1/2:ℚ)^sᶜ.card else 0 := by
  by_cases same : ∀i∈s,x i=a i
  · have on (i : Fin n) (hi : i∈s) : bitMass (rates s a i) (x i)=1 := by simp [single_mass,hi,same i hi]
    have off (i : Fin n) (hi : i∈sᶜ) : bitMass (rates s a i) (x i)=1/2 := by simp [single_mass,Finset.mem_compl.mp hi]
    rw [mass,←Finset.prod_mul_prod_compl s,Finset.prod_congr rfl on,Finset.prod_congr rfl off,if_pos same]
    simp
  · have bad := same
    push_neg at bad
    obtain ⟨i,hi,wrong⟩ := bad
    rw [if_neg same]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [single_mass,hi,wrong]

private theorem same_pins (p : Pins n) (a x : Fin n→Bool) (valid : Extends p a) :
    (∀i∈names p,x i=a i) ↔ Extends p x := by
  constructor
  · intro all_ lit hl
    exact (all_ lit.1 (ClauseViolationMoments.mem_names.mpr ⟨lit,hl,rfl⟩)).trans (valid lit hl)
  · intro good i hi
    obtain ⟨lit,hl,rfl⟩ := ClauseViolationMoments.mem_names.mp hi
    exact (good lit hl).trans (valid lit hl).symm

theorem moment_of_pins (F : Formula n) (p : Pins n) (a : Fin n→Bool) (valid : Extends p a) :
    observed F (names p) a=(1/2:ℚ)^(names p)ᶜ.card*raw F p 1 := by
  rw [observed,ClauseProductMean.mean_eq,first,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [sector_mass]
  by_cases ok : Extends p x
  · rw [if_pos ((same_pins p a x valid).mpr ok),if_pos ok]
  · rw [if_neg (fun h=>ok ((same_pins p a x valid).mp h)),if_neg ok,zero_mul,mul_zero]

theorem observations_complete (F G : Formula n) (fw : WidthAtMost F k) (gw : WidthAtMost G k)
    (same : ∀(s : Finset (Fin n)) (a : Fin n→Bool),s.card≤k → observed F s a=observed G s a) :
    ∀x,violations F x=violations G x := by
  apply (complete F G fw gw).mp
  intro p hp
  by_cases compatible : ∃a,Extends p a
  · obtain ⟨a,valid⟩ := compatible
    have cap : (names p).card≤k := by
      apply Nat.le_trans (List.toFinset_card_le _)
      simpa using hp
    have levels := same (names p) a cap
    rw [moment_of_pins F p a valid,moment_of_pins G p a valid] at levels
    exact mul_left_cancel₀ (by positivity) levels
  · have absent (x : Fin n→Bool) : ¬Extends p x := fun h=>compatible ⟨x,h⟩
    simp [first,absent]

private theorem doubled (s : Finset (Fin n)) (a : Fin n→Bool) (l : Fin n×Bool) :
    ∃u : ℤ,2*bitMass (rates s a l.1) (!l.2)=(u:ℚ) := by
  rw [single_mass]
  by_cases on : l.1∈s
  · by_cases eq : (!l.2)=a l.1
    · exact ⟨2,by simp [on,eq]⟩
    · exact ⟨0,by simp [on,eq]⟩
  · exact ⟨1,by norm_num [on]⟩

private theorem product_grid (c : CNF.Clause (Fin n)) (s : Finset (Fin n)) (a : Fin n→Bool) :
    ∃z : ℤ,(2:ℚ)^c.length*(c.map (fun l=>bitMass (rates s a l.1) (!l.2))).prod=(z:ℚ) := by
  induction c with
  | nil=>exact ⟨1,by simp⟩
  | cons l c ih=>
    obtain ⟨u,hu⟩ := doubled s a l
    obtain ⟨v,hv⟩ := ih
    refine ⟨u*v,?_⟩
    rw [Int.cast_mul,←hu,←hv]
    simp only [List.length_cons,pow_succ,List.map_cons,List.prod_cons]
    ring

theorem eighths (F : Formula n) (proper : ClauseLinearProbe.Proper F) (s : Finset (Fin n)) (a : Fin n→Bool) :
    ∃z : ℤ,8*observed F s a=(z:ℚ) := by
  induction F with
  | nil=>exact ⟨0,by simp [observed,mean]⟩
  | cons c cs ih=>
    obtain ⟨unique,len⟩ := proper c List.mem_cons_self
    obtain ⟨u,hu⟩ := product_grid c s a
    rw [←ClauseProductMean.clause_distinct _ _ unique,len] at hu
    norm_num at hu
    obtain ⟨v,hv⟩ := ih (fun d hd=>proper d (List.mem_cons_of_mem _ hd))
    refine ⟨u+v,?_⟩
    change 8*(clause c _+observed cs s a)=_
    rw [mul_add,hu,hv,Int.cast_add]

theorem separated_reading (F G : Formula n) (pf : ClauseLinearProbe.Proper F) (pg : ClauseLinearProbe.Proper G)
    (different : ∃x,violations F x≠violations G x) :
    ∃(s : Finset (Fin n)) (a : Fin n→Bool),s.card≤3 ∧ 1/8≤|observed F s a-observed G s a| := by
  by_contra! allClose
  obtain ⟨x,diff⟩ := different
  apply diff (observations_complete F G (fun c h=>(pf c h).2.le) (fun c h=>(pg c h).2.le) ?_ x)
  intro s a small
  have interval := abs_lt.mp (allClose s a small)
  obtain ⟨u,hu⟩ := eighths F pf s a
  obtain ⟨v,hv⟩ := eighths G pg s a
  have lo : (v:ℚ)-1<u := by linarith [interval.1]
  have hi : (u:ℚ)<v+1 := by linarith [interval.2]
  have li : v-1<u := by exact_mod_cast lo
  have ri : u<v+1 := by exact_mod_cast hi
  have eq : u=v := by omega
  rw [eq] at hu
  linarith

end PhysicalPnp.ClauseThermalPinTomography
