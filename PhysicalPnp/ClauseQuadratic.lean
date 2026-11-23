import PhysicalPnp.ClauseQuadraticFlow
import Mathlib.Data.Finset.Sort

/-! Recover the constant, singleton and pair coefficients of a CNF's violation
energy from public evaluations. All coefficients of larger supports vanish
on the quadratic promise. The independent sparse-table recognizer can see
cancellations across different clauses. -/
namespace PhysicalPnp.ClauseQuadratic

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Terms coeff table evaluate mono)
open ClauseQuadraticFlow (Item)
open private indicator eval_indicator from_coeff coeff_distinct from PhysicalPnp.ClauseEnergyPolynomial

def testEnergy (F : Formula n) (s : Finset (Fin n)) : ℤ :=
  EqualityChainCut.violations F (fun i => decide (i∈s))

private theorem energy_subsets (F : Formula n) (s : Finset (Fin n)) :
    testEnergy F s=∑ t∈s.powerset, coeff (table F) t :=
  (ClauseEnergyPolynomial.table_exact F (indicator s)).symm.trans (eval_indicator _ _)

private theorem singleton_power (i : Fin n) : ({i} : Finset (Fin n)).powerset = {∅,{i}} := by
  change (insert i (∅ : Finset (Fin n))).powerset=_
  ext t
  simp [Finset.powerset_insert]

private theorem at_empty (F : Formula n) : testEnergy F ∅=coeff (table F) ∅ := by
  rw [energy_subsets]; simp

private theorem at_single (F : Formula n) (i : Fin n) :
    testEnergy F {i}=coeff (table F) ∅+coeff (table F) {i} := by
  rw [energy_subsets,singleton_power,Finset.sum_insert (by simp [(Finset.singleton_ne_empty i).symm])]
  simp

private theorem at_pair (F : Formula n) (i j : Fin n) (ne : i≠j) :
    testEnergy F {i,j}=coeff (table F) ∅+coeff (table F) {i}+coeff (table F) {j}+coeff (table F) {i,j} := by
  have subsets : ({i,j} : Finset (Fin n)).powerset = {{i,j},{i},{j},∅} := by
    rw [Finset.powerset_insert,singleton_power]
    ext s
    simp [or_comm,or_left_comm,or_assoc]
  have pi : ({i,j} : Finset (Fin n)) ≠ {i} := by
    intro h
    have k := congrArg Finset.card h
    simp [ne] at k
  have pj : ({i,j} : Finset (Fin n)) ≠ {j} := by
    intro h
    have k := congrArg Finset.card h
    simp [ne] at k
  rw [energy_subsets,subsets,Finset.sum_insert (by simp [pi,pj]),
    Finset.sum_insert (by simp [ne]),Finset.sum_insert (by simp),Finset.sum_singleton]
  ring

/-- Each call uses at most four evaluations of the input formula. -/
def sample (F : Formula n) (s : Finset (Fin n)) : ℤ :=
  match s.sort (·≤·) with
  | [] => testEnergy F ∅
  | [i] => testEnergy F {i}-testEnergy F ∅
  | [i,j] => testEnergy F {i,j}-testEnergy F {i}-testEnergy F {j}+testEnergy F ∅
  | _ => 0

theorem sample_coeff (F : Formula n) (s : Finset (Fin n)) (small : s.card≤2) :
    sample F s=coeff (table F) s := by
  have eq := Finset.sort_toFinset (·≤·) s
  have len := Finset.length_sort (s:=s) (·≤·)
  have nd := Finset.sort_nodup (·≤·) s
  cases h : s.sort (·≤·) with
  | nil =>
    simp only [h,List.toFinset_nil] at eq
    rw [sample,h,at_empty,←eq]
  | cons i tail =>
    cases tail with
    | nil =>
      simp only [h,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] at eq
      simp only [sample,h]
      rw [at_single,at_empty,←eq]; ring
    | cons j tail =>
      cases tail with
      | nil =>
        simp only [h,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] at eq
        have ne : i≠j := by simpa [h] using nd
        simp only [sample,h]
        rw [at_pair F i j ne,at_single,at_single,at_empty,←eq]; ring
      | cons k tail => simp [h] at len; omega

def supports (n : ℕ) : List (Finset (Fin n)) :=
  (∅ :: (List.finRange n).flatMap (fun i => {i} :: (List.finRange n).map (fun j=>{i,j}))).dedup

private theorem mem_supports (s : Finset (Fin n)) : s∈supports n ↔ s.card≤2 := by
  simp only [supports,List.mem_dedup,List.mem_cons,List.mem_flatMap,List.mem_map,List.mem_finRange,
    true_and]
  constructor
  · rintro (rfl|⟨i,rfl|⟨j,rfl⟩⟩)
    · simp
    · simp
    · exact (Finset.card_insert_le ..).trans (by simp)
  · intro h
    rcases Nat.eq_zero_or_pos s.card with z|p
    · exact Or.inl (Finset.card_eq_zero.mp z)
    by_cases one : s.card=1
    · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
      exact Or.inr ⟨i,Or.inl eq⟩
    obtain ⟨i,j,_,eq⟩ := Finset.card_eq_two.mp (show s.card=2 by omega)
    exact Or.inr ⟨i,Or.inr ⟨j,eq.symm⟩⟩

def good (t : ClauseEnergyPolynomial.Term n) : Prop :=
  t.1.card≤2 ∧ (t.1.card=2 → t.2≤0)

instance (t : ClauseEnergyPolynomial.Term n) : Decidable (good t) := by unfold good; infer_instance

/-- This optional complete class test uses the fully collected sparse expansion. -/
def recognize (F : Formula n) := (table F).all (fun t => decide (good t))

/-- Semantic promise, phrased as existence of any multilinear representation
with unrestricted integer unary terms and nonpositive quadratic terms. -/
def IsSubmodularQuadratic (F : Formula n) : Prop :=
  ∃ p : Terms n, (∀t∈p,good t) ∧ ∀ x, evaluate x p=(EqualityChainCut.violations F x : ℤ)

private theorem coeff_good (p : Terms n) (h : ∀t∈p,good t) (s : Finset (Fin n)) :
    (2<s.card → coeff p s=0) ∧ (s.card=2 → coeff p s≤0) := by
  induction p with
  | nil => simp [coeff]
  | cons t p ih =>
    have ht := h t List.mem_cons_self
    obtain ⟨hz,hn⟩ := ih (fun u m=>h u (List.mem_cons_of_mem _ m))
    by_cases eq : t.1=s
    · rcases t with ⟨u,c⟩
      change u=s at eq
      subst u
      simp only [good] at ht
      simp only [coeff,if_pos rfl]
      exact ⟨fun b=>by omega,fun b=>add_nonpos (ht.2 b) (hn b)⟩
    · simpa [coeff,eq] using And.intro hz hn

theorem recognize_iff (F : Formula n) : recognize F=true ↔ IsSubmodularQuadratic F := by
  constructor
  · intro h
    exact ⟨table F,fun t m => of_decide_eq_true (List.all_eq_true.mp h t m),
      ClauseEnergyPolynomial.table_exact F⟩
  · rintro ⟨p,ok,eq⟩
    apply List.all_eq_true.mpr
    rintro ⟨s,c⟩ mem
    apply decide_eq_true
    have same (x : Fin n→Bool) : evaluate x (ClauseEnergyPolynomial.raw F)=evaluate x p :=
      (ClauseEnergyPolynomial.raw_exact F x).trans (eq x).symm
    have co := ClauseEnergyPolynomial.coefficients_unique _ _ same s
    obtain ⟨val,nz⟩ := (ClauseEnergyPolynomial.nonzero_coeff F s c).mp mem
    obtain ⟨high,neg⟩ := coeff_good p ok s
    change s.card≤2 ∧ (s.card=2 → c≤0)
    exact ⟨by by_contra! big; exact nz (val.symm.trans (co.trans (high big))),
      fun two => by rw [←val,co]; exact neg two⟩

def lower (s : Finset (Fin n)) (c : ℤ) : Item n :=
  match s.sort (·≤·) with
  | [] => .constant c
  | [i] => .unary i c
  | [i,j] => .pair i j (-c).toNat
  | _ => .constant 0

private theorem lower_value (s : Finset (Fin n)) (c : ℤ) (ok : good (s,c))
    (x : Fin n→Bool) : ClauseQuadraticFlow.term x (lower s c)=c*mono s x := by
  obtain ⟨small,neg⟩ := ok
  have eq := Finset.sort_toFinset (·≤·) s
  have len := Finset.length_sort (s:=s) (·≤·)
  cases h : s.sort (·≤·) with
  | nil =>
    simp only [h,List.toFinset_nil] at eq
    rw [lower,h,←eq]; simp [ClauseQuadraticFlow.term,mono]
  | cons i l =>
    cases l with
    | nil =>
      simp only [h,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] at eq
      rw [lower,h,←eq]; simp [ClauseQuadraticFlow.term,mono,ClauseEnergyPolynomial.bit]
    | cons j l =>
      cases l with
      | nil =>
        have nonpos : c≤0 := neg (by simpa [h] using len.symm)
        simp only [h,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] at eq
        rw [lower,h,←eq]
        cases hi : x i <;> cases hj : x j <;>
          simp [ClauseQuadraticFlow.term,mono,ClauseEnergyPolynomial.bit,hi,hj,Int.toNat_of_nonneg (neg_nonneg.mpr nonpos)]
      | cons k l => simp [h] at len; change s.card≤2 at small; omega

/-- Optimizer input. It reads the original clauses on low-weight assignments
and does not run the optional full-expansion recognizer. -/
def items (F : Formula n) := (supports n).map (fun s=>lower s (sample F s))
def minimum (F : Formula n) := ClauseQuadraticFlow.minimum (items F)

theorem value_eq (F : Formula n) (prom : IsSubmodularQuadratic F) (x : Fin n→Bool) :
    ClauseQuadraticFlow.value (items F) x=(EqualityChainCut.violations F x : ℤ) := by
  have goodtable : ∀t∈table F,good t := fun t m =>
    of_decide_eq_true (List.all_eq_true.mp ((recognize_iff F).mpr prom) t m)
  let ts := (supports n).map (fun s=>(s,sample F s))
  have exactC (s : Finset (Fin n)) : coeff ts s=coeff (table F) s := by
    rw [show coeff ts s=_ from coeff_distinct _ _ (List.nodup_dedup _) s]
    change (if s∈supports n then sample F s else 0)=_
    by_cases m : s∈supports n
    · rw [if_pos m,sample_coeff _ _ ((mem_supports _).mp m)]
    · rw [if_neg m]
      exact ((coeff_good _ goodtable s).1 (by simpa [mem_supports] using m)).symm
  have element (s : Finset (Fin n)) (m : s∈supports n) : good (s,sample F s) := by
    have sm := (mem_supports s).mp m
    exact ⟨sm,fun two=>by rw [sample_coeff F s sm]; exact (coeff_good _ goodtable s).2 two⟩
  have lifted (l : List (Finset (Fin n))) (h : ∀s∈l,good (s,sample F s)) :
      ClauseQuadraticFlow.value (l.map (fun s=>lower s (sample F s))) x =
        evaluate x (l.map (fun s=>(s,sample F s))) := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      change _+_=_+_
      exact congrArg₂ (·+·) (lower_value _ _ (h t List.mem_cons_self) x)
        (ih (fun u m=>h u (List.mem_cons_of_mem _ m)))
  exact (lifted _ element).trans ((from_coeff _ _ exactC x).trans (ClauseEnergyPolynomial.table_exact F x))

theorem optimal (F : Formula n) (h : IsSubmodularQuadratic F) (x : Fin n→Bool) :
    EqualityChainCut.violations F (minimum F)≤EqualityChainCut.violations F x := by
  apply Int.ofNat_le.mp
  rw [←value_eq _ h,←value_eq _ h]
  exact ClauseQuadraticFlow.optimal _ _

end PhysicalPnp.ClauseQuadratic
