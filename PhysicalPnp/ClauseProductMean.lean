import PhysicalPnp.ClauseViolationMoments
import PhysicalPnp.EqualityChainCut

/-! The expected number of false clauses under independent site biases. The
executable expression visits only the distinct names in each raw clause. -/
namespace PhysicalPnp.ClauseProductMean

open LocalReferenceSpin (Formula)
open Std.Sat

def bitMass (r : ℚ) (b : Bool) : ℚ := if b then r else 1-r

def mass (p : Fin n → ℚ) (a : Fin n → Bool) : ℚ := ∏ i, bitMass (p i) (a i)

def Bounds (p : Fin n → ℚ) : Prop := ∀ i, 0≤p i ∧ p i≤1

theorem mass_sum (p : Fin n → ℚ) : (∑ a, mass p a)=1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i b => bitMass (p i) b)]
  simp [Fintype.sum_bool,bitMass]

theorem mass_nonneg (p : Fin n → ℚ) (h : Bounds p) (a : Fin n → Bool) : 0≤mass p a := by
  apply Finset.prod_nonneg
  intro i _
  cases b : a i
  · exact sub_nonneg.mpr (h i).2
  · exact (h i).1

def allowed (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) (i : Fin n) (b : Bool) : ℚ :=
  if (i,b)∈c then 0 else bitMass (p i) b

def slot (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) (i : Fin n) :=
  allowed c p i true + allowed c p i false

/-- The site's factor is zero when both polarities are present. Repeated
literals give the same membership test as one copy. -/
def clause (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) : ℚ :=
  ∏ i ∈ ClauseViolationMoments.names c, slot c p i

def mean (F : Formula n) (p : Fin n → ℚ) : ℚ := (F.map (fun c=>clause c p)).sum

private theorem sat_iff (c : CNF.Clause (Fin n)) (a : Fin n → Bool) :
    c.eval a=true ↔ ∃ i, (i,a i)∈c := by
  rw [CNF.Clause.eval,List.any_eq_true]
  constructor
  · rintro ⟨⟨i,b⟩,hit,ok⟩
    have e : a i=b := beq_iff_eq.mp ok
    exact ⟨i,by rwa [e]⟩
  · rintro ⟨i,hit⟩
    exact ⟨(i,a i),hit,by simp⟩

private theorem assigned (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) (a : Fin n → Bool) :
    (∏ i, allowed c p i (a i)) = mass p a*(if c.eval a then 0 else 1) := by
  cases ok : c.eval a with
  | false =>
    have absent (i : Fin n) : (i,a i)∉c := fun h =>
      Bool.noConfusion (ok.symm.trans ((sat_iff ..).mpr ⟨i,h⟩))
    simp [allowed,absent,mass]
  | true =>
    obtain ⟨i,hit⟩ := (sat_iff ..).mp ok
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show allowed c p i (a i)=0 by simp [allowed,hit])]
    simp

private theorem unmentioned (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) {i : Fin n}
    (missing : i ∉ ClauseViolationMoments.names c) : slot c p i=1 := by
  have no (b : Bool) : (i,b)∉c := fun h => missing (ClauseViolationMoments.mem_names.mpr ⟨(i,b),h,rfl⟩)
  simp [slot,allowed,no,bitMass]

theorem clause_eq (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) :
    clause c p = ∑ a, mass p a*(if c.eval a then (0 : ℚ) else 1) := by
  calc
    _ = ∏ i, slot c p i := Finset.prod_subset (Finset.subset_univ _) (fun _ _ h => unmentioned c p h)
    _ = ∏ i, ∑ b, allowed c p i b := by simp [slot,Fintype.sum_bool]
    _ = ∑ a, ∏ i, allowed c p i (a i) := Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl (fun a _=>assigned c p a)

theorem clause_distinct (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) (h : (c.map Prod.fst).Nodup) :
    clause c p = (c.map (fun l=>bitMass (p l.1) (!l.2))).prod := by
  unfold clause ClauseViolationMoments.names
  rw [List.prod_toFinset _ h,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i,b⟩ hit
  have no : (i,!b)∉c := by
    intro clash
    have eq := congrArg Prod.snd (List.inj_on_of_nodup_map h clash hit rfl)
    cases b <;> contradiction
  cases b <;> simp_all [Function.comp_def,slot,allowed]

theorem unit (p : Fin n → ℚ) (i : Fin n) (b : Bool) :
    clause [(i,b)] p = bitMass (p i) (!b) := by rw [clause_distinct _ _ (by simp)]; simp

theorem pair (p : Fin n → ℚ) (i j : Fin n) (b d : Bool) (ne : i≠j) :
    clause [(i,b),(j,d)] p = bitMass (p i) (!b) * bitMass (p j) (!d) := by
  rw [clause_distinct _ _ (by simp [ne])]
  simp

@[simp] theorem empty_clause (p : Fin n → ℚ) : clause [] p=1 := rfl

theorem tautology (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) (i : Fin n)
    (yes : (i,true)∈c) (no : (i,false)∈c) : clause c p=0 :=
  Finset.prod_eq_zero (ClauseViolationMoments.mem_names.mpr ⟨(i,true),yes,rfl⟩)
    (show slot c p i=0 by simp [slot,allowed,yes,no])

theorem clause_dedup (c : CNF.Clause (Fin n)) (p : Fin n → ℚ) : clause c.dedup p=clause c p := by
  rw [clause_eq,clause_eq]
  apply Finset.sum_congr rfl
  intro a _
  have h : CNF.Clause.eval a c.dedup = c.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp [sat_iff]
  rw [h]

theorem mean_eq (F : Formula n) (p : Fin n → ℚ) :
    mean F p = ∑ a, mass p a * (EqualityChainCut.violations F a : ℚ) := by
  induction F with
  | nil => simp [mean,EqualityChainCut.violations]
  | cons c F ih =>
    change clause c p+mean F p=_
    rw [clause_eq,ih,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases ok : c.eval a <;> simp [EqualityChainCut.violations,ok,mul_add,add_comm]

theorem mass_affine (p : Fin n → ℚ) (i : Fin n) (a : Fin n → Bool) :
    mass p a = (1-p i)*mass (Function.update p i 0) a + p i*mass (Function.update p i 1) a := by
  let rest := ∏ j ∈ Finset.univ.erase i, bitMass (p j) (a j)
  have part (v : ℚ) : mass (Function.update p i v) a = bitMass v (a i)*rest := by
    rw [mass,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have here : mass p a = bitMass (p i) (a i)*rest := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [part,part,here]
  cases a i <;> simp [bitMass]

theorem mean_affine (F : Formula n) (p : Fin n → ℚ) (i : Fin n) :
    mean F p = (1-p i)*mean F (Function.update p i 0) + p i*mean F (Function.update p i 1) := by
  simp only [mean_eq,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [mass_affine p i a]
  ring

end PhysicalPnp.ClauseProductMean
