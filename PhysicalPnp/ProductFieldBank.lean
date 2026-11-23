import PhysicalPnp.SpectralUnitLower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A bank of preparable one-site marginals has a sharp information
requirement even for signed unit clauses. Strictly positive degree-zero
score covers at most two target words per setting. -/

namespace PhysicalPnp.ProductFieldBank

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Fields (n : ℕ) := Fin n → ℚ

def Valid (p : Fields n) := ∀ i, 0≤p i ∧ p i≤1
def loss (p : ℚ) (want : Bool) := if want then 1-p else p
def cost (p : Fields n) (w : Bits n) := ∑ i,loss (p i) (w i)
def hits (p : Fields n) (r : ℚ) := Finset.univ.filter (fun w : Bits n => cost p w<r)

private theorem nonneg {p : Fields n} (valid : Valid p) (i : Fin n) (b : Bool) : 0≤loss (p i) b := by
  cases b <;> simp [loss,(valid i).1,(valid i).2]

private theorem opposite (t : ℚ) {x y : Bool} (h : x≠y) : loss t x+loss t y=1 := by
  cases x <;> cases y <;> simp_all [loss]

private theorem one_difference (p : Fields n) (valid : Valid p) (a b : Bits n)
    (good : cost p a+cost p b<2) (i j : Fin n) (i_diff : a i≠b i) (j_diff : a j≠b j) : i=j := by
  by_contra h
  let f (k : Fin n) := loss (p k) (a k)+loss (p k) (b k)
  have bound : ∑ k ∈ {i,j}, f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      add_nonneg (nonneg valid k _) (nonneg valid k _)
  simp only [Finset.sum_pair h,f,opposite _ i_diff,opposite _ j_diff,Finset.sum_add_distrib] at bound
  unfold cost at good
  linarith

theorem at_most_two (p : Fields n) (valid : Valid p) : (hits p 1).card≤2 := by
  by_contra! big
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp big
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb hc
  obtain ⟨i,di⟩ := Function.ne_iff.mp ab
  obtain ⟨j,dj⟩ := Function.ne_iff.mp ac
  have restrict_ab (k : Fin n) (ne : k≠i) : a k=b k :=
    by_contra fun d => ne (one_difference p valid a b (by linarith) k i d di)
  have restrict_ac (k : Fin n) (ne : k≠j) : a k=c k :=
    by_contra fun d => ne (one_difference p valid a c (by linarith) k j d dj)
  by_cases same : i=j
  · subst j
    apply bc
    funext k
    by_cases eq : k=i
    · subst k
      cases h : a i <;> cases u : b i <;> cases v : c i <;> simp_all
    · exact (restrict_ab k eq).symm.trans (restrict_ac k eq)
  · have bci : b i≠c i := by rw [←restrict_ac i same]; exact Ne.symm di
    have bcj : b j≠c j := by rw [←restrict_ab j (Ne.symm same)]; exact dj
    exact same (one_difference p valid b c (by linarith) i j bci bcj)

theorem at_most_one (p : Fields n) (valid : Valid p) : (hits p (1/2)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb
  funext i
  by_contra d
  have bound := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun k => loss (p k) (a k)+loss (p k) (b k))
    (fun k _ => add_nonneg (nonneg valid k _) (nonneg valid k _)) (Finset.mem_univ i)
  change loss (p i) (a i)+loss (p i) (b i) ≤ ∑ k, (loss (p k) (a k)+loss (p k) (b k)) at bound
  rw [opposite _ d,Finset.sum_add_distrib] at bound
  unfold cost at ha hb
  linarith

def Covers [Fintype S] (bank : S → Fields n) (r : ℚ) := ∀ w : Bits n, ∃ s,cost (bank s) w<r

private theorem counting [Fintype S] (bank : S→Fields n) (r : ℚ) (t : ℕ) (covers : Covers bank r)
    (localBound : ∀ s,(hits (bank s) r).card≤t) : 2^n≤Fintype.card S*t := by
  classical
  have all : (Finset.univ : Finset (Bits n)) ⊆ Finset.univ.biUnion (fun s => hits (bank s) r) := by
    intro w _
    obtain ⟨s,h⟩ := covers w
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ s,by simp [hits,h]⟩
  have lim := (Finset.card_le_card all).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun s _ => localBound s)))
  simpa [Bits,Fintype.card_fun] using lim

theorem bank_size [Fintype S] (bank : S→Fields (n+1)) (valid : ∀s,Valid (bank s))
    (covers : Covers bank 1) : 2^n≤Fintype.card S := by
  have h := counting bank 1 2 covers (fun s=>at_most_two _ (valid s))
  rw [pow_succ] at h
  omega

theorem robust_bank_size [Fintype S] (bank : S→Fields n) (valid : ∀s,Valid (bank s))
    (covers : Covers bank (1/2)) : 2^n≤Fintype.card S := by
  simpa using counting bank (1/2) 1 covers (fun s=>at_most_one _ (valid s))

def error (n : ℕ) : ℚ := 1/(4*((n:ℚ)+1))
def setting (e : ℚ) (b : Bool) : ℚ := if b then 1-e else e
def individual (w : Bits n) : Fields n := fun i => setting (error n) (w i)
def pair (tail : Bits n) : Fields (n+1) := Fin.cons (1/2) (individual tail)

private theorem error_range (n : ℕ) : 0<error n ∧ error n<1 := by
  unfold error
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℚ) n]

theorem individual_valid (w : Bits n) : Valid (individual w) := by
  intro i
  have e := error_range n
  cases h : w i <;> simp [individual,setting,h] <;> constructor <;> linarith [e.1,e.2]

theorem pair_valid (w : Bits n) : Valid (pair w) := by
  intro i
  cases i using Fin.cases with
  | zero => norm_num [pair]
  | succ i => simpa [pair] using individual_valid w i

private theorem target_loss (e : ℚ) (b : Bool) : loss (setting e b) b=e := by cases b <;> simp [loss,setting]

private theorem small (n : ℕ) : (n:ℚ)*error n<1/2 := by
  rw [error,←mul_div_assoc,mul_one]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α:=ℚ) n]

theorem individual_score (w : Bits n) : cost (individual w) w<1/2 := by
  simpa [individual,cost,target_loss] using small n

theorem individual_covers (n : ℕ) : Covers (individual (n:=n)) (1/2) := fun w => ⟨w,individual_score w⟩

theorem pair_covers (n : ℕ) : Covers (pair (n:=n)) 1 := by
  intro w
  refine ⟨Fin.tail w,?_⟩
  rw [cost,Fin.sum_univ_succ]
  have first : loss (1/2) (w 0)=1/2 := by cases w 0 <;> norm_num [loss]
  have tail (i : Fin n) : loss (pair (Fin.tail w) i.succ) (w i.succ)=error n :=
    target_loss (error n) (w i.succ)
  simp only [tail,show pair (Fin.tail w) 0=1/2 from rfl,first,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith [small n]

theorem selector_bits (bank : Bits k → Fields (n+1)) (valid : ∀s,Valid (bank s))
    (covers : Covers bank 1) : n≤k := by
  have h : 2^n≤(2:ℕ)^k := by simpa [Bits,Fintype.card_fun] using bank_size bank valid covers
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp h

theorem robust_selector_bits (bank : Bits k → Fields n) (valid : ∀s,Valid (bank s))
    (covers : Covers bank (1/2)) : n≤k := by
  have h : 2^n≤(2:ℕ)^k := by simpa [Bits,Fintype.card_fun] using robust_bank_size bank valid covers
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp h

def budgets (n : ℕ) (r : ℚ) : Set ℕ := {k | ∃ bank : Bits k → Fields n,
  (∀ s,Valid (bank s)) ∧ Covers bank r}

/-- The least selector lengths are attained with finite rational fields. -/
theorem sharp (n : ℕ) : IsLeast (budgets (n+1) 1) n ∧ IsLeast (budgets n (1/2)) n := by
  constructor
  · refine ⟨⟨pair,pair_valid,pair_covers n⟩,?_⟩
    rintro k ⟨bank,valid,h⟩
    exact selector_bits bank valid h
  · refine ⟨⟨individual,individual_valid,individual_covers n⟩,?_⟩
    rintro k ⟨bank,valid,h⟩
    exact robust_selector_bits bank valid h

end PhysicalPnp.ProductFieldBank
