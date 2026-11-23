import PhysicalPnp.IsingCovariance
import PhysicalPnp.IsingPatchMarginals
import PhysicalPnp.QuadraticPhase

/-! Integer-charge inequalities for binary spin moments. An odd total charge gives a unit
lower bound on the squared signed charge. This is the parity case of the cut-polytope gap
inequalities of [Laurent and Poljak](https://doi.org/10.1006/eujc.1996.0020). -/
namespace PhysicalPnp.IsingParityWitness

open QuadraticPhase (sign Meter)

/-- A common spin flip changes the sign of its integer charge. -/
def signed [Fintype I] (c : I → ℤ) (x : I → Bool) : ℤ := ∑ i, c i * sign (x i)

theorem signed_identity [Fintype I] (c : I → ℤ) (x : I → Bool) :
    signed c x = (∑ i, c i) - 2 * ∑ i, if x i then c i else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [sign,h]; ring

theorem same_parity [Fintype I] (c : I → ℤ) (x : I → Bool) :
    signed c x % 2 = (∑ i, c i) % 2 := by rw [signed_identity]; omega

private theorem unit_square {a : ℤ} (h : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne h with ha | ha
  · have : a ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0≤ -a-1 by omega) (show 0≤ -a+1 by omega)]
  · have : 1 ≤ a := by omega
    nlinarith [mul_nonneg (show 0≤a-1 by omega) (show 0≤a+1 by omega)]

theorem odd_square [Fintype I] (c : I → ℤ) (x : I → Bool) (h : Odd (∑ i, c i)) :
    1 ≤ (signed c x)^2 := by
  apply unit_square
  have parity := (same_parity c x).trans (Int.odd_iff.mp h)
  omega

/-- Linear functional of the supplied second-moment table. For fixed charges each table
entry appears once with integer coefficient cᵢcⱼ. -/
def form {R : Type*} [CommRing R] [Fintype I] (c : I → ℤ) (M : I → I → R) : R :=
  ∑ i, ∑ j, (c i : R)*M i j*(c j : R)

/-- The finite sample space may include arbitrary hidden variables. -/
def moment {R : Type*} [CommRing R] [Fintype S]
    (p : S → R) (obs : S → I → Bool) (i j : I) : R :=
  ∑ s, p s * (sign (obs s i) : R) * (sign (obs s j) : R)

theorem expectation {R : Type*} [CommRing R] [Fintype S] [Fintype I]
    (p : S → R) (obs : S → I → Bool) (c : I → ℤ) :
    form c (moment p obs) = ∑ s, p s * ((signed c (obs s) : ℤ) : R)^2 := by
  let term (i j : I) (s : S) := (c i : R)*(p s*(sign (obs s i):R)*(sign (obs s j):R))*(c j:R)
  have expand (s : S) : (∑ i,∑ j,term i j s) = p s*((signed c (obs s) : ℤ):R)^2 := by
    simp only [signed,Int.cast_sum,Int.cast_mul,sq,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [term]
    ring
  calc form c (moment p obs) = ∑ i,∑ j,∑ s,term i j s := by
         simp only [form,moment,term,Finset.mul_sum,Finset.sum_mul]
       _ = ∑ i,∑ s,∑ j,term i j s := by
         apply Finset.sum_congr rfl
         intro i _
         rw [Finset.sum_comm]
       _ = ∑ s,∑ i,∑ j,term i j s := Finset.sum_comm
       _ = _ := Finset.sum_congr rfl (fun s _ => expand s)

theorem valid [Fintype S] [Fintype I] (p : S → ℝ) (obs : S → I → Bool) (c : I → ℤ)
    (pos : ∀ s,0 ≤ p s) (norm : ∑ s,p s=1) (odd : Odd (∑ i,c i)) :
    1 ≤ form c (moment p obs) := by
  rw [expectation,← norm]
  apply Finset.sum_le_sum
  intro s _
  have h : (1:ℝ) ≤ ((signed c (obs s):ℤ):ℝ)^2 := by exact_mod_cast odd_square c (obs s) odd
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (pos s)

private theorem odd_ones (m : ℕ) : Odd (∑ _ : Fin (2*m+1), (1:ℤ)) := by
  refine ⟨m,?_⟩
  simp

theorem clique_value {m : ℕ} (hm : 0<m) :
    form (fun _ => (1:ℤ)) (IsingCovariance.covariance m) = 0 := by
  simpa [form] using IsingCovariance.zero_total_variance hm

/-- A selection can be any collection of measured spins of the same physical state. -/
theorem representatives [Fintype S] (m : ℕ) (p : S → ℝ) (read : S → V → Bool)
    (pick : Fin (2*m+1) → V) (pos : ∀ s,0 ≤ p s) (norm : ∑ s,p s=1) :
    1 ≤ ∑ i,∑ j,moment p read (pick i) (pick j) := by
  simpa [form,moment] using valid p (fun s i => read s (pick i)) (fun _ => 1) pos norm (odd_ones m)

theorem excludes_copies {m : ℕ} (hm : 0<m) [Fintype S] (p : S → ℝ) (read : S → V → Bool)
    (pick : Fin (2*m+1) → V) (pos : ∀ s,0 ≤ p s) (norm : ∑ s,p s=1)
    (copy : ∀ i j,moment p read (pick i) (pick j)=IsingCovariance.covariance m i j) : False := by
  have h := representatives m p read pick pos norm
  simp only [copy, IsingCovariance.zero_total_variance hm] at h
  linarith

/-- A right inverse picks one site per logical label in a copied covariance table. -/
theorem copied_score {m : ℕ} (hm : 0<m) (label : V → Fin (2*m+1)) (pick : Fin (2*m+1) → V)
    (section_ : Function.RightInverse pick label) :
    (∑ i,∑ j,IsingCovariance.covariance m (label (pick i)) (label (pick j)))=0 := by
  have h (i) : label (pick i)=i := section_ i
  simp only [h]
  exact IsingCovariance.zero_total_variance hm


/-- If two charges differ, the nontrivial cut at one of their levels supplies
at least 2(N−1) units to the ordered squared-difference sum. -/
theorem nonconstant_passes {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℤ)
    {a b : Fin (2*m+1)} (different : c a ≠ c b) : 1 ≤ form c (IsingCovariance.covariance m) := by
  let lo (i : Fin (2*m+1)) : ℝ := if c i=c a then 1 else 0
  let hi (i : Fin (2*m+1)) : ℝ := if c i=c a then 0 else 1
  have lo_pos (i) : 0 ≤ lo i := by dsimp [lo]; split <;> norm_num
  have hi_pos (i) : 0 ≤ hi i := by dsimp [hi]; split <;> norm_num
  have lo_one : 1 ≤ ∑ i,lo i := by
    simpa [lo] using Finset.single_le_sum (f := lo) (fun i _ => lo_pos i) (Finset.mem_univ a)
  have hi_one : 1 ≤ ∑ i,hi i := by
    simpa [hi,different.symm] using Finset.single_le_sum (f := hi) (fun i _ => hi_pos i) (Finset.mem_univ b)
  have add : (∑ i,lo i)+(∑ i,hi i)=2*(m:ℝ)+1 := by
    rw [← Finset.sum_add_distrib]
    have each (i) : lo i+hi i=1 := by dsimp [lo,hi]; split <;> norm_num
    simp [each]
  have product : 2*(m:ℝ) ≤ (∑ i,lo i)*(∑ i,hi i) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo_one) (sub_nonneg.mpr hi_one)]
  have gap (i j) (h : c i≠c j) : (1:ℝ) ≤ ((c i:ℝ)-(c j:ℝ))^2 := by
    exact_mod_cast unit_square (sub_ne_zero.mpr h)
  have crossing (i j) : lo i*hi j + hi i*lo j ≤ ((c i:ℝ)-(c j:ℝ))^2 := by
    by_cases ei : c i=c a <;> by_cases ej : c j=c a <;> simp [lo,hi,ei,ej]
    · simpa [ei] using gap i j (by omega)
    · simpa [ej] using gap i j (by omega)
    · exact sq_nonneg _
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => crossing i j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at total
  have identity := IsingCovariance.covariance_identity hm (fun i => (c i:ℝ))
  change 4*(m:ℝ)*form c (IsingCovariance.covariance m) = _ at identity
  have pos : 0 < (4*(m:ℝ)) := by positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one, identity]
  nlinarith only [product,total]

theorem constant_value {m : ℕ} (hm : 0<m) (k : ℤ) :
    form (fun _ => k) (IsingCovariance.covariance m)=0 := by
  have id := IsingCovariance.covariance_identity hm (fun _ => (k:ℝ))
  simp only [sub_self,zero_pow (by decide : 2≠0), Finset.sum_const_zero] at id
  exact (mul_eq_zero.mp id).resolve_left (by positivity)

/-- On this PSD table the only integer-charge direction with score below one is constant. -/
theorem clique_below_iff {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℤ) :
    form c (IsingCovariance.covariance m)<1 ↔ ∃ k, ∀ i,c i=k := by
  constructor
  · intro h
    refine ⟨c 0,fun i => ?_⟩
    by_contra different
    exact (not_le_of_gt h) (nonconstant_passes hm c different)
  · rintro ⟨k,h⟩
    have eq : c=fun _ => k := funext h
    rw [eq,constant_value hm]; norm_num

theorem full_support {m : ℕ} (hm : 0<m) (c : Fin (2*m+1) → ℤ) (odd : Odd (∑ i,c i))
    (bad : form c (IsingCovariance.covariance m)<1) : ∀ i,c i≠0 := by
  obtain ⟨k,h⟩ := (clique_below_iff hm c).1 bad
  intro i zero
  have hk : k=0 := (h i).symm.trans zero
  have allzero (j) : c j=0 := (h j).trans hk
  simp [allzero] at odd


/-- A physical cell common to every choice of cable lengths. -/
def patchSite (len : IsingPatchNetwork.Cable N → ℕ) (i : Fin N) : IsingPatchNetwork.Spin len :=
  .inl (i,0,0)

theorem patch_section (len : IsingPatchNetwork.Cable N → ℕ) :
    Function.RightInverse (patchSite len) (IsingPatchMarginals.label len) := fun _ => rfl

theorem patch_score {m : ℕ} (hm : 0<m) (len : IsingPatchNetwork.Cable (2*m+1) → ℕ) :
    (∑ i,∑ j, IsingCovariance.covariance m (IsingPatchMarginals.label len (patchSite len i))
      (IsingPatchMarginals.label len (patchSite len j)))=0 :=
  copied_score hm _ _ (patch_section len)

/-- For any sampling law on the entire patch network, the same physical readout is at least one. -/
theorem patch_valid (m : ℕ) (len : IsingPatchNetwork.Cable (2*m+1) → ℕ)
    (p : IsingPatchNetwork.Field len → ℝ) (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) :
    1 ≤ ∑ i,∑ j,moment p IsingPatchMarginals.read (patchSite len i) (patchSite len j) :=
  representatives m p IsingPatchMarginals.read (patchSite len) pos norm

/-- An explicit exact table format with one positive common denominator. -/
structure RationalTable (n : ℕ) where
  denominator : ℕ
  numerators : Vector (Vector ℤ n) n

def RationalTable.entry (T : RationalTable n) (i j : Fin n) : ℤ := T.numerators[i.val][j.val]

noncomputable def RationalTable.real (T : RationalTable n) (i j : Fin n) : ℝ :=
  (T.entry i j : ℝ)/(T.denominator:ℝ)

private def accumulate (f : α → Meter ℤ) : List α → Meter ℤ
  | [] => ⟨0,1⟩
  | x::xs =>
    let v := f x
    let tail := accumulate f xs
    ⟨v.value+tail.value,v.work+tail.work+2⟩

private theorem acc_value (f : α → Meter ℤ) (xs : List α) :
    (accumulate f xs).value = (xs.map (fun x => (f x).value)).sum := by
  induction xs <;> simp [accumulate, *]

private theorem acc_work (f : α → Meter ℤ) (xs : List α) (w : ℕ) (h : ∀ x,(f x).work=w) :
    (accumulate f xs).work=1+xs.length*(w+2) := by
  induction xs with
  | nil => simp [accumulate]
  | cons x xs ih => simp [accumulate,h,ih]; ring

/-- The list is constructed once and shared by both loops. Row pointers and indexed
integer values are single reads. Multiplication, addition, comparison, parity, and loop
steps are word operations. The meter charges two operations per enumeration entry. -/
def score (c : Vector ℤ n) (T : RationalTable n) (rows cols : List (Fin n)) : Meter ℤ :=
  accumulate (fun i =>
    let ci := c[i.val]
    let row := T.numerators[i.val]
    let sub := accumulate (fun j => ⟨ci*row[j.val]*c[j.val],4⟩) cols
    ⟨sub.value,sub.work+2⟩) rows

theorem score_value (c : Vector ℤ n) (T : RationalTable n) :
    (score c T (List.finRange n) (List.finRange n)).value = form (fun i => c[i.val]) T.entry := by
  simp only [score,acc_value,← Fin.sum_univ_def,form,RationalTable.entry,Int.cast_id]

theorem score_work (c : Vector ℤ n) (T : RationalTable n) (rows cols : List (Fin n)) :
    (score c T rows cols).work=1+rows.length*(5+6*cols.length) := by
  unfold score
  apply (acc_work _ _ (3+6*cols.length) ?_).trans
  · ring
  · intro i
    dsimp
    rw [acc_work _ _ 4 (fun _ => rfl)]
    ring

/-- A true return value certifies failure of one necessary global law. Both charges and all
table entries are supplied. Finding a witness for an arbitrary table is a separate problem. -/
def reject (c : Vector ℤ n) (T : RationalTable n) : Meter Bool :=
  let ids := List.finRange n
  let total := accumulate (fun i => ⟨c[i.val],1⟩) ids
  let q := score c T ids ids
  ⟨decide (0<T.denominator ∧ total.value%2=1 ∧ q.value<(T.denominator:ℤ)),total.work+q.work+2*n+7⟩

theorem reject_work (c : Vector ℤ n) (T : RationalTable n) :
    (reject c T).work=9+10*n+6*n^2 := by
  simp only [reject,acc_work (fun i : Fin n => (⟨c[i.val],1⟩ : Meter ℤ)) (List.finRange n) 1 (fun _ => rfl),score_work,List.length_finRange]
  ring

private theorem real_form (c : Vector ℤ n) (T : RationalTable n) :
    form (fun i => c[i.val]) T.real = ((form (fun i => c[i.val]) T.entry : ℤ) : ℝ) / T.denominator := by
  simp only [form,RationalTable.real,Int.cast_sum,Int.cast_mul,Int.cast_id,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem reject_iff (c : Vector ℤ n) (T : RationalTable n) :
    (reject c T).value=true ↔
      0<T.denominator ∧ Odd (∑ i : Fin n,c[i.val]) ∧ form (fun i => c[i.val]) T.real<1 := by
  simp only [reject,decide_eq_true_eq,acc_value,← Fin.sum_univ_def,Int.odd_iff,score_value]
  refine and_congr_right fun hd => and_congr_right fun _ => ?_
  rw [real_form, div_lt_iff₀ (show 0<(T.denominator:ℝ) by exact_mod_cast hd),one_mul]
  exact_mod_cast Iff.rfl

theorem reject_sound [Fintype S] (c : Vector ℤ n) (T : RationalTable n) (p : S → ℝ)
    (obs : S → Fin n → Bool) (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) (bad : (reject c T).value=true)
    (law : ∀ i j,T.real i j=moment p obs i j) : False := by
  obtain ⟨_,odd,low⟩ := (reject_iff c T).1 bad
  have eq : T.real=moment p obs := funext fun i => funext (law i)
  rw [eq] at low
  exact (not_lt_of_ge (valid p obs _ pos norm odd)) low

private theorem acc_abs (f : α → Meter ℤ) (xs : List α) (B : ℤ) (h : ∀ x, |(f x).value|≤B) :
    |(accumulate f xs).value| ≤ xs.length*B := by
  induction xs with
  | nil => simp [accumulate]
  | cons a xs ih =>
    calc _ ≤ |(f a).value|+|(accumulate f xs).value| := abs_add_le _ _
         _ ≤ B+xs.length*B := add_le_add (h a) ih
         _ = _ := by simp; ring

/-- Covers every row or column suffix visited by the scan. With n rows, n columns and
b-bit inputs its arithmetic uses O(b+log(n+1)) bits per intermediate integer. -/
theorem score_abs (c : Vector ℤ n) (T : RationalTable n) (rows cols : List (Fin n)) (B M : ℤ)
    (b0 : 0≤B) (m0 : 0≤M) (charges : ∀ i : Fin n, |c[i.val]|≤B) (entries : ∀ i j, |T.entry i j|≤M) :
    |(score c T rows cols).value| ≤ rows.length*(cols.length*(B*M*B)) := by
  apply acc_abs
  intro i
  apply acc_abs
  intro j
  change |c[i.val]*T.entry i j*c[j.val]| ≤ B*M*B
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (charges i) (entries i j) (abs_nonneg _) b0)
    (charges j) (abs_nonneg _) (mul_nonneg b0 m0)

def cliqueTable (m : ℕ) : RationalTable (2*m+1) :=
  ⟨2*m,Vector.ofFn (fun i => Vector.ofFn (fun j => if i=j then 2*(m:ℤ) else -1))⟩

theorem clique_representation {m : ℕ} (hm : 0<m) : (cliqueTable m).real=IsingCovariance.covariance m := by
  funext i j
  by_cases h : i=j
  · simp [RationalTable.real,RationalTable.entry,cliqueTable,IsingCovariance.covariance,h,hm.ne']
  · simp [RationalTable.real,RationalTable.entry,cliqueTable,IsingCovariance.covariance,h,IsingCovariance.pair_moment hm]

theorem rejects_clique {m : ℕ} (hm : 0<m) :
    (reject (Vector.replicate _ 1) (cliqueTable m)).value=true := by
  rw [reject_iff,clique_representation hm]
  simp only [Vector.getElem_replicate]
  exact ⟨by change 0<2*m; omega,odd_ones m,by rw [clique_value hm]; norm_num⟩

example : (reject (Vector.replicate 5 1) (cliqueTable 2)).value=true := by decide
example : (reject (Vector.replicate 5 1) (cliqueTable 2)).work=209 := by decide


theorem moment_diag [Fintype S] (p : S → ℝ) (obs : S → I → Bool) (norm : ∑ s,p s=1) (i : I) :
    moment p obs i i=1 := by
  rw [moment,← norm]
  apply Finset.sum_congr rfl
  intro s _
  cases h : obs s i <;> simp [sign,h]

/-- If every off-diagonal entry of a true moment table is at most ε above the pseudo-value,
the necessary total unit gap must fit into the N(N−1) measured entries. -/
theorem error_floor {m : ℕ} (hm : 0<m) [Fintype S] (p : S → ℝ) (obs : S → Fin (2*m+1) → Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) (ε : ℝ)
    (errors : ∀ i j,i≠j → moment p obs i j-IsingCovariance.covariance m i j≤ε) :
    1 ≤ ((2*(m:ℝ)+1)*(2*m))*ε := by
  have bound (i j) : moment p obs i j-IsingCovariance.covariance m i j ≤
      ε-(if i=j then ε else 0) := by
    by_cases h : i=j
    · subst j; simp [moment_diag p obs norm,IsingCovariance.covariance]
    · simpa [h] using errors i j h
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,IsingCovariance.zero_total_variance hm,sub_zero] at sum
  have lo := representatives m p obs id pos norm
  simp only [id_eq] at lo
  push_cast at sum
  exact lo.trans (sum.trans_eq (by ring))

theorem some_pair {m : ℕ} (hm : 0<m) [Fintype S] (p : S → ℝ) (obs : S → Fin (2*m+1) → Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) :
    ∃ i j,i≠j ∧ 1/((2*(m:ℝ)+1)*(2*m)) ≤ moment p obs i j-IsingCovariance.covariance m i j := by
  let off := (Finset.univ : Finset (Fin (2*m+1))).offDiag
  let err (q : Fin (2*m+1) × Fin (2*m+1)) := moment p obs q.1 q.2-IsingCovariance.covariance m q.1 q.2
  let u : Fin (2*m+1) := ⟨1,by omega⟩
  have ne : (0 : Fin (2*m+1))≠u := by intro h; exact (by decide : (0:ℕ)≠1) (congrArg Fin.val h)
  obtain ⟨⟨i,j⟩,inside,largest⟩ := Finset.exists_max_image off err ⟨(0,u),Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,ne⟩⟩
  refine ⟨i,j,(Finset.mem_offDiag.mp inside).2.2,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact error_floor hm p obs pos norm _ (fun a b h => largest (a,b)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩))

end PhysicalPnp.IsingParityWitness
