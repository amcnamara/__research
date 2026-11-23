import PhysicalPnp.GibbsSingleSpin

/-! Occupancy of disjoint site blocks under independent random-scan draws.
The product estimate uses one fact about each draw: it can change at most one
of two functions depending on disjoint parts of the visited set. -/
namespace PhysicalPnp.ScanOccupancy

open GibbsSingleSpin (Law)
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V]

def draw (law : Law V) (f : Finset V → ℝ) (U : Finset V) := ∑ i,law.p i * f (insert i U)
def many (law : Law V) : ℕ → (Finset V → ℝ) → Finset V → ℝ
  | 0,f => f
  | t+1,f => draw law (many law t f)

def Depends (S : Finset V) (f : Finset V → ℝ) := ∀ i∉S,∀ U,f (insert i U)=f U

theorem draw_const (law : Law V) (a : ℝ) (U : Finset V) : draw law (fun _ => a) U=a := by
  simp only [draw,← Finset.sum_mul,law.total,one_mul]

@[simp] theorem many_const (law : Law V) (t : ℕ) (a : ℝ) (U : Finset V) : many law t (fun _ => a) U=a := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih => simp only [many,funext ih,draw_const]

theorem draw_mono (law : Law V) {f g : Finset V → ℝ} (le : ∀ U,f U≤g U) (U : Finset V) :
    draw law f U≤draw law g U := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le _) (law.nonneg i))

theorem many_mono (law : Law V) (t : ℕ) {f g : Finset V → ℝ} (le : ∀ U,f U≤g U) (U : Finset V) :
    many law t f U≤many law t g U := by
  induction t generalizing U with
  | zero => exact le U
  | succ t ih => exact draw_mono law ih U

theorem many_nonneg (law : Law V) (t : ℕ) {f : Finset V → ℝ} (pos : ∀ U,0≤f U) (U : Finset V) :
    0≤many law t f U := by simpa only [many_const] using many_mono law t (f:=fun _ => 0) pos U

theorem many_add_time (law : Law V) (m n : ℕ) (f : Finset V → ℝ) (U : Finset V) :
    many law (m+n) f U=many law m (many law n f) U := by
  induction m generalizing U with
  | zero => simp [many]
  | succ m ih => simp only [Nat.succ_add,many,funext ih]

theorem many_affine (law : Law V) (t : ℕ) (a b : ℝ) (f : Finset V → ℝ) (U : Finset V) :
    many law t (fun U => a+b*f U) U=a+b*many law t f U := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih =>
    simp only [many,draw,ih,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,law.total,one_mul]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem many_depends (law : Law V) (t : ℕ) {S : Finset V} {f : Finset V → ℝ} (support : Depends S f) :
    Depends S (many law t f) := by
  induction t with
  | zero => exact support
  | succ t ih =>
    intro i notIn U
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.insert_comm j i,ih i notIn]

theorem many_antitone (law : Law V) (t : ℕ) {f : Finset V → ℝ} (decreasing : Antitone f) : Antitone (many law t f) := by
  induction t with
  | zero => exact decreasing
  | succ t ih =>
    intro U W incl
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih (Finset.insert_subset_insert i incl)) (law.nonneg i))

private theorem one_pair (law : Law V) {S T : Finset V} (apart : Disjoint S T) {f g : Finset V → ℝ}
    (f_local : Depends S f) (g_local : Depends T g) (f_dec : Antitone f) (g_dec : Antitone g) (U : Finset V) :
    draw law (fun W => f W*g W) U ≤ draw law f U * draw law g U := by
  have per (i : V) : f (insert i U)*g (insert i U) =
      f (insert i U)*g U + f U*g (insert i U) - f U*g U := by
    by_cases hit : i∈S
    · rw [g_local i (fun h => Finset.disjoint_left.mp apart hit h)]; ring
    · rw [f_local i hit]; ring
  have expansion : draw law (fun W => f W*g W) U = draw law f U*g U+f U*draw law g U-f U*g U := by
    simp only [draw,per,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,law.total,one_mul,Finset.sum_mul,Finset.mul_sum]
    congr 2
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · exact Finset.sum_congr rfl (fun i _ => by ring)
  have drop (h : Finset V→ℝ) (decr : Antitone h) : draw law h U≤h U := by
    rw [← draw_const law (h U) U]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (decr (Finset.subset_insert i U)) (law.nonneg i))
  rw [expansion]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (drop f f_dec)) (sub_nonneg.mpr (drop g g_dec))]

theorem two (law : Law V) (t : ℕ) {S T : Finset V} (apart : Disjoint S T) {f g : Finset V → ℝ}
    (f_local : Depends S f) (g_local : Depends T g) (f_dec : Antitone f) (g_dec : Antitone g) (U : Finset V) :
    many law t (fun W => f W*g W) U ≤ many law t f U * many law t g U := by
  induction t generalizing U with
  | zero => rfl
  | succ t ih =>
    exact (draw_mono law ih U).trans (one_pair law apart (many_depends law t f_local) (many_depends law t g_local)
      (many_antitone law t f_dec) (many_antitone law t g_dec) U)

/-- Disjoint decreasing nonnegative factors are negatively correlated after
any fixed number of independent site choices, for arbitrary site weights. -/
theorem product (law : Law V) (t : ℕ) (S : J → Finset V) (f : J → Finset V → ℝ)
    (locality : ∀ j,Depends (S j) (f j)) (decr : ∀ j,Antitone (f j)) (pos : ∀ j U,0≤f j U)
    (B : Finset J) (apart : ∀ i∈B,∀ j∈B,i≠j → Disjoint (S i) (S j)) (U : Finset V) :
    many law t (fun W => ∏ j∈B,f j W) U ≤ ∏ j∈B,many law t (f j) U := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B fresh ih =>
    let T := B.biUnion S
    let g (W : Finset V) := ∏ j∈B,f j W
    have disjoint : Disjoint (S i) T := by
      rw [Finset.disjoint_left]
      intro v ins h
      obtain ⟨j,hj,isin⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (apart i (by simp) j (by simp [hj]) (fun e => fresh (e ▸ hj))) ins isin
    have localG : Depends T g := by
      intro v notIn A
      exact Finset.prod_congr rfl (fun j hj => locality j v (fun e => notIn (Finset.mem_biUnion.mpr ⟨j,hj,e⟩)) A)
    have downward : Antitone g := fun {A C} le => Finset.prod_le_prod (fun j _ => pos j C) (fun j _ => decr j le)
    have eq (W) : (∏ j∈insert i B,f j W)=f i W*g W := Finset.prod_insert fresh
    simp only [eq,Finset.prod_insert fresh]
    exact (two law t disjoint (locality i) localG (decr i) downward U).trans
      (mul_le_mul_of_nonneg_left (ih (fun a ha b hb => apart a (by simp [ha]) b (by simp [hb]))) (many_nonneg law t (pos i) U))

def seen (S U : Finset V) : ℝ := if S⊆U then 1 else 0

private theorem future (law : Law V) (t : ℕ) {f g : Finset V→ℝ} (U : Finset V)
    (agree : ∀ W,U⊆W → f W=g W) : many law t f U=many law t g U := by
  induction t generalizing U with
  | zero => exact agree U (Finset.Subset.rfl)
  | succ t ih => exact Finset.sum_congr rfl (fun i _ => congrArg (law.p i * ·)
      (ih (insert i U) (fun W incl => agree W ((Finset.subset_insert i U).trans incl))))

theorem singleton (law : Law V) (t : ℕ) (v : V) (U : Finset V) :
    many law t (seen {v}) U=if v∈U then 1 else 1-(1-law.p v)^t := by
  induction t generalizing U with
  | zero => by_cases h : v∈U <;> simp [many,seen,h]
  | succ t ih =>
    by_cases mem : v∈U
    · have same (i : V) : v∈insert i U := Finset.mem_insert_of_mem mem
      simp only [many,draw,ih,if_pos (same _),mul_one,law.total,if_pos mem]
    · have term (i : V) : (if v∈insert i U then (1:ℝ) else 1-(1-law.p v)^t) =
          (1-(1-law.p v)^t)+(if i=v then (1-law.p v)^t else 0) := by
        by_cases eq : i=v <;> simp [eq,mem,Ne.symm]
      simp only [many,draw,ih,term,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,← Finset.sum_mul,law.total,
        one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,if_neg mem,pow_succ]
      ring

theorem coupon (law : Law V) (ℓ : ℕ) (xs : List V) {q : ℝ} (qlo : 0≤q) (qhi : q≤1)
    (rate : ∀ i∈xs,q≤law.p i) (U : Finset V) :
    (1-(1-q)^ℓ)^xs.length ≤ many law (xs.length*ℓ) (seen xs.toFinset) U := by
  induction xs generalizing U with
  | nil => simp [many,seen]
  | cons v vs ih =>
    let c := 1-(1-q)^ℓ
    have clo : 0≤c := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have chi : c≤1 := sub_le_self _ (pow_nonneg (by linarith) _)
    have pv : law.p v≤1 := (Finset.single_le_sum (fun i _ => law.nonneg i) (Finset.mem_univ v)).trans_eq law.total
    have step (W : Finset V) : c*seen vs.toFinset W≤many law ℓ (seen (v::vs).toFinset) W := by
      by_cases full : vs.toFinset⊆W
      · have eq := future (law:=law) ℓ (f:=seen (v::vs).toFinset) (g:=seen {v}) W (fun A incl => by
          simp [seen,Finset.insert_subset_iff,full.trans incl])
        rw [eq,singleton]
        simp only [seen,if_pos full,mul_one]
        split
        · exact chi
        · exact sub_le_sub_left (pow_le_pow_left₀ (by linarith) (sub_le_sub_left (rate v (by simp)) 1) ℓ) _
      · simp only [seen,if_neg full,mul_zero]
        exact many_nonneg law ℓ (by intro T; unfold seen; split <;> norm_num) _
    have first := ih (fun i hi => rate i (List.mem_cons_of_mem _ hi)) U
    have final := many_mono law (vs.length*ℓ) step U
    have scaled := many_affine law (vs.length*ℓ) 0 c (seen vs.toFinset) U
    simp only [zero_add] at scaled
    rw [scaled] at final
    rw [List.length_cons,Nat.succ_mul,many_add_time,pow_succ]
    exact (mul_le_mul_of_nonneg_right first clo).trans (by simpa only [mul_comm c] using final)

end
end PhysicalPnp.ScanOccupancy
