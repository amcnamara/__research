import PhysicalPnp.TripleTrees

/-! Exact affine pieces for the disjoint cubic triples have at most two free bits per block. -/

namespace PhysicalPnp.TripleIsotropic

open CubicEncoding TripleCorrelation
open PhaseSplitBounds (triples triples_sign)
open PhaseLeafCount TripleTrees
open scoped BigOperators

abbrev Index (m : ℕ) := Fin m × Fin 3

def diff (f : (I → Bool) → Bool) (h x : I → Bool) := (f x).xor (f (shift x h))

def third (f : (I → Bool) → Bool) (u v w : I → Bool) := diff (diff (diff f u) v) w

private theorem diff_xor (f g : (I → Bool) → Bool) (h : I → Bool) :
    diff (fun x => (f x).xor (g x)) h = fun x => (diff f h x).xor (diff g h x) := by
  funext x
  simp only [diff,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem third_xor (f g : (I → Bool) → Bool) (u v w x : I → Bool) :
    third (fun y => (f y).xor (g y)) u v w x = (third f u v w x).xor (third g u v w x) := by
  simp only [third, diff_xor]

private theorem and_third : ∀ x u v w : Fin 2 → Bool,
    third (fun y => y 0 && y 1) u v w x = false := by decide

theorem quadratic_third (q : Phase I) (degree : degreeLE q 2) (u v w x : I → Bool) :
    third (eval q) u v w x = false := by
  induction q with
  | nil => rfl
  | cons mon tail ih =>
    change third (fun y => (mon.all y).xor (eval tail y)) u v w x = false
    rw [third_xor, ih (fun z hz => degree z (List.mem_cons_of_mem _ hz)), Bool.xor_false]
    have le := degree mon List.mem_cons_self
    rcases mon with _ | ⟨i, _ | ⟨j, _ | ⟨l,ms⟩⟩⟩
    · rfl
    · simp only [third, diff, shift, List.all_cons, List.all_nil, Bool.and_true]
      cases x i <;> cases u i <;> cases v i <;> cases w i <;> rfl
    · let pick : Fin 2 → I := ![i,j]
      rw [show ([i,j] : List I).all = (fun y : I → Bool => y i && y j) from
        funext (fun _ => by simp)]
      exact and_third (x ∘ pick) (u ∘ pick) (v ∘ pick) (w ∘ pick)
    · simp at le

private theorem affine_xor (p : Phase I) (degree : degreeLE p 1) (x y z : I → Bool) :
    eval p (shift z (shift x y)) = (eval p z).xor ((eval p x).xor (eval p y)) := by
  induction p with
  | nil => rfl
  | cons mon tail ih =>
    have le := degree mon List.mem_cons_self
    have small := ih (fun v hv => degree v (List.mem_cons_of_mem _ hv))
    have term : mon.all (shift z (shift x y)) = (mon.all z).xor ((mon.all x).xor (mon.all y)) := by
      rcases mon with _ | ⟨i, _ | ⟨j,t⟩⟩
      · rfl
      · simp only [List.all_cons,List.all_nil,Bool.and_true,shift]
      · simp at le
    simp only [eval_cons,small,term]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

/-- Closure under the XOR of three elements, valid on every affine parity-test region. -/
def IsAffine (s : Finset (Cube m)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ s, shift x (shift a b) ∈ s

theorem affine_fiber {s : Finset (Cube m)} (aff : IsAffine s) (a : Bounded m 1) (b : Bool) :
    IsAffine (fiber s (read a) b) := by
  intro l hl r hr x hx
  obtain ⟨ls,lh⟩ := Finset.mem_filter.mp hl
  obtain ⟨rs,rh⟩ := Finset.mem_filter.mp hr
  obtain ⟨xs,xh⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨aff l ls r rs x xs, ?_⟩
  change eval a.val (shift x (shift l r)) = b
  rw [affine_xor a.val a.property, show eval a.val l = b from lh, show eval a.val r = b from rh,
    show eval a.val x = b from xh]
  simp

private theorem sign_diff [Fintype J] (f : (I → Bool) → Bool) (pieces : J → (I → Bool) → Bool)
    (factor : ∀ x, sign (f x) = ∏ j, sign (pieces j x)) (u x : I → Bool) :
    sign (diff f u x) = ∏ j, sign (diff (pieces j) u x) := by
  simp only [diff,sign_xor,factor,Finset.prod_mul_distrib]

private theorem triple_third_factor (u v w x : Cube m) :
    sign (third (eval (triples m)) u v w x) =
      ∏ i, sign (third triple (block u i) (block v i) (block w i) (block x i)) := by
  let pieces := fun (i : Fin m) (y : Cube m) => triple (block y i)
  have f (a : Cube m) : sign (eval (triples m) a) = ∏ i, sign (pieces i a) := triples_sign m a
  exact sign_diff _ _ (sign_diff _ _ (sign_diff _ pieces f u) v) w x

private theorem triangular : ∀ x u v w : Block, v 0 = false → w 0 = false → w 1 = false →
    third triple u v w x = (u 0 && v 1 && w 2) := by decide

/-- Coordinate priority for the first place where two inputs differ. The last row is reversed. -/
def priority {m : ℕ} (p : Index m) : ℕ :=
  if p.2 = 0 then p.1.val else if p.2 = 1 then m + p.1.val else 2*m + (m-1-p.1.val)

def Pivot (s : Finset (Cube m)) (i : Index m) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, shift a b i = true ∧ ∀ j, priority j < priority i → shift a b j = false

noncomputable def pivots (s : Finset (Cube m)) : Finset (Index m) := by
  classical
  exact Finset.univ.filter (Pivot s)

@[simp] theorem mem_pivots (s : Finset (Cube m)) (i : Index m) : i ∈ pivots s ↔ Pivot s i := by
  classical
  simp [pivots]

/-- Recording just the possible first differences distinguishes every member of the piece. -/
theorem card_le_pow_pivots (s : Finset (Cube m)) : s.card ≤ 2^(pivots s).card := by
  classical
  let pack (x : ↥s) (i : ↥(pivots s)) := x.val i.val
  have inj : Function.Injective pack := by
    intro x y same
    by_contra ne
    have existsDiff : ∃ n, ∃ i : Index m, priority i = n ∧ x.val i ≠ y.val i := by
      by_contra bad
      apply ne
      apply Subtype.ext
      funext i
      by_contra different
      exact bad ⟨_,i,rfl,different⟩
    obtain ⟨i,hi,differs⟩ := Nat.find_spec existsDiff
    have hit : i ∈ pivots s := by
      apply (mem_pivots s i).mpr
      refine ⟨x.val,x.property,y.val,y.property,?_,?_⟩
      · cases a : x.val i <;> cases b : y.val i <;> simp_all [shift]
      · intro j earlier
        have agree : x.val j = y.val j := by
          by_contra different
          exact Nat.find_min existsDiff (hi ▸ earlier) ⟨j,rfl,different⟩
        simp [shift,agree]
    exact differs (congrFun same ⟨i,hit⟩)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective pack inj

private theorem diff_congr {s : Finset (Cube m)} {f g : Cube m → Bool}
    (same : ∀ x ∈ s, f x = g x) (h : Cube m) (stable : ∀ x ∈ s, shift x h ∈ s) :
    ∀ x ∈ s, diff f h x = diff g h x := by
  intro x hx
  simp only [diff,same x hx,same _ (stable x hx)]

private def Preserves (s : Finset (Cube m)) (h : Cube m) := ∀ x ∈ s, shift x h ∈ s

private theorem pivot_witness {s : Finset (Cube m)} (aff : IsAffine s) (i : Fin m)
    (p : Pivot s (i,0) ∧ Pivot s (i,1) ∧ Pivot s (i,2)) :
    ∃ u v w : Cube m, Preserves s u ∧ Preserves s v ∧ Preserves s w ∧
      ∀ x, third (eval (triples m)) u v w x = true := by
  obtain ⟨⟨a,ha,b,hb,up,ul⟩,⟨c,hc,d,hd,vp,vl⟩,⟨e,he,k,hk,wp,wl⟩⟩ := p
  let u := shift a b
  let v := shift c d
  let w := shift e k
  have v0 (j : Fin m) : v (j,0) = false := vl _ (by simp [priority]; omega)
  have w0 (j : Fin m) : w (j,0) = false := wl _ (by simp [priority]; omega)
  have w1 (j : Fin m) : w (j,1) = false := wl _ (by simp [priority]; omega)
  have output (x : Cube m) (j : Fin m) :
      third triple (block u j) (block v j) (block w j) (block x j) = decide (j = i) := by
    rw [triangular _ _ _ _ (v0 j) (w0 j) (w1 j)]
    change (u (j,0) && v (j,1) && w (j,2)) = _
    rcases lt_trichotomy j i with earlier | rfl | later
    · have zu : u (j,0) = false := ul _ (by simpa [priority] using earlier)
      simp [zu,ne_of_lt earlier]
    · simp [show u (j,0) = true from up,show v (j,1) = true from vp,show w (j,2) = true from wp]
    · have zw : w (j,2) = false := wl _ (by simp [priority]; omega)
      simp [zw,ne_of_gt later]
  refine ⟨u,v,w,aff a ha b hb,aff c hc d hd,aff e he k hk,?_⟩
  intro x
  have product := triple_third_factor u v w x
  simp_rw [output] at product
  have one : (∏ j : Fin m, sign (decide (j = i))) = -1 := by
    rw [Finset.prod_eq_single i]
    · simp [sign]
    · intro j _ neq
      simp [neq,sign]
    · simp
  rw [one] at product
  cases bit : third (eval (triples m)) u v w x with
  | false => rw [bit] at product; norm_num [sign] at product
  | true => rfl

/-- Three first-difference coordinates in one block would force the cubic third
difference to be true on a translate contained in the region. -/
theorem no_three {s : Finset (Cube m)} (aff : IsAffine s) (q : Bounded m 2)
    (agree : ∀ x ∈ s, read q x = eval (triples m) x) (i : Fin m) :
    ¬(Pivot s (i,0) ∧ Pivot s (i,1) ∧ Pivot s (i,2)) := by
  intro p
  obtain ⟨u,v,w,hu,hv,hw,odd⟩ := pivot_witness aff i p
  obtain ⟨x,hx,_⟩ := p.1
  have same := diff_congr (diff_congr (diff_congr agree u hu) v hv) w hw x hx
  exact Bool.false_ne_true ((quadratic_third q.val q.property u v w x).symm.trans
    (same.trans (odd x)))

private theorem pivot_count_of_missing (s : Finset (Cube m))
    (missing : ∀ i : Fin m, ¬(Pivot s (i,0) ∧ Pivot s (i,1) ∧ Pivot s (i,2))) :
    (pivots s).card ≤ 2*m := by
  classical
  let row (i : Fin m) := Finset.univ.filter (fun j : Fin 3 => (i,j) ∈ pivots s)
  have small (i : Fin m) : (row i).card ≤ 2 := by
    by_contra! large
    have full : row i = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa using large)
    have present (j : Fin 3) : Pivot s (i,j) := by
      have member : j ∈ row i := full ▸ Finset.mem_univ j
      exact (mem_pivots _ _).mp (Finset.mem_filter.mp member).2
    exact missing i ⟨present 0,present 1,present 2⟩
  have count : (pivots s).card = ∑ i, (row i).card := by
    conv_lhs =>
      rw [show pivots s = Finset.univ.filter (fun i : Index m => i ∈ pivots s) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ,true_and]]
    rw [Finset.card_filter,Fintype.sum_prod_type]
    simp only [row,Finset.card_filter]
  rw [count]
  calc
    _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum (fun i _ => small i)
    _ = 2*m := by simp [Nat.mul_comm]

/-- A quadratic agreement region has at most two pivot coordinates per triple. -/
theorem pivot_count {s : Finset (Cube m)} (aff : IsAffine s) (q : Bounded m 2)
    (agree : ∀ x ∈ s, read q x = eval (triples m) x) : (pivots s).card ≤ 2*m :=
  pivot_count_of_missing s (no_three aff q agree)

theorem affine_cell_card {s : Finset (Cube m)} (aff : IsAffine s) (q : Bounded m 2)
    (agree : ∀ x ∈ s, read q x = eval (triples m) x) : s.card ≤ 4^m :=
  calc
    _ ≤ 2^(pivots s).card := card_le_pow_pivots s
    _ ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) (pivot_count aff q agree)
    _ = 4^m := by rw [pow_mul]; rfl

theorem region_tree {s : Finset (Cube m)} (aff : IsAffine s) (t : DecisionTree m)
    (agree : ∀ x ∈ s, t.eval read read x = eval (triples m) x) :
    s.card ≤ t.reached read s * 4^m := by
  induction t generalizing s with
  | leaf q =>
    by_cases filled : s.Nonempty
    · simpa [Tree.reached,filled] using affine_cell_card aff q agree
    · simp [Finset.not_nonempty_iff_eq_empty.mp filled,Tree.reached]
  | node a low high lower upper =>
    have left := lower (affine_fiber aff a false) (fun x hx => by
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hx
      simpa [Tree.eval,h] using agree x hs)
    have right := upper (affine_fiber aff a true) (fun x hx => by
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hx
      simpa [Tree.eval,h] using agree x hs)
    have part : (fiber s (read a) false).card + (fiber s (read a) true).card = s.card := by
      simpa [fiber] using s.filter_card_add_filter_neg_card_eq_card (fun x => read a x = false)
    rw [← part]
    simpa only [Tree.reached,Nat.add_mul] using Nat.add_le_add left right

private theorem cube_card (m : ℕ) : (Finset.univ : Finset (Cube m)).card = 8^m := by
  simp [Cube,pow_mul,Nat.mul_comm m 3]

private theorem enough_pieces {m n : ℕ} (bound : (Finset.univ : Finset (Cube m)).card ≤ n * 4^m) :
    2^m ≤ n := by
  rw [cube_card, show (8:ℕ)^m = 2^m * 4^m from mul_pow 2 4 m] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- Every exact adaptive affine-test and quadratic-output tree has at least 2^m
nonempty leaves on m disjoint cubic blocks. -/
theorem reached_minimum {m} (t : DecisionTree m)
    (agree : ∀ x, t.eval read read x = eval (triples m) x) :
    2^m ≤ t.reached read Finset.univ := by
  exact enough_pieces (region_tree (s := Finset.univ) (fun _ _ _ _ _ _ => Finset.mem_univ _)
    t (fun x _ => agree x))

/-- Every cover by affine regions with correct quadratic outputs also needs at
least 2^m pieces. Overlaps are allowed. -/
theorem cover_minimum {I : Type*} [Fintype I] (regions : I → Finset (Cube m))
    (aff : ∀ j, IsAffine (regions j)) (q : I → Bounded m 2)
    (agree : ∀ j, ∀ x ∈ regions j, read (q j) x = eval (triples m) x)
    (cover : ∀ x, ∃ j, x ∈ regions j) : 2^m ≤ Fintype.card I := by
  classical
  have full : Finset.univ.biUnion regions = Finset.univ := by ext x; simpa using cover x
  have bound : (Finset.univ : Finset (Cube m)).card ≤ Fintype.card I * 4^m := calc
    _ ≤ ∑ j, (regions j).card := by rw [← full]; exact Finset.card_biUnion_le
    _ ≤ ∑ _ : I, 4^m := Finset.sum_le_sum (fun j _ => affine_cell_card (aff j) (q j) (agree j))
    _ = _ := by simp
  exact enough_pieces bound

private def weight (s : Finset (Cube m)) (f : Cube m → Bool) :=
  ∑ x ∈ s, (f x).toNat

private theorem weight_xor (s : Finset (Cube m)) (f g : Cube m → Bool) :
    weight s (fun x => (f x).xor (g x)) = mistakes s f g := by
  rw [weight,mistakes,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases f x <;> cases g x <;> rfl

private theorem weight_diff (s : Finset (Cube m)) (f : Cube m → Bool) (h : Cube m)
    (stable : Preserves s h) : weight s (diff f h) ≤ 2 * weight s f := by
  have twice (x : Cube m) : shift (shift x h) h = x := by
    funext i
    simp [shift,Bool.xor_assoc]
  have perm : (∑ x ∈ s, (f (shift x h)).toNat) = ∑ x ∈ s, (f x).toNat :=
    Finset.sum_bij' (fun x _ => shift x h) (fun x _ => shift x h) stable stable
      (fun x _ => twice x) (fun x _ => twice x) (fun _ _ => rfl)
  calc
    _ ≤ ∑ x ∈ s, ((f x).toNat + (f (shift x h)).toNat) := by
      apply Finset.sum_le_sum
      intro x _
      change ((f x).xor (f (shift x h))).toNat ≤ _
      cases f x <;> cases f (shift x h) <;> decide
    _ = _ := by rw [Finset.sum_add_distrib,perm]; exact (Nat.two_mul _).symm

/-- Every affine region larger than 4^m has at least one quadratic-output error
per eight inputs. The fraction is attained by the constant zero on one triple. -/
theorem cell_error {s : Finset (Cube m)} (aff : IsAffine s) (q : Bounded m 2) :
    s.card ≤ 4^m ∨ s.card ≤ 8 * mistakes s (eval (triples m)) (read q) := by
  classical
  by_cases p : ∃ i : Fin m, Pivot s (i,0) ∧ Pivot s (i,1) ∧ Pivot s (i,2)
  · right
    obtain ⟨i,hi⟩ := p
    obtain ⟨u,v,w,hu,hv,hw,odd⟩ := pivot_witness aff i hi
    let f := fun x => (eval (triples m) x).xor (read q x)
    have all (x : Cube m) : third f u v w x = true := by
      change third (fun a => (eval (triples m) a).xor (eval q.val a)) u v w x = true
      rw [third_xor,odd,quadratic_third q.val q.property]
      rfl
    have n : weight s (diff (diff (diff f u) v) w) = s.card := by
      change (∑ x ∈ s, (third f u v w x).toNat) = s.card
      simp [all]
    have k₁ := weight_diff s f u hu
    have k₂ := weight_diff s (diff f u) v hv
    have k₃ := weight_diff s (diff (diff f u) v) w hw
    have errors : weight s f = mistakes s (eval (triples m)) (read q) := weight_xor _ _ _
    omega
  · left
    calc
      _ ≤ 2^(pivots s).card := card_le_pow_pivots _
      _ ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) (pivot_count_of_missing s (not_exists.mp p))
      _ = _ := by rw [pow_mul]; rfl

theorem one_triple_error : mistakes Finset.univ (eval (triples 1)) (fun _ => false) = 1 := by
  decide

private theorem node_errors (s : Finset (Cube m)) (a : Bounded m 1) (low high : DecisionTree m)
    (f : Cube m → Bool) :
    mistakes s f ((PhaseLeafCount.Tree.node a low high).eval read read) =
      mistakes (fiber s (read a) false) f (low.eval read read) +
      mistakes (fiber s (read a) true) f (high.eval read read) := by
  let wrong := s.filter (fun x => f x ≠ (PhaseLeafCount.Tree.node a low high).eval read read x)
  have lowSet : wrong.filter (fun x => read a x = false) =
      (fiber s (read a) false).filter (fun x => f x ≠ low.eval read read x) := by
    ext x
    cases h : read a x <;> simp [wrong,fiber,Tree.eval,h]
  have highSet : wrong.filter (fun x => ¬read a x = false) =
      (fiber s (read a) true).filter (fun x => f x ≠ high.eval read read x) := by
    ext x
    cases h : read a x <;> simp [wrong,fiber,Tree.eval,h]
  exact (lowSet ▸ highSet ▸ (wrong.filter_card_add_filter_neg_card_eq_card
    (fun x => read a x = false))).symm

theorem region_tree_error {s : Finset (Cube m)} (aff : IsAffine s) (t : DecisionTree m) :
    s.card ≤ t.reached read s * 4^m + 8 * mistakes s (eval (triples m)) (t.eval read read) := by
  induction t generalizing s with
  | leaf q =>
    by_cases filled : s.Nonempty
    · simp only [Tree.reached,Tree.eval,if_pos filled,one_mul]
      change s.card ≤ 4^m + 8 * mistakes s (eval (triples m)) (read q)
      rcases cell_error aff q with small | many
      · exact small.trans (Nat.le_add_right _ _)
      · exact many.trans (Nat.le_add_left _ _)
    · simp [Finset.not_nonempty_iff_eq_empty.mp filled]
  | node a low high lower upper =>
    have left := lower (affine_fiber aff a false)
    have right := upper (affine_fiber aff a true)
    have part : (fiber s (read a) false).card + (fiber s (read a) true).card = s.card := by
      simpa [fiber] using s.filter_card_add_filter_neg_card_eq_card (fun x => read a x = false)
    rw [node_errors,Tree.reached,Nat.add_mul,Nat.mul_add]
    omega

/-- With E wrong inputs and L reached leaves, 8^m ≤ L·4^m + 8E. -/
theorem error_tradeoff (t : DecisionTree m) :
    8^m ≤ t.reached read Finset.univ * 4^m +
      8 * mistakes Finset.univ (eval (triples m)) (t.eval read read) := by
  have result := region_tree_error (s := Finset.univ) (fun _ _ _ _ _ _ => Finset.mem_univ _) t
  simpa only [cube_card] using result

theorem sixteenth_error (t : DecisionTree m)
    (accurate : 16 * mistakes Finset.univ (eval (triples m)) (t.eval read read) ≤ 8^m) :
    2^m ≤ 2 * t.reached read Finset.univ := by
  have total := error_tradeoff t
  have bound : 8^m ≤ 2 * (t.reached read Finset.univ * 4^m) := by omega
  rw [show (8:ℕ)^m = 2^m * 4^m from mul_pow 2 4 m,← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

private def coordinate (i : Fin m) : Bounded m 1 :=
  ⟨[[(i,0)]], by intro term ht; obtain rfl := List.mem_singleton.mp ht; exact Nat.le_refl 1⟩

private def addPair (i : Fin m) (q : Bounded m 2) : Bounded m 2 :=
  ⟨[(i,1),(i,2)] :: q.val, by
    intro term h
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_refl 2
    · exact q.property _ ht⟩

private def rowTerms (l : List (Fin m)) : Phase (Index m) :=
  l.map (fun i => [(i,0),(i,1),(i,2)])

/-- Test the first variable of each remaining triple, accumulating its quadratic
tail at each true branch. -/
def expansion : List (Fin m) → Bounded m 2 → DecisionTree m
  | [], q => .leaf q
  | i::tail, q => .node (coordinate i) (expansion tail q) (expansion tail (addPair i q))

theorem expansion_eval (l : List (Fin m)) (q : Bounded m 2) (x : Cube m) :
    (expansion l q).eval read read x = (read q x).xor (eval (rowTerms l) x) := by
  induction l generalizing q with
  | nil => simp [expansion,rowTerms,Tree.eval]
  | cons i tail ih =>
    have htest : read (coordinate i) x = x (i,0) := by simp [coordinate,TripleTrees.read]
    have hpair : read (addPair i q) x = (x (i,1) && x (i,2)).xor (read q x) := by
      simp [addPair,TripleTrees.read]
    change (if read (coordinate i) x then (expansion tail (addPair i q)).eval read read x
      else (expansion tail q).eval read read x) = _
    rw [htest]
    cases b : x (i,0) <;>
      simp [rowTerms,b,ih,hpair,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem expansion_leaves (l : List (Fin m)) (q : Bounded m 2) :
    (expansion l q).leaves = 2^l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons i tail ih => simp [expansion,Tree.leaves,ih,pow_succ,Nat.mul_two]

/-- Number of tests seen on one run of an affine-test decision tree. -/
def queries : DecisionTree m → Cube m → ℕ
  | .leaf _, _ => 0
  | .node a low high, x => (if read a x then queries high x else queries low x) + 1

theorem expansion_queries (l : List (Fin m)) (q : Bounded m 2) (x : Cube m) :
    queries (expansion l q) x = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons i tail ih => simp [expansion,queries,ih]

def optimalTree (m : ℕ) : DecisionTree m :=
  expansion (List.ofFn (fun i : Fin m => i)) ⟨[], by simp [degreeLE]⟩

theorem optimal_eval (m : ℕ) (x : Cube m) :
    (optimalTree m).eval read read x = eval (triples m) x := by
  simp [optimalTree,expansion_eval,TripleTrees.read,rowTerms,triples,List.map_ofFn,Function.comp_def]

theorem optimal_leaves (m : ℕ) : (optimalTree m).leaves = 2^m := by
  simp [optimalTree,expansion_leaves]

theorem optimal_queries (x : Cube m) : queries (optimalTree m) x = m := by
  simp [optimalTree,expansion_queries]

/-- An exact tree attains the lower bound, including m = 0. -/
theorem attains (m : ℕ) : ∃ t : DecisionTree m, (∀ x, t.eval read read x = eval (triples m) x) ∧
    t.leaves = 2^m ∧ t.reached read Finset.univ = 2^m :=
  ⟨optimalTree m,optimal_eval m,optimal_leaves m,
    Nat.le_antisymm (((optimalTree m).reached_le read _).trans_eq (optimal_leaves m))
      (reached_minimum _ (optimal_eval m))⟩

end PhysicalPnp.TripleIsotropic
