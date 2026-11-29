import ShortParityCriterion

/-! The truncated matrix is a direct sum of signed rank-one blocks. -/
namespace ShortParity

open scoped Classical

abbrev Index (n d : Nat) := { S : Mask n // weight S ≤ d }

variable {r n d : Nat} {X : System r n}

def Related (X : System r n) (i j : Index n d) := HasRep X d (sx i.val j.val)
noncomputable def gram (X : System r n) (i j : Index n d) := moment X d (sx i.val j.val)

theorem index_budget (i j : Index n d) : weight (sx i.val j.val) ≤ 2*d := by
  have := weight_sx i.val j.val; have := i.property; have := j.property; omega

theorem related_refl (X : System r n) (i : Index n d) : Related X i i := by
  exact ⟨emptyMask, by simp [Rep]⟩

theorem related_symm {i j : Index n d} (h : Related X i j) : Related X j i := by
  simpa only [Related, sx_comm j.val i.val] using h

theorem gram_symm (i j : Index n d) : gram X i j = gram X j i :=
  congrArg (moment X d) (sx_comm _ _)

theorem rep_join (h : Criterion X d) {i j k : Index n d} {F G : Mask r}
    (hF : Rep X d (sx i.val j.val) F) (hG : Rep X d (sx j.val k.val) G) :
    Rep X d (sx i.val k.val) (sx F G) := by
  have hc := h.join (index_budget i j) (index_budget j k)
    (by rw [sx_join]; exact index_budget i k) hF hG
  simpa only [sx_join] using hc

theorem related_trans (h : Criterion X d) {i j k : Index n d}
    (ij : Related X i j) (jk : Related X j k) : Related X i k := by
  obtain ⟨F, hF⟩ := ij
  obtain ⟨G, hG⟩ := jk
  exact ⟨sx F G, rep_join h hF hG⟩

theorem gram_join (h : Criterion X d) {i j k : Index n d} (ij : Related X i j)
    (jk : Related X j k) : gram X i k = gram X i j * gram X j k := by
  obtain ⟨F, hF⟩ := ij
  obtain ⟨G, hG⟩ := jk
  simp only [gram, h.value (index_budget i k) (rep_join h hF hG), h.value (index_budget i j) hF,
    h.value (index_budget j k) hG, dot_sx, spin_xor]

def classes (h : Criterion X d) : Setoid (Index n d) where
  r := Related X
  iseqv := ⟨related_refl X, related_symm, related_trans h⟩

abbrev Label (h : Criterion X d) := Quotient (classes h)
def label (h : Criterion X d) (i : Index n d) : Label h := Quotient.mk _ i

theorem label_eq (h : Criterion X d) {i j : Index n d} :
    label h i = label h j ↔ Related X i j :=
  ⟨@Quotient.exact _ (classes h) i j, @Quotient.sound _ (classes h) i j⟩

noncomputable def reference (h : Criterion X d) (c : Label h) : Index n d :=
  Classical.choose (Quotient.exists_rep c)

theorem reference_label (h : Criterion X d) (c : Label h) : label h (reference h c) = c :=
  Classical.choose_spec (Quotient.exists_rep c)

noncomputable def gauge (h : Criterion X d) (i : Index n d) : Int :=
  gram X i (reference h (label h i))

theorem gauge_is_sign (h : Criterion X d) (i : Index n d) :
    gauge h i = 1 ∨ gauge h i = -1 := by
  have rel := (label_eq h).mp (reference_label h (label h i)).symm
  obtain ⟨F, hF⟩ := rel
  rw [gauge, gram, h.value (index_budget _ _) hF]
  cases dot F X.charge <;> decide

theorem signed_block (h : Criterion X d) (i j : Index n d) :
    gram X i j = (if label h i = label h j then gauge h i * gauge h j else 0) := by
  classical
  split
  · rename_i same
    have hi := (label_eq h).mp (reference_label h (label h i)).symm
    have hj := (label_eq h).mp ((reference_label h (label h i)).trans same)
    rw [gram_join h hi hj, gram_symm (reference h (label h i)) j]
    simp only [gauge, same]
  · rename_i different
    apply moment_missing
    exact fun rel => different ((label_eq h).mpr rel)

/-! The finite square identity works after embedding the integer entries in any
    commutative ring. Only the operations used in the identity are required. -/
structure ScalarLaws (K : Type u) [Zero K] [Add K] [Mul K] where
  embed : Int → K
  embed_zero : embed 0 = 0
  embed_mul : ∀ a b, embed (a*b) = embed a * embed b
  zero_add : ∀ a : K, 0+a = a
  add_zero : ∀ a : K, a+0 = a
  add_comm : ∀ a b : K, a+b = b+a
  add_assoc : ∀ a b c : K, (a+b)+c = a+(b+c)
  zero_mul : ∀ a : K, 0*a = 0
  mul_zero : ∀ a : K, a*0 = 0
  mul_comm : ∀ a b : K, a*b = b*a
  mul_assoc : ∀ a b c : K, (a*b)*c = a*(b*c)
  mul_add : ∀ a b c : K, a*(b+c) = a*b+a*c

section Scalars
variable {K : Type u} [Zero K] [Add K] [Mul K]

def total (xs : List α) (f : α → K) : K := (xs.map f).sum

omit [Mul K] in
private theorem total_congr {xs : List α} {f g : α → K} (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem total_zero (L : ScalarLaws K) (xs : List α) :
    total xs (fun _ => (0:K)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (congrArg (fun z => 0+z) ih).trans (L.zero_add 0)

private theorem total_add (L : ScalarLaws K) (xs : List α) (f g : α → K) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => exact (L.zero_add 0).symm
  | cons x xs ih =>
    change (f x + g x) + total xs _ = (f x + total xs f) + (g x + total xs g)
    rw [ih, L.add_assoc, L.add_assoc, ← L.add_assoc (g x),
      L.add_comm (g x) (total xs f), L.add_assoc]

private theorem total_left (L : ScalarLaws K) (xs : List α) (a : K) (f : α → K) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => exact (L.mul_zero a).symm
  | cons x xs ih => exact (congrArg (fun z => a * f x + z) ih).trans (L.mul_add _ _ _).symm

private theorem total_right (L : ScalarLaws K) (xs : List α) (f : α → K) (b : K) :
    total xs (fun i => f i * b) = total xs f * b := by
  calc
    _ = total xs (fun i => b * f i) := total_congr (fun i _ => L.mul_comm _ _)
    _ = _ := (total_left L xs b f).trans (L.mul_comm _ _)

private theorem total_swap (L : ScalarLaws K) (xs : List α) (ys : List β) (f : α → β → K) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (total_zero L ys).symm
  | cons x xs ih =>
    exact (congrArg (fun z => total ys (f x) + z) ih).trans (total_add L ys _ _).symm

private noncomputable def distinctList (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: tail => if x ∈ tail then distinctList tail else x :: distinctList tail

private theorem distinct_mem (x : α) (xs : List α) : x ∈ distinctList xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    by_cases ha : a ∈ tail
    · simp only [distinctList, ha, if_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun same => same ▸ ha) id⟩
    · simp [distinctList, ha, ih]

private theorem distinct_nodup (xs : List α) : (distinctList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tail ih =>
    by_cases ha : a ∈ tail
    · simpa only [distinctList, ha, if_true] using ih
    · simp only [distinctList, ha, if_false]
      exact List.nodup_cons.mpr ⟨fun e => ha ((distinct_mem _ _).mp e), ih⟩

private theorem total_one_cell [DecidableEq α] (L : ScalarLaws K) (cs : List α) (hn : cs.Nodup) (x : α) (a : K) :
    total cs (fun c => if x = c then a else 0) = if x ∈ cs then a else 0 := by
  induction cs with
  | nil => simp [total]
  | cons c tail ih =>
    obtain ⟨away, rest⟩ := List.nodup_cons.mp hn
    change (if x = c then a else 0) + total tail _ = _
    rw [ih rest]
    by_cases same : x = c
    · subst x; simp [away, L.add_zero]
    · simp [same, L.zero_add]

noncomputable def feature (L : ScalarLaws K) (h : Criterion X d) (i : Index n d) (c : Label h) : K :=
  if label h i = c then L.embed (gauge h i) else 0

private theorem entry_features (L : ScalarLaws K) (h : Criterion X d) (cs : List (Label h))
    (hn : cs.Nodup) (i j : Index n d) (mem : label h i ∈ cs) :
    total cs (fun c => feature L h i c * feature L h j c) = L.embed (gram X i j) := by
  calc
    _ = total cs (fun c => if label h i = c then L.embed (gram X i j) else 0) := by
      apply total_congr
      intro c _
      by_cases hit : label h i = c
      · subst c
        by_cases same : label h i = label h j
        · simp [feature, signed_block h, same, L.embed_mul]
        · simp [feature, signed_block h, same, Ne.symm same, L.embed_zero, L.mul_zero]
      · simp [feature, hit, L.zero_mul]
    _ = _ := (total_one_cell L cs hn (label h i) (L.embed (gram X i j))).trans (if_pos mem)

noncomputable def blockLabels (h : Criterion X d) (xs : List (Index n d)) : List (Label h) :=
  distinctList (xs.map (label h))

noncomputable def blockMass (L : ScalarLaws K) (h : Criterion X d) (xs : List (Index n d))
    (a : Index n d → K) (c : Label h) := total xs (fun i => a i * feature L h i c)

/-- Exact quadratic factorization for any finite index list, including repetitions. -/
theorem gram_squares (L : ScalarLaws K) (h : Criterion X d) (xs : List (Index n d))
    (a : Index n d → K) :
    total xs (fun i => total xs (fun j => a i * L.embed (gram X i j) * a j)) =
    total (blockLabels h xs) (fun c => blockMass L h xs a c * blockMass L h xs a c) := by
  let cs := blockLabels h xs
  let u := fun (i : Index n d) (c : Label h) => a i * feature L h i c
  have pair (i j : Index n d) (hi : i ∈ xs) :
      a i * L.embed (gram X i j) * a j = total cs (fun c => u i c * u j c) := by
    have member : label h i ∈ cs := (distinct_mem _ _).mpr (List.mem_map_of_mem hi)
    rw [←entry_features L h cs (distinct_nodup _) i j member, ←total_left L, ←total_right L]
    apply total_congr
    intro c _
    dsimp [u]
    rw [←L.mul_assoc (a i), L.mul_assoc (a i * _), L.mul_comm (feature L h j c)]
  calc
    _ = total xs (fun i => total xs (fun j => total cs (fun c => u i c * u j c))) := by
      apply total_congr; intro i hi; exact total_congr (fun j _ => pair i j hi)
    _ = total xs (fun i => total cs (fun c => total xs (fun j => u i c * u j c))) := by
      exact total_congr (fun i _ => total_swap L xs cs (fun j c => u i c * u j c))
    _ = total cs (fun c => total xs (fun i => total xs (fun j => u i c * u j c))) := by
      exact total_swap L xs cs _
    _ = _ := by
      apply total_congr
      intro c _
      calc
        _ = total xs (fun i => u i c * total xs (fun j => u j c)) :=
          total_congr (fun i _ => total_left L xs (u i c) _)
        _ = _ := total_right L xs _ _

/-- Specializes to each ordered commutative ring with its ordinary integer embedding. -/
theorem gram_psd [LE K] (L : ScalarLaws K) (h : Criterion X d)
    (hz : (0:K) ≤ 0) (ha : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y)
    (hs : ∀ x : K, 0 ≤ x*x) (xs : List (Index n d)) (a : Index n d → K) :
    0 ≤ total xs (fun i => total xs (fun j => a i * L.embed (gram X i j) * a j)) := by
  rw [gram_squares L h xs a]
  have nonneg (cs : List (Label h)) : 0 ≤ total cs (fun c => blockMass L h xs a c * blockMass L h xs a c) := by
    induction cs with
    | nil => exact hz
    | cons c cs ih => exact ha _ _ (hs _) ih
  exact nonneg _

end Scalars

def intScalars : ScalarLaws Int where
  embed := id
  embed_zero := rfl
  embed_mul := fun _ _ => rfl
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_add := Int.mul_add

theorem integer_gram_psd (h : Criterion X d) (xs : List (Index n d)) (a : Index n d → Int) :
    0 ≤ total xs (fun i => total xs (fun j => a i * gram X i j * a j)) := by
  apply gram_psd intScalars h (Int.le_refl _) (fun _ _ => Int.add_nonneg) _ xs a
  intro x
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

#print axioms signed_block
#print axioms gram_squares
#print axioms gram_psd
#print axioms integer_gram_psd

end ShortParity
