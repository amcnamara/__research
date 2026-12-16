import SafeFindSeed

/-! Compare fee schedules only at valid vertices and labels.
No statement about artificially out-of-range values is needed. -/
namespace SafeFind.Strip

variable {f g : Labels} {u v : ℕ → Bool} {a h l j i : ℕ} {x : Word} {p : Source}

theorem same_load (ha : 0<a) (hi : i<sites a)
    (eq : ∀ t, Inside a t → ∀ k, k<9 → f t k = g t k) :
    loadAt a f i = loadAt a g i := by
  unfold loadAt
  split
  · next lt => exact congr_total (n:=9) (eq _ (inside_here ha (decide_eq_true_eq.mp lt)))
  · next ge =>
    have big := mt decide_eq_true_eq.mpr ge
    unfold sites at hi
    have hp := inside_here ha (by omega : i-area a < area a)
    apply congr_total (n:=9)
    intro k hk
    exact congrArg (modulus a - ·) (eq _ (in_src hp k) _ hk)

theorem same_fee (ha : 0<a) (hi : i<sites a) (paid : u i=v i)
    (eq : ∀ t, Inside a t → ∀ k, k<9 → f t k = g t k) :
    settle a f u i = settle a g v i := by
  rw [settle,settle,bill,bill,paid,same_load ha hi eq]

theorem lift_tied (pos : 0<l) (size : 2*l ≤ sites a) :
    tied (lift a l j x) a l := by
  refine ⟨fun i hi => lift_second (by omega),?_⟩
  intro i hi
  have h : rem i (2*l) < sites a :=
    (Nat.mod_lt _ (by omega : 0<2*l)).trans_le size
  rw [lift_guard hi,lift_guard h,awake_back l j i]

theorem entries_early (hj : j<l) : Holds (lift a l j x) (entries a p) := by
  rw [entries_exact]
  exact ⟨fun _ hi => .inl ((lift_paid hi ..).trans (decide_eq_true hj)),
    fun _ hi => .inl ((lift_paid hi ..).trans (decide_eq_true hj)),lift_one ..⟩

theorem earlier_word (shape : Padding.Shape p) (d : Layout p.1 a l) (hj : j<l)
    (x : Word) : Good (netSource a l p) (lift a l j x) := by
  refine ⟨lift_size d.pos,(print_sizes shape d.square d.pos).2,?_⟩
  apply (whole_law d.pos).mpr
  refine ⟨entries_early hj,through d.pos,lift_tied d.positive (d.fits.trans d.square.le),?_⟩
  intro i hi
  have p1 : paid (lift a l j x) a i = true :=
    (lift_paid hi ..).trans (decide_eq_true hj)
  have e := same_fee (u:=paid (lift a l j x) a) (v:=fun _ => true)
    (f:=labels (lift a l j x) a) (g:=flow a (2*j)) d.pos hi p1 (fun _ h _ hk =>
      (lift_labels d.pos h hk).trans (if_pos hj))
  rw [e,lift_guard hi, decide_eq_true hj,Bool.true_and]
  exact early d.pos d.along hj hi

theorem earlier_read (d : Layout h a l) (hj : j<l) (hi : i<l) :
    (off (lift a l j x) (2*i) = true ↔ i=j) ∧ off (lift a l j x) (2*i+1) = false := by
  have size := d.fits.trans d.square.le
  rw [lift_guard (by omega : 2*i<sites a),lift_guard (by omega : 2*i+1<sites a),
    decide_eq_true hj,Bool.true_and,Bool.true_and,awake_iff (by omega : 2*i<2*l),
    Bool.eq_false_iff,ne_eq,awake_iff (by omega : 2*i+1<2*l)]
  omega

theorem final_word (shape : Padding.Shape p) (d : Layout p.1 a l) (hit : Good p x) :
    Good (netSource a l p) (lift a l l x) ∧ clear (lift a l l x) l := by
  have size := d.fits.trans d.square.le
  have silent (i : ℕ) (hi : i<sites a) : off (lift a l l x) i = false := by
    rw [lift_guard hi]
    simp
  have noPay (i : ℕ) (hi : i<sites a) : paid (lift a l l x) a i = false := by
    rw [lift_paid hi]
    simp
  have yes : Good p (target a (lift a l l x)) := by
    rwa [recover_lift (hit.1.trans d.square)]
  have ent : Holds (lift a l l x) (entries a p) := by
    rw [entries_exact]
    refine ⟨fun i _ => .inr (all_answer shape d.square yes i),?_,lift_one ..⟩
    exact fun _ hi => .inr (lift_second (by omega))
  refine ⟨⟨lift_size d.pos,(print_sizes shape d.square d.pos).2,?_⟩,
    fun i hi => ⟨silent _ (by omega),silent _ (by omega)⟩⟩
  apply (whole_law d.pos).mpr
  refine ⟨ent,through d.pos,lift_tied d.positive size,?_⟩
  intro i hi
  have e := same_fee (v:=fun _ => false) (f:=labels (lift a l l x) a)
    (g:=fun _ _ => 0) d.pos hi (noPay i hi) (fun _ h _ hk =>
      (lift_labels d.pos h hk).trans (if_neg (Nat.lt_irrefl _)))
  exact .inr (e.trans (idle d.pos i))

#print axioms earlier_word
#print axioms final_word
end SafeFind.Strip
