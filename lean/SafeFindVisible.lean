import SafeFindProbeLaw

/-! The supplied matrix and the complete signed constraints, read
on the complementary rows. j=l means all releases are still required. -/
namespace SafeFind.Strip

def chart (a l : ℕ) (p : Source) := frame (names a) (printed a l p)
def view (a : ℕ) (v : Word) := target a (v.take (names a))
def emit (a l j : ℕ) (x : Word) := rails (lift a l j x)

structure Witness (a l : ℕ) (p : Source) (h : History) (j : ℕ) (v : Word) : Prop where
  rows : Covers (names a) (chart a l p) v
  zeros : ∀ i, i<l → i≠j → fires v (releaseKey i)
  history : ∀ b∈h, ¬ fires v (banKey a (names a) b)

variable {a j i l : ℕ} {h : History} {p : Source} {v x : Word}

theorem after_rails (len : v.length=names a) : (rails v).take (names a) = v := by
  rw [rails,←len,List.take_left]

theorem emit_view (ha : 0<a) (len : x.length=sites a) (l j : ℕ) :
    view a (emit a l j x) = x := by
  rw [view,emit,after_rails (lift_size ha),recover_lift len]

theorem emitted (shape : Padding.Shape p) (d : Layout p.1 a l) (ok : InRange p.1 h)
    (openAt : OpenAt p.1 h x) (good : j<l ∨ Good p x) :
    Witness a l p h j (emit a l j x) := by
  have len := openAt.1.trans d.square
  have form : Good (netSource a l p) (lift a l j x) := by
    by_cases b : j<l
    · exact earlier_word shape d b _
    · have eq : seed a l j x = seed a l l x := by
        unfold seed
        apply List.map_congr_left
        intro i _
        simp [seedBit,b,wires]
      rw [lift,eq]
      exact (final_word shape d (good.resolve_left b)).1
  refine ⟨(along_frame form.1 form.2.1).mpr form.2.2,?_,?_⟩
  · intro i hi ne
    apply (zero_release d hi (lift_size d.pos)).mpr
    have size := d.fits.trans d.square.le
    rw [lift_guard (by omega : 2*i<sites a),lift_guard (by omega : 2*i+1<sites a)]
    have v0 : awake l j (2*i) = false :=
      Bool.eq_false_iff.mpr (mt (awake_iff (by omega : 2*i<2*l)).mp (by omega))
    have v1 : awake l j (2*i+1) = false :=
      Bool.eq_false_iff.mpr (mt (awake_iff (by omega : 2*i+1<2*l)).mp (by omega))
    simp [v0,v1]
  · intro b mem hot
    have h := (forbid (d.square ▸ ok _ mem) (lift_size d.pos)).mp hot
    rw [recover_lift len] at h
    exact openAt.2 _ mem h

theorem one_omission (d : Layout p.1 a l) (hj : j<l) (hi : i<l) :
    fires (emit a l j x) (releaseKey i) ↔ i≠j := by
  rw [emit,zero_release d hi (lift_size d.pos)]
  have h := earlier_read (x:=x) d hj hi
  rw [h.2,eq_self,and_true,Bool.eq_false_iff,ne_eq,h.1]

theorem witness_open (d : Layout p.1 a l) (ok : InRange p.1 h)
    (has : Witness a l p h j v) : OpenAt p.1 h (view a v) := by
  have e := reconstruct has.rows
  refine ⟨(target_length _ _).trans d.square.symm,?_⟩
  intro b hb eq
  have f := (forbid (d.square ▸ ok b hb) e.1).mpr eq
  rw [e.2] at f
  exact has.history b hb f

theorem witness_true (shape : Padding.Shape p) (d : Layout p.1 a l) (ok : InRange p.1 h)
    (has : Witness a l p h l v) : Target p h (view a v) := by
  have rows := recover_rail has.rows (print_sizes shape d.square d.pos).2
  have e := reconstruct has.rows
  have req : clear (v.take (names a)) l := by
    apply (clean_iff d e.1).mp
    rw [e.2]
    exact fun _ hi => has.zeros _ hi (Nat.ne_of_lt hi)
  exact ⟨witness_open d ok has,(recover_true shape d.square d.pos d.positive rows req).1⟩

theorem previous_equivalence (shape : Padding.Shape p) (d : Layout p.1 a l) (ok : InRange p.1 h)
    (hj : j<l) : OpenAt p.1 h x ↔ ∃ v, Witness a l p h j v ∧ view a v = x := by
  constructor
  · exact fun t => ⟨_,emitted shape d ok t (Or.inl hj),emit_view d.pos (t.1.trans d.square) _ _⟩
  · rintro ⟨_,w,rfl⟩
    exact witness_open d ok w

theorem final_equivalence (shape : Padding.Shape p) (d : Layout p.1 a l) (ok : InRange p.1 h) :
    Target p h x ↔ ∃ v, Witness a l p h l v ∧ view a v = x := by
  constructor
  · exact fun t => ⟨_,emitted shape d ok t.1 (Or.inr t.2),
      emit_view d.pos (t.1.1.trans d.square) _ _⟩
  · rintro ⟨_,w,rfl⟩
    exact witness_true shape d ok w

theorem chart.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => chart (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => chart p.1 p.2.1 p.2.2) := by
    unfold chart
    find_prog
  exact via3 chart localCode hx1 hx2 hx3

theorem view.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => view (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Word => view p.1 p.2) := by
    unfold view
    find_prog
  exact via2 view localCode hx1 hx2

theorem emit.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => emit (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ × Word => emit p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold emit
    find_prog
  exact via4 emit localCode hx1 hx2 hx3 hx4

#print axioms previous_equivalence
#print axioms final_equivalence
end SafeFind.Strip
