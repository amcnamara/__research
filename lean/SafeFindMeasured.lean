import SafeFindExposure

/-! The same public target contacts work on every final extension
and on each earlier extension supplied by this caller. An arbitrary
earlier extension could still use a nonzero second digit. -/
namespace SafeFind.Print
open Strip

def inspectTarget (a l : ℕ) (p : Source) (w : Word) :=
  (List.range (sites a)).map fun i => bit w (location a l p (targetKey a i 1))

def earlier (a l : ℕ) (p : Source) (j : ℕ) (x : Word) := expand a l p (emit a l j x)

variable {a l j i : ℕ} {p : Source} {h : History} {v w x : Word}

theorem binary_view (seen : Labelled a l p v w)
    (silent : ∀ i, i<sites a → bit (v.take (names a)) (startT a i+1)=false) :
    inspectTarget a l p w = view a v := by
  obtain ⟨sz,e⟩ := reconstruct seen.valid
  unfold inspectTarget view target
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have z := target_reading lt sz 1
  rw [e,target_read lt,silent i lt] at z
  rw [Bool.eq_iff_iff,seen.literal _ (target_in lt (by decide)),z]
  cases bit (v.take (names a)) (startT a i) <;> decide

theorem earlier_signed (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (lt : j<l) (ok : OpenAt p.1 h x) :
    Match a l p h j (earlier a l p j x) ∧
      bit (earlier a l p j x) (location a l p (releaseKey j))=false ∧
      inspectTarget a l p (earlier a l p j x)=x := by
  have ex := emitted (j:=j) shape d legal ok (.inl lt)
  have seen := fills shape d ex.rows
  refine ⟨(seen.same d legal).mpr ex,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    exact (one_omission d lt lt).mp ((seen.literal _ (release_in d lt)).mp hit) rfl
  · have silent : ∀ i, i<sites a → bit ((emit a l j x).take (names a)) (startT a i+1)=false := by
      intro i hi
      rw [emit,after_rails (lift_size d.pos)]
      exact lift_second (i:=sites a+i) (by omega)
    exact (binary_view seen silent).trans (emit_view d.pos (ok.1.trans d.square) ..)

theorem final_signed (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) (ok : Match a l p h l w) :
    Target p h (inspectTarget a l p w) := by
  obtain ⟨v,seen⟩ := ok.printed.readings
  have has := (seen.same d legal).mp ok
  have hit := recover_rail seen.valid (print_sizes shape d.square d.pos).2
  have e := reconstruct seen.valid
  have req : clear (v.take (names a)) l := by
    apply (clean_iff d e.1).mp
    rw [e.2]
    exact fun _ hi => has.zeros _ hi hi.ne
  rw [binary_view seen (recover_true shape d.square d.pos d.positive hit req).2]
  exact witness_true shape d legal has

theorem final_same (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) :
    Target p h x ↔ ∃ w, Match a l p h l w ∧ inspectTarget a l p w=x := by
  constructor
  · intro good
    have v := emitted (j:=l) shape d legal good.1 (.inr good.2)
    have signed := ((fills shape d v.rows).same d legal).mpr v
    refine ⟨_,signed,?_⟩
    have silent : ∀ i, i<sites a → bit ((emit a l l x).take (names a)) (startT a i+1)=false := by
      intro i hi
      rw [emit,after_rails (lift_size d.pos)]
      exact lift_second (i:=sites a+i) (by omega)
    exact (binary_view (fills shape d v.rows) silent).trans
      (emit_view d.pos (good.1.1.trans d.square) ..)
  · rintro ⟨_,ok,rfl⟩
    exact final_signed shape d legal ok

#print axioms final_same
#print axioms earlier_signed
end SafeFind.Print
