import SafeFindTable

/-! Exact projection before any truncation. The diagonal matters:
a domain containing two candidate bits can be empty even at width one. -/
namespace SafeFind

variable {n : ℕ} {w : Word} {t : Table}

theorem bit_before {i : ℕ} (h : i < w.length) (b : Bool) :
    bit (w ++ [b]) i = bit w i := by
  simp only [bit,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem bit_end (w : Word) (b : Bool) : bit (w ++ [b]) w.length = b := by
  simp [bit,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem Joint.back {b : Bool} (h : Joint (n+1) t (w++[b])) :
    Joint n (hide n t) w := by
  have len : w.length = n := by simpa using h.1
  have last : bit (w++[b]) n = b := len ▸ bit_end w b
  have before (i : ℕ) (hi : i<n) : bit (w++[b]) i = bit w i :=
    bit_before (len.symm ▸ hi) b
  have pass (i : ℕ) (hi : i<n) : attach n t b i (bit w i) = true := by
    have e := h.2 n (by omega) n (by omega)
    have f := h.2 i (by omega) n (by omega)
    have g := h.2 n (by omega) i (by omega)
    rw [last] at e
    rw [last,before i hi] at f g
    simp [attach,e,f,g]
  refine ⟨len,fun i hi j hj => (hide_iff hi hj ..).mpr ⟨?_,b,pass i hi,pass j hj⟩⟩
  have z := h.2 i (by omega) j (by omega)
  rwa [before i hi,before j hj] at z

theorem common_bit (P : ℕ → Bool → Prop)
    (h : ∀ i, i<n → ∀ j, j<n → ∃ b, P i b ∧ P j b) :
    ∃ b, ∀ i, i<n → P i b := by
  by_cases neg : ∀ i, i<n → P i false
  · exact ⟨false,neg⟩
  push_neg at neg
  obtain ⟨i,hi,bad⟩ := neg
  refine ⟨true,?_⟩
  intro j hj
  obtain ⟨b,hb,kb⟩ := h i hi j hj
  cases b
  · contradiction
  · exact kb

/-- At positive projected width, every retained row really grows.
When n=0 no ordered pair remains to record a contradiction. The first
extension is explicitly tested instead. -/
theorem Joint.forth (pos : 0 < n) (h : Joint n (hide n t) w) :
    ∃ b, Joint (n+1) t (w++[b]) := by
  obtain ⟨b,hb⟩ := common_bit (n:=n) (fun i b => attach n t b i (bit w i) = true)
    (fun i hi j hj => ((hide_iff hi hj ..).mp (h.2 i hi j hj)).2)
  have last : bit (w++[b]) n = b := h.1 ▸ bit_end w b
  have before (i : ℕ) (hi : i<n) := bit_before (w:=w) (i:=i) (h.1.symm ▸ hi) b
  simp only [attach,Bool.and_eq_true] at hb
  refine ⟨b,by simp [h.1],?_⟩
  intro i hi j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with c|rfl
  · rw [before i a,before j c]
    exact ((hide_iff a c ..).mp (h.2 i a j c)).1
  · rw [before i a,last]
    exact (hb i a).1.2
  · rw [last,before j c]
    exact (hb j c).2
  · rw [last]
    exact (hb 0 pos).1.1

theorem split_word (h : Joint (n+1) t w) :
    ∃ v b, w = v ++ [b] ∧ Joint n (hide n t) v := by
  have hw : w ≠ [] := by
    intro eq
    simpa [eq] using h.1
  obtain e := List.dropLast_append_getLast hw
  exact ⟨_,_,e.symm,Joint.back (t:=t) (by rwa [e])⟩

#print axioms Joint.forth
#print axioms Joint.back

end SafeFind
