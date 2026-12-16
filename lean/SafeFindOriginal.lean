import SafeFindPullback

namespace SafeFind

def properNames (p : Source) :=
  p.2.all fun l => l.all fun u => decide (u.1 < p.1)

theorem names_iff (p : Source) : properNames p = true ↔ Well p := by
  simp only [properNames,Well,List.all_eq_true,decide_eq_true_eq]

def original (f : Source → Answer) (p : Source) :=
  if properNames p then Padding.recover f p else []

theorem original_code {f : Source → Answer} (m : Prog f) : Prog (original f) := by
  exact Prog.test (p:=properNames) (by unfold properNames; find_prog)
    (Padding.recover_code m) Prog.lit

theorem original_checked (f : Source → Answer) (p : Source) :
    Checked p (original f p) := by
  unfold original
  split
  · exact verify_checked ..
  · simp [Checked]

theorem original_no (f : Source → Answer) (p : Source) (no : ¬∃ w, Good p w) :
    original f p = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr fun w h =>
    no ⟨w,(original_checked f p).2 w h⟩

def OnSquares (S D : Schedule) (display : Display) (c : Machine.Table) (clock : Bound) :=
  ∀ q, Padding.Shape q → AnswersAt S D display c clock q

theorem original_yes {S D : Schedule} (pos : ∀ n, 0<S n)
    {display : Display} {c : Machine.Table} {clock : Bound}
    (service : OnSquares S D display c clock)
    (p : Source) (yes : ∃ w, Good p w) :
    ∃ w ∈ original (solve S D (reader display c clock)) p, Good p w := by
  obtain ⟨w,good⟩ := yes
  have names := good.2.1
  rw [original,if_pos ((names_iff p).mpr names)]
  have ans := service (Padding.pack p) (Padding.packed_shape names)
  exact Padding.recovered ⟨w,good⟩
    (succeeds_at (pos _) (safe_at ans) ⟨_,Padding.pad_good good⟩)

/-- Only instances in the indicated square family require any guarantee
on the service. The polynomial, check and NO rejection hold everywhere. -/
theorem fromSquares (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n)
    (display : Display) (printed : Prog display) (c : Machine.Table) (clock : Bound) :
    ∃ solver : Source → Answer, ∃ fee : Source → ℕ, ∃ b : Bound,
      Plan solver fee ∧ (∀ p, fee p + wt (solver p) ≤ b.eval (wt p)) ∧
      (∀ p, Checked p (solver p)) ∧
      (∀ p, (¬∃ w, Good p w) → solver p = []) ∧
      (OnSquares S D display c clock → ∀ p, (∃ w, Good p w) → ∃ w ∈ solver p, Good p w) := by
  obtain ⟨t,h⟩ := original_code (search_code (reader_code printed c clock) cs cd hd pos)
  obtain ⟨b,w⟩ := h.polynomial
  exact ⟨_,t,b,h,w,original_checked _,original_no _,fun service => original_yes pos service⟩

#print axioms fromSquares
end SafeFind
