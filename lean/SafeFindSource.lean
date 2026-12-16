import SafeFindTerminal
import SafeFindCoreCost

/-! The whole signed source CNF is public. A literal (i,b) asks for b
at zero-based address i. Repeated names, empty clauses, no clauses and
width zero are allowed. Out-of-range names result in rejection. -/
namespace SafeFind

abbrev Literal := ℕ × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause
abbrev Source := ℕ × Formula
abbrev Answer := List Word

def Well (p : Source) := ∀ l ∈ p.2, ∀ u ∈ l, u.1 < p.1

def Good (p : Source) (w : Word) :=
  w.length = p.1 ∧ Well p ∧ ∀ l ∈ p.2, ∃ u ∈ l, bit w u.1 = u.2

def Target (p : Source) (h : History) (w : Word) := OpenAt p.1 h w ∧ Good p w

def Live (p : Source) (h : History) := ∃ w, Target p h w

def accept (p : Source) (w : Word) :=
  (w.length == p.1) &&
    (p.2.all fun l => l.all fun u => decide (u.1 < p.1)) &&
    (p.2.all fun l => l.any fun u => bit w u.1 == u.2)

def verify (p : Source) (l : List Word) := (l.filter (accept p)).take 1

def Checked (p : Source) (a : Answer) := a.length ≤ 1 ∧ ∀ w ∈ a, Good p w

variable {p : Source} {h : History}

@[simp] theorem accept_iff (p : Source) (w : Word) : accept p w = true ↔ Good p w := by
  simp only [accept,Good,Well,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc]

@[simp] theorem live_start : Live p [] ↔ ∃ w, Good p w := by
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,⟨hw.1,by simp⟩,hw⟩

theorem verify_checked (p : Source) (l : List Word) : Checked p (verify p l) := by
  refine ⟨by simp [verify],?_⟩
  intro w hw
  exact (accept_iff ..).mp (List.mem_filter.mp (List.mem_of_mem_take hw)).2

theorem verify_hit {l : List Word} {w : Word} (hw : w ∈ l) (good : Good p w) :
    verify p l ≠ [] := by
  have mem : w ∈ l.filter (accept p) := List.mem_filter.mpr ⟨hw,(accept_iff ..).mpr good⟩
  intro z
  unfold verify at z
  have len := congrArg List.length z
  rw [List.length_take,List.length_nil] at len
  have := List.length_pos_of_mem mem
  omega

theorem accept.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => accept (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × Word => accept p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold accept
  find_prog

theorem verify.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → List Word}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => verify (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × List Word => verify p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold verify
  find_prog

end SafeFind
