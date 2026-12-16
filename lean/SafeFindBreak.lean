import SafeFindExactRun
import SafeFindHandoff

namespace SafeFind.Trace
open Strip Print

def Remaining (p : Source) (h : History) :=
  ∃ w, Match (grid p.1) (releases p.1) p h (releases p.1) w

def Correct (send : Display) (c : Machine.Table) (clock : Bound)
    (p : Source) (h : History) (r : Bank) (g : Graph) :=
  let tape := send (p,h,r,g)
  ∃ t b, t ≤ clock.eval tape.length ∧ (Machine.run c tape t).1 = 0 ∧
    (Machine.run c tape t).2.2 = serialize (b : Ban) ∧
    b.1 ∈ g ∧ Remaining p (h++[b])

/-- Only the on-path calls, with their actual earlier words and
the same display, finite machine and clock throughout. -/
def Required (S D : Schedule) (send : Display) (c : Machine.Table) (clock : Bound)
    (p : Source) :=
  ∀ i h r g, Asked S D (reader send c clock) p i h r g →
    Ready (S p.1) (D p.1) p h r g →
    CertifiedBank (grid p.1) (releases p.1) p h r → Remaining p h →
    Correct send c clock p h r g

variable {S D : Schedule} {send : Display} {c : Machine.Table} {clock : Bound}
  {p : Source} {h : History} {r : Bank} {g : Graph} {x : Word} {b : Ban}

theorem remaining (shape : Padding.Shape p) (ok : InRange p.1 h) :
    Remaining p h ↔ Live p h := by
  have lay := square_layout shape
  exact (realizes shape lay ok).trans (admits_iff shape lay ok)

theorem parsed {n : ℕ} (ok : parse n x = [b]) :
    x = serialize b := by
  have mem : b ∈ parse n x := by simp [ok]
  exact ((Machine.equal_iff ..).mp (List.mem_filter.mp (List.mem_of_mem_take mem)).2).symm

theorem in_time {n : ℕ} (ok : parse n (Machine.call c clock x) = [b]) :
    ∃ t, t ≤ clock.eval x.length ∧ (Machine.run c x t).1=0 ∧
       (Machine.run c x t).2.2 = serialize b := by
  let t := clock.eval x.length
  by_cases halt : (Machine.run c x t).1 = 0
  · refine ⟨_,le_refl _,halt,?_⟩
    rw [Machine.response c clock x le_rfl halt] at ok
    exact parsed ok
  · have none : Machine.call c clock x = [] := by
      simp [Machine.call,Machine.extract,t] at halt ⊢
      exact fun e => (halt e).elim
    simp [none] at ok

theorem correct_iff (shape : Padding.Shape p) (ok : Ready (S p.1) (D p.1) p h r g) :
    Correct send c clock p h r g ↔ Keeps p h g (reader send c clock (p,h,r,g)) := by
  constructor
  · rintro ⟨t,b,cap,halt,read,mem,more⟩
    have pair := (ok.full mem).1
    exact ⟨b,by
      unfold reader
      rw [Machine.response _ _ _ cap halt,read]
      exact parse_ok pair,mem,(remaining shape (next_range (p:=p) ok.legal.1 pair)).mp more⟩
  · rintro ⟨b,reply,mem,more⟩
    obtain ⟨t,cap,halt,read⟩ := in_time reply
    exact ⟨_,b,cap,halt,read,mem,(remaining shape
      (next_range (p:=p) ok.legal.1 (ok.full mem).1)).mpr more⟩

theorem required_iff (shape : Padding.Shape p) (pos : 0<S p.1) :
    Required S D send c clock p ↔ Along S D (reader send c clock) p := by
  constructor
  · intro hyp i h r g ask live
    have ready := (ask.shape pos).2.2
    exact (correct_iff shape ready).mp (hyp i h r g ask ready
      (valid_book shape (square_layout shape) ready) ((remaining shape ready.legal.1).mpr live))
  · intro along i h r g ask ready _ active
    exact (correct_iff shape ready).mpr
      (along i _ _ _ ask ((remaining shape ready.legal.1).mp active))

theorem first_fault (shape : Padding.Shape p) (pos : 0<S p.1) (start : Remaining p [])
    (none : solve S D (reader send c clock) p=[]) :
    ∃ i h r g, Asked S D (reader send c clock) p i h r g ∧
      i < p.1.choose 2 ∧ h.length = i ∧ Ready (S p.1) (D p.1) p h r g ∧
      CertifiedBank (grid p.1) (releases p.1) p h r ∧ Remaining p h ∧
      (∀ j < i, Paid S D (reader send c clock) p j) ∧ ¬Correct send c clock p h r g := by
  obtain ⟨i,h,r,g,ask,lt,live,all,bad⟩ := failure pos
    ((remaining shape (by simp [InRange])).mp start) none
  obtain ⟨_,len,ready⟩ := ask.shape pos
  exact ⟨i,h,r,g,ask,lt,len,ready,valid_book shape (square_layout shape) ready,
    (remaining shape ready.legal.1).mpr live,all,fun yes => bad ((correct_iff shape ready).mp yes)⟩

#print axioms required_iff
#print axioms first_fault
end SafeFind.Trace
