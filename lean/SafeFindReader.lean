import SafeFindSearch
import SafeFindClockCost

/-!
Exact output convention. Return only a single valid, canonically encoded
ban. Wrong order, repeated name, trailing bits, and timeout all fail.
The graph eligibility check remains a separate step.
-/
namespace SafeFind

def candidates (n : ℕ) : Reply :=
  (edges n).flatMap fun e => inks.map fun p => (e,p)

def parse (n : ℕ) (x : Word) :=
  ((candidates n).filter fun b => Machine.equal (serialize b) x).take 1

variable {n : ℕ} {b : Ban} {x : Word}

@[simp] theorem in_candidates : b ∈ candidates n ↔ Valid n b.1 := by
  rcases b with ⟨e,p⟩
  simp only [candidates,List.mem_flatMap,List.mem_map,mem_inks,mem_edges,
    Prod.mk.injEq,true_and,exists_eq_right,and_true]

theorem parse_ok (h : Valid n b.1) : parse n (serialize b) = [b] := by
  let l := (candidates n).filter fun z => Machine.equal (serialize z) (serialize b)
  have mem : b ∈ l := List.mem_filter.mpr ⟨in_candidates.mpr h,(Machine.equal_iff ..).mpr rfl⟩
  have hne : l ≠ [] := by intro e; simp [e] at mem
  obtain ⟨z,r,e⟩ := List.exists_cons_of_ne_nil hne
  have first : z ∈ l := by rw [e]; simp
  have ser := (Machine.equal_iff ..).mp (List.mem_filter.mp first).2
  change l.take 1 = _
  rw [e,serial_inj ser]
  rfl

theorem parse_reject (bad : ¬∃ b : Ban, Valid n b.1 ∧ x = serialize b) :
    parse n x = [] := by
  have t : ((candidates n).filter fun b => Machine.equal (serialize b) x) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro b mem
    obtain ⟨h,ser⟩ := List.mem_filter.mp mem
    exact bad ⟨b,in_candidates.mp h,((Machine.equal_iff ..).mp ser).symm⟩
  simp [parse,t]

@[simp] theorem parse_timeout (n : ℕ) : parse n [] = [] := by
  apply parse_reject
  rintro ⟨⟨⟨i,j⟩,u,v⟩,_,eq⟩
  simp [put_pair,put_bit,put_num] at eq

theorem candidates.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => candidates (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => candidates p) ?_ hx1
  unfold candidates
  find_prog

theorem parse.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => parse (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Word => parse p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold parse
  find_prog

abbrev Display := Query → Word

/-- Input data are written by display, a fixed public program. -/
def reader (display : Display) (c : Machine.Table) (clock : Bound) : Rule :=
  fun q => parse q.1.1 (Machine.call c clock (display q))

theorem reader_code {display : Display} (hd : Prog display) (c : Machine.Table) (clock : Bound) :
    Prog (reader display c clock) :=
  parse.program (Prog.left (Prog.left Prog.same)) (Prog.seq (Machine.call_code c clock) hd)

def AnswersAt (S D : Schedule) (display : Display) (c : Machine.Table) (clock : Bound)
    (p : Source) :=
  ∀ h r g, Ready (S p.1) (D p.1) p h r g → Live p h →
    let tape := display (p,h,r,g)
    ∃ t b, t ≤ clock.eval tape.length ∧ (Machine.run c tape t).1 = 0 ∧
      (Machine.run c tape t).2.2 = serialize (b : Ban) ∧ b.1 ∈ g ∧ Avoid p h b

def Answers (S D : Schedule) (display : Display) (c : Machine.Table) (clock : Bound) :=
  ∀ p, AnswersAt S D display c clock p

theorem safe_at {p : Source} {S D : Schedule} {display : Display} {c : Machine.Table} {clock : Bound}
    (hyp : AnswersAt S D display c clock p) : SafeAt S D (reader display c clock) p := by
  intro h r g ready live
  obtain ⟨t,b,cap,halt,read,mem,sound⟩ := hyp h r g ready live
  exact ⟨b, by
    unfold reader
    rw [Machine.response _ _ _ cap halt,read]
    exact parse_ok (ready.full mem).1,mem,sound⟩

theorem safe_reader {S D : Schedule} {display : Display} {c : Machine.Table} {clock : Bound}
    (hyp : Answers S D display c clock) : Safe S D (reader display c clock) :=
  fun p => safe_at (hyp p)

/-- The clock and code are fixed before the source. No constraint is
placed on the machine's behaviour off the live domain. -/
theorem fromClock (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0 < S n)
    (display : Display) (showData : Prog display) (c : Machine.Table) (clock : Bound) :
    ∃ solver : Source → Answer, ∃ fee : Source → ℕ, ∃ b : Bound,
      Plan solver fee ∧ (∀ p, fee p + wt (solver p) ≤ b.eval (wt p)) ∧
      (∀ p, Checked p (solver p)) ∧
      (∀ p, (¬∃ w, Good p w) → solver p = []) ∧
      (Answers S D display c clock → ∀ p, (∃ w, Good p w) → ∃ w ∈ solver p, Good p w) := by
  obtain ⟨f,t,b,prog,poly,check,no,yes⟩ := verifiedSearch _ S D
    (reader_code showData c clock) cs cd hd pos
  exact ⟨f,t,b,prog,poly,check,no,fun ans => yes (safe_reader ans)⟩

#print axioms fromClock
end SafeFind
