import PhysicalPnp.FixedSearchPrefixEncoding

/-!
# A native prefix comparison in front of the binary SAT verifier

The certificate cursor first seeks the tape delimiter. A second cursor
reads the framed public prefix while the first compares its digits with
the actual witness. At the prefix terminator every cursor is moved to the
start of the unchanged raw file. The existing SAT program then sees its
usual file, delimiter and full mask on the original tape.
-/

namespace PhysicalPnp.FixedSearchPrefix

open BinarySATWindows (window update Runs)
open BinarySATProgram (Reg word)
open BinarySATCursors (Streams raw)
open BinarySATVerifier (accepts ticks)

inductive Phase | locate | compare | verify (q : BinarySATProgram.Mode) deriving Fintype

private def seek : BinarySATWindows.Change Reg := fun r => (r, if r=.cert then .one else .stay)
private def advance : BinarySATWindows.Change Reg :=
  fun r => (r, if r=.origin then .two else if r=.cert then .one else .stay)
private def handoff : BinarySATWindows.Change Reg := fun _ => (.origin,.one)

def program : BinarySATWindows.Program Reg Phase where
  start := .locate
  act
    | .locate,h => match (h .cert).1 with
      | .bit _ => .next .locate seek
      | .delimiter => .next .compare seek
      | .blank => .stop false
    | .compare,h => match h .origin with
      | (.bit false,_) => .next (.verify .seek) handoff
      | (.bit true,.bit b) =>
        if (h .cert).1 = .bit b then .next .compare advance else .stop false
      | _ => .stop false
    | .verify q,h => match BinarySATProgram.program.act q h with
      | .stop b => .stop b
      | .next p f => .next (.verify p) f

def answer (u mask rest : Word) : Bool := match parse u with
  | none => false
  | some (x,p) => p.isPrefixOf rest && accepts x mask

def check (u mask : Word) := answer u mask mask

private theorem missing (b : Bool) (u mask : Word) : answer (true::b::u) mask [] = false := by
  cases h : parse u with
  | none => simp [answer, parse, h]
  | some z => rcases z with ⟨x,p⟩; simp [answer, parse, h]

private theorem compare_bit (b v : Bool) (u mask rest : Word) :
    answer (true::b::u) mask (v::rest) = if v=b then answer u mask rest else false := by
  cases h : parse u with
  | none => simp [answer, parse, h]
  | some z =>
    rcases z with ⟨x,p⟩
    cases b <;> cases v <;> simp [answer, parse, h, List.isPrefixOf_cons₂]

private theorem lift_run {q : BinarySATProgram.Mode} {st : Streams Reg} {t : ℕ} {v : Bool}
    (run : Runs BinarySATProgram.program q st t v) : Runs program (.verify q) st t v := by
  induction run with
  | halt action => exact .halt (by simp only [program, action])
  | next action _ ih => exact .next (by simp only [program, action]) ih

private theorem ticks_mono : Monotone ticks := by
  intro a b le
  unfold ticks BinarySATVerifier.outerTicks BinarySATVerifier.pairTicks
  gcongr

private theorem compare_run (n : ℕ) (u mask rest : Word) (st : Streams Reg)
    (bounded : u.length ≤ n) (source : st .origin = raw u mask) (witness : st .cert = word rest) :
    ∃ t ≤ u.length+1+ticks n, Runs program .compare st t (answer u mask rest) := by
  induction u using parse.induct generalizing rest st with
  | case1 x =>
    obtain ⟨t,time,sat⟩ := BinarySATVerifier.abstract_run x mask
    have fit : x.length ≤ n := by simp at bounded; omega
    have inTime := time.trans (ticks_mono fit)
    have same : update handoff st = fun _ => raw x mask := by
      funext r
      change (st .origin).tail = raw x mask
      rw [source]
      rfl
    refine ⟨t+1, by simp; omega, .next (q' := .verify .seek) (f := handoff) ?_ ?_⟩
    · simp [program, Function.comp_apply, source, raw, window]
    · rw [same]
      simpa [answer, parse] using lift_run sat
  | case2 b u ih =>
    cases rest with
    | nil =>
      rw [missing]
      exact ⟨1,by simp; omega, .halt (by simp [program, Function.comp_apply, source, witness, raw, window])⟩
    | cons v vs =>
      rw [compare_bit]
      by_cases hit : v=b
      · subst v
        rw [if_pos rfl]
        have nextSource : (update advance st) .origin = raw u mask := by
          change (st .origin).tail.tail = _
          rw [source]
          rfl
        have nextWitness : (update advance st) .cert = word vs := by
          change (st .cert).tail = _
          rw [witness]
          rfl
        obtain ⟨t,time,run⟩ := ih vs (update advance st) (by simp at bounded; omega) nextSource nextWitness
        exact ⟨t+1,by simp; omega, .next (by simp [program, Function.comp_apply, source, witness, raw, window]) run⟩
      · rw [if_neg hit]
        exact ⟨1,by simp; omega, .halt (by simp [program, Function.comp_apply, source, witness, raw, window, hit])⟩
  | case3 u noEnd noBit =>
    have cases : u=[] ∨ u=[true] := by
      cases u with
      | nil => simp
      | cons b tail =>
        cases b with
        | false => exact (noEnd tail rfl).elim
        | true =>
          cases tail with
          | nil => simp
          | cons v vs => exact (noBit v vs rfl).elim
    rcases cases with rfl | rfl
    · exact ⟨1,by simp, .halt (by simp [program, Function.comp_apply, source, raw, window, answer, parse])⟩
    · exact ⟨1,by simp; omega, .halt (by simp [program, Function.comp_apply, source, raw, window, answer, parse])⟩

private theorem locate_run (u mask todo : Word) (st : Streams Reg) (source : st .origin = raw u mask)
    (search : st .cert = raw todo mask) :
    ∃ t ≤ todo.length+1+(u.length+1+ticks u.length), Runs program .locate st t (check u mask) := by
  induction todo generalizing st with
  | nil =>
    have nextSource : (update seek st) .origin = raw u mask := source
    have nextWitness : (update seek st) .cert = word mask := by
      change (st .cert).tail = _
      rw [search]
      rfl
    obtain ⟨t,time,run⟩ := compare_run u.length u mask mask _ le_rfl nextSource nextWitness
    exact ⟨t+1,by simp; omega, .next (by simp [program, Function.comp_apply, search, raw, window]) run⟩
  | cons b bs ih =>
    have nextSearch : (update seek st) .cert = raw bs mask := by
      change (st .cert).tail = _
      rw [search]
      rfl
    obtain ⟨t,time,run⟩ := ih (update seek st) source nextSearch
    exact ⟨t+1,by simp; omega, .next (by simp [program, Function.comp_apply, search, raw, window]) run⟩

/-- This bound counts finite window instructions on the actual query and certificate tape. -/
theorem abstract_run (u mask : Word) : ∃ t ≤ 2*u.length+2+ticks u.length,
    Runs program program.start (fun _ => raw u mask) t (check u mask) := by
  obtain ⟨t,time,run⟩ := locate_run u mask u (fun _ => raw u mask) rfl rfl
  exact ⟨t,by omega,run⟩

noncomputable def verifier : Machine := BinarySATWindows.machine program

noncomputable def clock : Polynomial ℕ :=
  4*(2*Polynomial.X+2+BinarySATMembership.instructionBound)*(2*Polynomial.X+2)

/-- The clock counts transitions of the repository's numerical single-head machine. -/
theorem verifies (u mask : Word) (bounded : mask.length ≤ u.length) :
    (verifier.run (verifier.initial u mask) (clock.eval u.length)).control = .halt (check u mask) := by
  obtain ⟨t,time,run⟩ := abstract_run u mask
  have done := BinarySATWindows.runs program u mask run
  apply verifier.halt_persists _ _ done
  simp only [clock, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
    BinarySATMembership.instructionBound_eval]
  calc
    _ = (4*t)*(u.length+mask.length+2) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 4 time) (by omega)

end PhysicalPnp.FixedSearchPrefix
