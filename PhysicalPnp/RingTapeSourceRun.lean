import PhysicalPnp.RingTapeSourceClock

/-! A materialized-register interpreter for inspecting the instructions of the
dense source writer. It caches all fourteen cursor positions after each step.
Its output agrees with the fresh tape of the separately verified ordinary
head, including when the first pass replaces the input by a contradiction. -/
namespace PhysicalPnp.RingTapeSource.Machine
open HistoryWriter.Stream RingTape

private def index : Reg→Fin 14
  | .ptr .outer=>0 | .ptr .candidate=>1 | .ptr .later=>2 | .tick=>3
  | .left=>4 | .right=>5 | .lbit=>6 | .rbit=>7 | .equal=>8 | .syntax=>9
  | .flag=>10 | .found=>11 | .blocked=>12 | .zero=>13

private def cache (b : Bank Reg) : Bank Reg :=
  let rs : Vector ℕ 14 := #v[b.reg (.ptr .outer),b.reg (.ptr .candidate),b.reg (.ptr .later),b.reg .tick,
    b.reg .left,b.reg .right,b.reg .lbit,b.reg .rbit,b.reg .equal,b.reg .syntax,
    b.reg .flag,b.reg .found,b.reg .blocked,b.reg .zero]
  ⟨fun r=>rs.get (index r),b.out⟩

private theorem cached (b : Bank Reg) : cache b=b := by
  apply bank_eq (a:=cache b) (b:=b) _ rfl
  rintro (p|_|_|_|_|_|_|_|_|_|_|_)
  · cases p <;> rfl
  all_goals rfl

def simulate (G : Graph Reg Q) (x : Word) : ℕ→Option Q→Bank Reg→Option Q×Bank Reg
  | 0,q,b => (q,b)
  | _+1,none,b => (none,b)
  | t+1,some q,b => let (p,c):=next x b (G q); simulate G x t p (cache c)

theorem simulate_eq (G : Graph Reg Q) (x : Word) (t : ℕ) (q : Option Q) (b : Bank Reg) :
    simulate G x t q b=eval G x t q b := by
  induction t generalizing q b with
  | zero => rfl
  | succ t ih => cases q <;> simp only [simulate,eval,cached,ih]

private theorem after_path {G : Graph Reg Q} {x : Word} {q p : Option Q} {b c : Bank Reg} {t : ℕ}
    (h : Path G x q b t p c) (k : ℕ) : eval G x (t+k) q b=eval G x k p c := by
  induction h with
  | nil => simp
  | step h ih => simpa only [Nat.succ_add,eval] using ih

def inspect (x : Word) : Word :=
  let w:=normalize x
  (simulate writer.code w (ticks w.length) writer.entry (zero Reg)).2.out

theorem inspect_correct (x : Word) : inspect x=render (WiringSATTriples.source x).formula := by
  let w:=normalize x
  obtain ⟨t,ht,h⟩:=writer.executes w (zero Reg)
  rw [instruction_bound] at ht
  have tail:=after_path h (ticks w.length-t)
  rw [Nat.add_sub_of_le ht] at tail
  have halt : ∀k,eval writer.code w k none (writer.run w (zero Reg))=(none,writer.run w (zero Reg)) := by
    intro k;cases k <;> rfl
  change (simulate writer.code w (ticks w.length) writer.entry (zero Reg)).2.out=_
  rw [simulate_eq,tail,halt]
  exact (writer_output w).trans (packedBytes_eq x)

end PhysicalPnp.RingTapeSource.Machine
