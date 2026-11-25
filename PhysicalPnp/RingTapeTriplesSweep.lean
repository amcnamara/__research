import PhysicalPnp.RingTapeTriplesBurst
import PhysicalPnp.RingTapePacketsRender

/-! A finite automaton may call a fixed cursor subprogram after each input
bit. The reading cursor advances exactly once per byte. Every call returns
to the state prescribed by the finite transition table. -/
namespace PhysicalPnp.RingTape
open HistoryWriter.Stream
variable {R Q : Type} [DecidableEq R]

namespace Sweep

abbrev Actions (Q R : Type) [DecidableEq R] := Q → Bool → Program R

def scan (r : R) (step : Q→Bool→Q) (op : Actions Q R) (w : Word) :
    Word → Q → Bank R → Q × Bank R
  | [],q,s => (q,s)
  | b::bs,q,s => scan r step op w bs (step q b)
    ((op q b).run w (HistoryWriter.Stream.set s r (s.reg r+1)))

theorem scan_append (r : R) (step : Q→Bool→Q) (op : Actions Q R)
    (w a b : Word) (q : Q) (s : Bank R) :
    scan r step op w (a++b) q s=
      let u:=scan r step op w a q s; scan r step op w b u.1 u.2 := by
  induction a generalizing q s with
  | nil => rfl
  | cons b bs ih => exact ih _ _

private abbrev Label (op : Actions Q R) := (Unit ⊕ Q) ⊕ ((k : Q × Bool) × (op k.1 k.2).Label)

private def resume (step : Q→Bool→Q) (op : Actions Q R) (q : Q) (b : Bool) :
    Option (op q b).Label → Option (Label op)
  | none => some (.inl (.inr (step q b)))
  | some k => some (.inr ⟨(q,b),k⟩)

private def code (r : R) (q₀ : Q) (step : Q→Bool→Q) (op : Actions Q R) : Graph R (Label op)
  | .inl (.inl ()) => .point r (fun _ => .reset (some (.inl (.inr q₀))))
  | .inl (.inr q) => .point r (fun v => match v.raw with
    | .bit b => .bump (resume step op q b (op q b).entry)
    | _ => .stay none)
  | .inr ⟨(q,b),k⟩ => ((op q b).code k).map (resume step op q b)

private def budget (op : Actions Q R) : List Q → Budget
  | [] => 0
  | q::qs => (op q false).clock+(op q true).clock+budget op qs

private theorem budget_ge (op : Actions Q R) (qs : List Q) (q : Q) (b : Bool)
    (h : q∈qs) (L : ℕ) : (op q b).clock.eval L≤(budget op qs).eval L := by
  induction qs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons t ts ih =>
    simp only [budget,Budget.add_value]
    rcases List.mem_cons.mp h with rfl|hh
    · cases b <;> omega
    · have := ih hh; omega

private theorem traversal (r : R) (q₀ : Q) (step : Q→Bool→Q) (op : Actions Q R)
    (safe : ∀ q b,r∉(op q b).changed) (qs : List Q) (cover : ∀q,q∈qs)
    (front xs : Word) (q : Q) (s : Bank R) (here : s.reg r=front.length) :
    ∃t≤1+xs.length*((budget op qs).eval (front++xs).length+1),
      Path (code r q₀ step op) (front++xs) (some (.inl (.inr q))) s t none
        (scan r step op (front++xs) xs q s).2 := by
  induction xs generalizing front q s with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simp only [List.append_nil,scan]
    apply Path.step
    have h : (view front s r).raw=.delimiter := by
      change layout front [] (s.reg r : ℤ)=.delimiter; rw [here];exact RingTapePackets.Native.mark_end _
    simpa only [code,next,h] using Path.nil (G:=code r q₀ step op) (x:=front) none s
  | cons b bs ih =>
    let w := front++b::bs
    let u := HistoryWriter.Stream.set s r (s.reg r+1)
    let v := (op q b).run w u
    have pointer : v.reg r=(front++[b]).length := by
      change ((op q b).run w u).reg r=_
      rw [(op q b).keeps w u r (safe q b)]
      simp [u,HistoryWriter.Stream.set,here]
    obtain ⟨t,ht,p⟩ := (op q b).executes w u
    have enter := p.rename (F:=code r q₀ step op) (fun k => Sum.inr ⟨(q,b),k⟩)
      (resume step op q b) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨z,hz,tail⟩ := ih (front++[b]) (step q b) v pointer
    have whole : (front++[b])++bs=w := by simp [w]
    rw [whole] at hz tail
    have stages := enter.append tail
    have read : (view w s r).raw=.bit b := by
      change layout w [] (s.reg r : ℤ)=_; rw [here];exact RingTapePackets.Native.mark_bit ..
    refine ⟨(t+z)+1,?_,?_⟩
    · have le := (ht.trans (budget_ge op qs q b (cover q) w.length))
      change z≤1+bs.length*((budget op qs).eval w.length+1) at hz
      change _ ≤ 1+(bs.length+1)*((budget op qs).eval w.length+1)
      rw [Nat.add_mul,one_mul];omega
    · change Path _ w _ _ _ _ (scan r step op w (b::bs) q s).2
      apply Path.step
      simpa only [code,next,read,scan] using stages

def program [Fintype Q] (r : R) (q₀ : Q) (step : Q→Bool→Q) (op : Actions Q R)
    (safe : ∀q b,r∉(op q b).changed) (qs : List Q) (cover : ∀q,q∈qs)
    (registers : List R) (allRegs : ∀i,i∈registers) : Program R where
  Label := Label op
  finiteLabel := by
    letI (k : Q×Bool) : Fintype ((op k.1 k.2).Label) := (op k.1 k.2).finiteLabel
    infer_instance
  code := code r q₀ step op
  entry := some (.inl (.inl ()))
  run w s := (scan r step op w w q₀ (HistoryWriter.Stream.set s r 0)).2
  clock := 2+Budget.input*(budget op qs+1)
  changed := registers
  keeps := fun _ _ i h => False.elim (h (allRegs i))
  executes w s := by
    let u := HistoryWriter.Stream.set s r 0
    have at0 : u.reg r=([] : Word).length := by simp [u,HistoryWriter.Stream.set]
    obtain ⟨t,ht,h⟩ := traversal r q₀ step op safe qs cover [] w q₀ u at0
    simp only [List.nil_append] at ht h
    refine ⟨t+1,?_,Path.step h⟩
    simp only [Budget.add_value,Budget.numeral,Budget.mul_value,Budget.eval]; omega

end Sweep
end PhysicalPnp.RingTape
