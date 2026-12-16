import SafeFindPortfolio

/-! Clocked public service on the earlier physical words. Its only
output is the identity of one prohibition. The same proof works with
any other uniformly prepared representation, via the send parameter. -/
namespace SafeFind.Print
open Strip

def Service (S D : Schedule) (send : Display) (c : Machine.Table) (clock : Bound) :=
  ∀ p, Padding.Shape p →
  let a := grid p.1
  let l := releases p.1
  ∀ h r g, Ready (S p.1) (D p.1) p h r g → CertifiedBank a l p h r →
    (∃ w, Match a l p h l w) →
    let input := send (p,h,r,g)
    ∃ t b, t ≤ clock.eval input.length ∧ (Machine.run c input t).1=0 ∧
      (Machine.run c input t).2.2 = serialize (b : Ban) ∧ b.1∈g ∧
      ∃ w, Match a l p (h++[b]) l w

theorem service_iff (S D : Schedule) (send : Display) (c : Machine.Table) (clock : Bound) :
    Service S D send c clock ↔ OnSquares S D send c clock := by
  rw [← promise_iff]
  constructor
  · intro serve p shape a l h r g go _ adm
    have lay := square_layout shape
    obtain ⟨t,b,w,halt,reply,mem,safe⟩ := serve p shape h r g go
      (valid_book shape lay go) ((realizes shape lay go.legal.1).mpr adm)
    have legal := next_range (p:=p) go.legal.1 (b:=b) (go.full mem).1
    exact ⟨t,b,w,halt,reply,mem,(realizes shape lay legal).mp safe⟩
  · intro serve p shape a l h r g go _ adm
    have lay := square_layout shape
    obtain ⟨t,b,w,halt,reply,mem,safe⟩ := serve p shape h r g go
      (displayed shape lay go) ((realizes shape lay go.legal.1).mp adm)
    have legal := next_range (p:=p) go.legal.1 (b:=b) (go.full mem).1
    exact ⟨t,b,w,halt,reply,mem,(realizes shape lay legal).mpr safe⟩

/-- Earlier signed words are included in full. Success requires no
correctness premise on dead calls, termination there or detection of
a dead input by the service. -/
theorem fromSigned (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n)
    (c : Machine.Table) (clock : Bound) :
    ∃ solver : Source → Answer, ∃ fee : Source → ℕ, ∃ b : Bound,
      Plan solver fee ∧ (∀ p, fee p + wt (solver p) ≤ b.eval (wt p)) ∧
      (∀ p, Checked p (solver p)) ∧
      (∀ p, (¬∃ w, Good p w) → solver p = []) ∧
      (Service S D deliver c clock → ∀ p, (∃ w, Good p w) → ∃ w ∈ solver p, Good p w) := by
  rw [service_iff]
  exact fromSquares S D cs cd hd pos deliver deliver_code c clock

#print axioms service_iff
#print axioms fromSigned
end SafeFind.Print
