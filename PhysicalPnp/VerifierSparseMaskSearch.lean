import PhysicalPnp.VerifierSparseMaskCall

/-! Cost of every clocked SAT call, failed-candidate cleanup, counter carry
and successful full-mask readout, before compilation to native head moves. -/
namespace PhysicalPnp.VerifierSparseMask

open OracleCertificateEnumeration (Reg row edits bit delim)
open OracleCertificateEnumeration.Parallel
open OracleCertificateEnumeration.Stack (Bank)

private theorem successor (s : Word) (j : ℕ) (inside : j+1<2^(s.count true)) :
    increment true (packed s j)=(false,packed s (j+1)) := by
  have info:=overflow (packed s j)
  rw [bump_packed s j (by omega),if_pos inside] at info
  cases h:increment true (packed s j) with
  | mk b ds=>cases b <;> simp_all

private theorem last_row (s : Word) (j : ℕ) (edge : j+1=2^(s.count true)) :
    (increment true (packed s j)).1=true := by
  have info:=overflow (packed s j)
  rw [bump_packed s j (by omega),if_neg (show ¬j+1<2^(s.count true) by omega)] at info
  cases h:increment true (packed s j) with
  | mk b ds=>cases b <;> simp_all

noncomputable def roundCost : Polynomial ℕ := 8*(Polynomial.X+BinarySATMembership.clock+2)

private theorem rounds (x : Word) (j remaining : ℕ) (end_ : j+remaining=2^(count x)) (live : 0<remaining) :
    ∃ endBank, Runs BinarySATMembership.verifier (.inl .maskCopy)
      (bank x.reverse (packed (slots x) j).reverse [] [] [] []) (remaining*roundCost.eval x.length)
      (.inr (first x (slots x) j remaining).isSome) endBank ∧
      Spells endBank ((first x (slots x) j remaining).getD []) := by
  let D:=BinarySATMembership.verifier
  let s:=slots x
  let t:=BinarySATMembership.clock.eval x.length
  have budget : roundCost.eval x.length=8*(x.length+t+2) := by simp [roundCost,t]
  change j+remaining=2^(s.count true) at end_
  induction remaining generalizing j with
  | zero=>omega
  | succ k ih=>
    let ds:=packed s j
    have len : ds.length=x.length := (packed_length ..).trans (VerifierMaskSlots.slot_length ..)
    have check:=BinarySATMembership.verifies x (ds.map flag) (by simp [len])
    let answer:=BinarySATVerifier.accepts x (ds.map flag)
    obtain ⟨l,r,height,ran⟩:=call D x ds t answer check
    have test:=(prepare D x ds).join ran
    by_cases yes:answer=true
    · have happy : BinarySATVerifier.accepts x (mask s j)=true:=yes
      rw [if_pos yes] at test
      obtain ⟨endBank,printed,spells⟩:=report D x ds [] l r
      have path:=test.join printed
      have firstHit : first x (slots x) j (k+1)=some (ds.map flag) := by
        simp only [first,show BinarySATVerifier.accepts x (mask (slots x) j)=true from happy,if_true]
        rfl
      refine ⟨endBank,?_,?_⟩
      · rw [firstHit]; apply path.mono
        rw [show (k+1)*roundCost.eval x.length=k*roundCost.eval x.length+roundCost.eval x.length by ring,
          budget]; omega
      · simpa only [firstHit,Option.getD_some,List.reverse_nil,List.nil_append] using spells
    · have no : answer=false:=Bool.eq_false_iff.mpr yes
      have miss : first x (slots x) j (k+1)=first x (slots x) (j+1) k :=
        if_neg yes
      rw [if_neg yes] at test
      have tidy:=(test.join (clean D x ds l r)).join (advance D x [] ds [] len true)
      simp only [List.append_nil] at tidy
      cases k with
      | zero=>
        have carry : (increment true ds).1=true:=last_row s j (by omega)
        rw [carry] at tidy
        have last : Runs D (.inl (.handoff true)) (bank x.reverse (increment true ds).2.reverse [] [] [] []) 1
            (.inl .erase) (bank x.reverse (increment true ds).2.reverse [] [] [] []) := by sparse_step
        obtain ⟨endBank,finished,empty⟩:=erase D x.reverse (increment true ds).2.reverse
        refine ⟨endBank,?_,?_⟩
        · rw [miss]; apply ((tidy.join last).join finished).mono
          rw [budget]; simp only [List.length_reverse,increment_length,Nat.one_mul]; omega
        · rw [miss]; exact empty
      | succ k=>
        have room : j+1<2^(s.count true) := by omega
        rw [successor s j room] at tidy
        let more:=packed s (j+1)
        have nextRow : Runs D (.inl (.handoff false)) (bank x.reverse more.reverse [] [] [] []) 1
            (.inl .maskCopy) (bank x.reverse more.reverse [] [] [] []) := by sparse_step
        obtain ⟨endBank,later,spells⟩:=ih (j+1) (by omega) (by omega)
        refine ⟨endBank,?_,?_⟩
        · rw [miss]; apply (((tidy.join nextRow).join later).mono)
          rw [show (k+1+1)*roundCost.eval x.length=(k+1)*roundCost.eval x.length+roundCost.eval x.length by ring]
          have cap : x.length+ds.length+2+2*t+(l.length+r.length+1)+(x.length+1)+1≤roundCost.eval x.length := by
            rw [budget]; omega
          omega
        · rwa [miss]

theorem controller (x : Word) :
    ∃ endBank, Runs BinarySATMembership.verifier (.inl .reverse) (bank x.reverse [] [] [] [] [])
      (2*x.length+2+2^(count x)*roundCost.eval x.length) (.inr (result x).isSome) endBank ∧
      Spells endBank ((result x).getD []) := by
  obtain ⟨endBank,cycle,printed⟩:=rounds x 0 (2^(count x)) (by omega) (by positivity)
  exact ⟨endBank,(load _ x).join cycle,printed⟩

end PhysicalPnp.VerifierSparseMask
