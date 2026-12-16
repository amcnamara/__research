import SafeFindCallerCost

namespace SafeFind

open Bound
variable {S D : Schedule} {rule : Rule} {p : Source} {h : History}

theorem Legal.space (h0 : Legal p.1 h) :
    wt h ≤ wt p * wt p * (wt p + wt p + 3) := by
  have n : p.1 ≤ wt p := Nat.le_add_right _ _
  have len := Legal.length (p:=p) h0
  have bound : h.length ≤ wt p * wt p := by
    rw [Nat.choose_two_right] at len
    exact len.trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul n ((Nat.sub_le ..).trans n)))
  have cost : ∀ b ∈ h, wt b ≤ wt p + wt p + 2 := by
    rintro ⟨⟨i,j⟩,u,v⟩ hb
    obtain ⟨hi,hj⟩ := h0.1 _ hb
    change i < j at hi
    change j < p.1 at hj
    simp only [wt_pair,wt_num,wt_flag]
    omega
  exact (wt_le_of_all cost).trans (Nat.mul_le_mul_right _ bound)

theorem Checked.space {a : Answer} (c : Checked p a) : wt a ≤ 2*wt p+1 := by
  have n : p.1 ≤ wt p := Nat.le_add_right _ _
  have h : ∀ w ∈ a, wt w ≤ 2*wt p := by
    intro w hw
    rw [wt_word,(c.2 w hw).1]
    exact Nat.mul_le_mul_left _ n
  have sz := (wt_le_of_all h).trans (Nat.mul_le_mul_right _ c.1)
  simpa using sz

/-- No assumption on the rule, even in the guard bounding every loop
state. At most one bounded word survives a verifier call. -/
theorem run_fit (pos : ∀ n, 0 < S n) (D : Schedule) (rule : Rule) :
    Fits fuel beginState (step S D rule) := by
  refine ⟨1 + (arg * arg * (arg + arg + fix 3) + (fix 2 * arg + 1)),?_⟩
  intro q i _
  have inv := invariant (p:=q) (pos q.1) D rule i
  have a := Legal.space (p:=q) inv.legal
  have b := inv.checked.space
  change wt (run S D rule q i) ≤ 1 + (wt q * wt q * (wt q + wt q + 3) + (2*wt q + 1))
  generalize (run S D rule q i) = st at a b ⊢
  rcases st with ⟨go,t,w⟩
  exact Nat.add_le_add_left (Nat.add_le_add a b) 1

theorem search_code (cr : Prog rule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0 < S n) :
    Prog (solve S D rule) := by
  have start : Prog beginState := by unfold beginState; find_prog
  exact Prog.right (Prog.right
    (Prog.loop fuel_code start (step_code cr cs cd hd) (run_fit pos D rule)))

/-- A single fixed finite program with one polynomial work bound on
every input. Both precede the live guarantee. Instructions do not
inspect the certificate that a call is live. -/
theorem verifiedSearch (rule : Rule) (S D : Schedule)
    (cr : Prog rule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0 < S n) :
    ∃ program : Source → Answer, ∃ fee : Source → ℕ, ∃ bound : Bound,
      Plan program fee ∧
      (∀ p, fee p + wt (program p) ≤ bound.eval (wt p)) ∧
      (∀ p, Checked p (program p)) ∧
      (∀ p, (¬∃ w, Good p w) → program p = []) ∧
      (Safe S D rule → ∀ p, (∃ w, Good p w) → ∃ w ∈ program p, Good p w) := by
  obtain ⟨fee,plan⟩ := search_code cr cs cd hd pos
  obtain ⟨b,price⟩ := plan.polynomial
  exact ⟨solve S D rule,fee,b,plan,price,
    fun q => verified (p:=q) (pos q.1) D rule,
    fun q => rejects (p:=q) (pos q.1) D rule,
    fun c q => succeeds (p:=q) (pos q.1) c⟩

#print axioms run_fit
#print axioms search_code
#print axioms verifiedSearch
end SafeFind
