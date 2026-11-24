import PhysicalPnp.OracleEffective

/-! Constant clocked readers give explicit positive and negative controls
for the executable separating memory, after any supplied finite prefix. -/
namespace PhysicalPnp.OracleEffective

open OraclePhysical
open private visited from PhysicalPnp.OraclePhysical

private theorem accepts (n : ℕ) : reader 0 n = .leaf true := by rfl
private theorem rejects (n : ℕ) : reader 1 n = .leaf false := by rfl

theorem cofinal_both (B : ℕ) (marks : List Word) (answer : Bool) (lower : ℕ) :
    ∃ n > lower, slice (effective B marks) n = answer := by
  cases answer with
  | false =>
    obtain ⟨n,large,wrong⟩ := cofinal_error B marks 0 lower
    refine ⟨n,large,?_⟩
    rw [accepts,unary_language] at wrong
    cases h : slice (effective B marks) n <;> simp_all [UniqueProbeTranscript.Tree.run]
  | true =>
    obtain ⟨n,large,wrong⟩ := cofinal_error B marks 1 lower
    refine ⟨n,large,?_⟩
    rw [rejects,unary_language] at wrong
    cases h : slice (effective B marks) n <;> simp_all [UniqueProbeTranscript.Tree.run]

private theorem one_tick (lower : ℕ) : lengthAt [(0,1)] lower = lower+1 := by
  unfold lengthAt
  apply Nat.add_eq_left.mpr
  rw [Nat.find_eq_zero]
  simp [Catalog.ticks]

private theorem constant_stage (B : ℕ) (marks : List Word) (i : ℕ) (p : Prefix) (b : Bool)
    (clock : (Catalog.entry i).2.2 = [(0,1)]) (value : ∀ n, reader i n = .leaf b) :
    (stage B marks i p).limit = p.limit+1 ∧
    (stage B marks i p).mark (p.limit+1) =
      (if b then none else some (numeral (p.limit+1) 0)) := by
  have n : inputLength i p = p.limit+1 := by rw [inputLength,clock,one_tick]
  simp [stage,n,trial,value,supply,extendAt,visited,UniqueProbeTranscript.Tree.trace,
    UniqueProbeTranscript.Tree.run,missing,candidates,seen]
  rfl

/-- The first two fresh unary lengths are NO, and the third has the
all-zero numeral as its unique marked address. This holds even when the
earlier observed prefix contains several marks at one length. -/
theorem first_three (B : ℕ) (marks : List Word) :
    slice (effective B marks) (B+1) = false ∧
    slice (effective B marks) (B+2) = false ∧
    (∀ w : Word, w.length = B+3 →
      (effective B marks w = true ↔ w = numeral (B+3) 0)) := by
  let s := stages B marks
  have one : (s 1).limit = B+1 := (constant_stage B marks 0 (s 0) true rfl accepts).1
  have two : (s 2).limit = B+2 := ((constant_stage B marks 0 (s 1) true rfl accepts).1).trans
    (congrArg (·+1) one)
  have third := constant_stage B marks 1 (s 2) false rfl rejects
  have three : (s 3).limit = B+3 := third.1.trans (congrArg (·+1) two)
  have mark : (s 3).mark (B+3) = some (numeral (B+3) 0) := by
    simpa only [two] using third.2
  have first_no (j : ℕ) (index : (Nat.unpair j).1 = 0) :
      slice (effective B marks) ((s j).limit+1) = false := by
    have wrong := stage_error B marks j
    dsimp only at wrong
    rw [index,accepts,unary_language] at wrong
    have span : inputLength 0 (s j) = (s j).limit+1 := one_tick _
    change true ≠ slice (effective B marks) (inputLength 0 (s j)) at wrong
    rw [span] at wrong
    exact Bool.eq_false_of_not_eq_true (Ne.symm wrong)
  refine ⟨first_no 0 rfl,?_,?_⟩
  · simpa only [one] using first_no 1 rfl
  · intro w len
    have short : w.length ≤ (s 3).limit := by omega
    have long : ¬ w.length ≤ B := by omega
    have read := frozen B marks 3 w short
    change limitRead s w = (s 3).read w at read
    rw [effective,overlay,if_neg long,tail_eq]
    change limitRead s w = true ↔ _
    rw [read]
    rw [Prefix.read,if_pos short]
    simp only [len,mark,decide_eq_true_eq,Option.some.injEq]
    exact eq_comm

end PhysicalPnp.OracleEffective
