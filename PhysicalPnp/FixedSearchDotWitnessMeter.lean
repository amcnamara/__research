import PhysicalPnp.FixedSearchDotWitnessSolve

/-! Charge the sign scanner and the subsequent list cursors. One unit is a
bounded list, Boolean, or counter operation. The decoding length uses one
division by the fixed integer 17. Lists can have separate read cursors. -/
namespace PhysicalPnp.FixedSearch.DotWitness

open QuantumRawParity (Bits)

private def lengthWork : Word → ℕ × ℕ
  | [] => (0,1)
  | _::bs =>
    let r := lengthWork bs
    (r.1+1,r.2+1)

private theorem length_spec (bs : Word) : lengthWork bs = (bs.length,bs.length+1) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [lengthWork, ih]

/-- Split a list while retaining both the copied prefix and the cursor to the suffix. -/
private def splitWork : ℕ → Word → (Word × Word) × ℕ
  | 0, bs => (([],bs),1)
  | _+1, [] => (([],[]),1)
  | k+1, b::bs =>
    let r := splitWork k bs
    ((b::r.1.1,r.1.2),r.2+1)

private theorem split_spec (k : ℕ) (bs : Word) :
    (splitWork k bs).1 = (bs.take k,bs.drop k) ∧ (splitWork k bs).2 ≤ k+1 := by
  induction k generalizing bs with
  | zero => simp [splitWork]
  | succ k ih =>
    cases bs with
    | nil => simp [splitWork]
    | cons b bs =>
      obtain ⟨v,c⟩ := ih bs
      exact ⟨by simp [splitWork, v], Nat.succ_le_succ c⟩

private def rightWork : ℕ → Word → Word × ℕ
  | 0, _ => ([],1)
  | k+1, s =>
    let before := splitWork 8 s
    let after := splitWork 4 before.1.2
    let r := rightWork k after.1.2
    (before.1.2.headD false :: r.1, before.2+after.2+r.2+2)

private theorem right_spec (k : ℕ) (s : Word) :
    (rightWork k s).1 = readRight k s ∧ (rightWork k s).2 ≤ 16*k+1 := by
  induction k generalizing s with
  | zero => exact ⟨rfl,by simp [rightWork]⟩
  | succ k ih =>
    obtain ⟨v,c⟩ := split_spec 8 s
    obtain ⟨w,d⟩ := split_spec 4 (splitWork 8 s).1.2
    obtain ⟨u,e⟩ := ih (splitWork 4 (splitWork 8 s).1.2).1.2
    constructor
    · change (splitWork 8 s).1.2.headD false :: (rightWork k (splitWork 4 (splitWork 8 s).1.2).1.2).1 = _
      rw [u, w, v]
      simp only [List.headD_eq_head?_getD, List.head?_drop, List.drop_drop, readRight]
    · change (splitWork 8 s).2 + (splitWork 4 (splitWork 8 s).1.2).2 + _ + 2 ≤ _
      omega

private def nodeWork : Word → Word → Word × ℕ
  | [], _ => ([true],1)
  | a::as, bs =>
    let r := nodeWork as bs.tail
    ((r.1.headD true ^^ (a && bs.headD false)) :: r.1, r.2+4)

private theorem node_spec (a b : Word) : nodeWork a b = (nodes a b,4*a.length+1) := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih => simp only [nodeWork, ih, nodes, List.length_cons, Prod.mk.injEq, true_and]; omega

private def appendWork : Word → Word → Word × ℕ
  | [], bs => (bs,1)
  | a::as, bs =>
    let r := appendWork as bs
    (a::r.1,r.2+1)

private theorem append_spec (a b : Word) : appendWork a b = (a++b,a.length+1) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [appendWork, ih]

private theorem scan_bound (w : Word) (p : QuantumCoolingPinned.Phase) :
    (QuantumCoolingPinned.scan p w).1.length ≤ w.length := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons b bs ih =>
    have tail := ih (QuantumCoolingPinned.next p b)
    change (if p = .sign then b :: _ else _).length ≤ bs.length+1
    split
    · exact Nat.succ_le_succ tail
    · exact tail.trans (Nat.le_succ _)

/-- Run the charged decoder. The scanner, each parsed half, and the returned
list of accumulator values are materialized once and reused. -/
def report (w : Word) : Word × ℕ :=
  let scan := QuantumCoolingPinned.scan .top w
  let size := lengthWork scan.1
  let n := (size.1-3)/17
  let lr := splitWork n scan.1
  let rt := rightWork n lr.1.2
  let ys := nodeWork lr.1.1 rt.1
  let out := appendWork ys.1 lr.1.1
  (out.1, scan.2+size.2+lr.2+rt.2+ys.2+out.2+4)

theorem report_value (w : Word) : (report w).1 = solve w := by
  simp only [report, length_spec, (split_spec ..).1, (right_spec ..).1, node_spec, append_spec,
    solve, payloads, decodeSigns]

/-- All binary strings, including malformed strings, have a linear cursor-work bound. -/
theorem report_work (w : Word) : (report w).2 ≤ 4*w.length+10 := by
  let s := (QuantumCoolingPinned.scan .top w).1
  let n := (s.length-3)/17
  have sn : s.length ≤ w.length := scan_bound w .top
  have small : 17*n ≤ s.length := by dsimp [n]; omega
  have spl := split_spec n s
  have rt := right_spec n (splitWork n s).1.2
  have short : (splitWork n s).1.1.length ≤ n := by rw [spl.1, List.length_take]; exact Nat.min_le_left ..
  simp only [report, length_spec, QuantumCoolingPinned.transitions]
  change w.length + (s.length+1) + (splitWork n s).2 + (rightWork n (splitWork n s).1.2).2 +
    (nodeWork (splitWork n s).1.1 _).2 + (appendWork (nodeWork (splitWork n s).1.1 _).1 _).2 + 4 ≤ _
  rw [node_spec, append_spec, nodes_length]
  dsimp only
  omega

theorem reported_witness (a b : Bits n) :
    (report (file a b)).1 = List.ofFn (witness a b) ∧ (report (file a b)).2 ≤ 4*(file a b).length+10 :=
  ⟨(report_value _).trans (solve_file ..), report_work _⟩

end PhysicalPnp.FixedSearch.DotWitness
