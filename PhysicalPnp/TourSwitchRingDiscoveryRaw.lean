import PhysicalPnp.TourSwitchRingDiscoveryLayout
import PhysicalPnp.TourSwitchRawBranchWork

/-! One public adjacency word supplies both the dimension and all stored
arrows. The matching parser has an indexed cubic meter. The remaining
checks walk two length-bounded cycles, scan each source, and compare two
lists of roots with a quadratic permutation test. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchParse (Board Matrix parse prepare)
open GroundReadoutBinarySolver (Meter)
open TourSwitchWord (side)

/-- A positive allowance for each inspected or rebuilt list cell in
`List.isPerm`. A successful membership test also performs its erase scan. -/
def permVisits [DecidableEq α] : List α → List α → ℕ
  | [], _ => 1
  | i::rs, ts =>
    if ts.contains i then 2*ts.length+2+permVisits rs (ts.erase i) else ts.length+2

theorem permVisits_le [DecidableEq α] (rs ts : List α) :
    permVisits rs ts ≤ (2*ts.length+2)*rs.length+1 := by
  induction rs generalizing ts with
  | nil => simp [permVisits]
  | cons i rs ih =>
    simp only [permVisits,List.length_cons,Nat.mul_add,Nat.mul_one]
    split
    · have len := List.length_erase_le (a:=i) (l:=ts)
      have bound := (ih (ts.erase i)).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (show 2*(ts.erase i).length+2≤2*ts.length+2 by omega)) _)
      omega
    · omega

/-- Rebuild the parsed directory once, then charge both bounded root walks,
the per-vertex consistency check, duplicate root scans and four dense tables.
The quadratic term allows the membership and erase scans on the root lists. -/
def extra (v r : ℕ) := TourSwitchParse.orbitAllowance v + 16*(r+1)^2 + 700*(v+1)+40

theorem extra_le {v r : ℕ} (fit : r≤v) : extra v r ≤ 1000*(v+1)^2 := by
  unfold extra TourSwitchParse.orbitAllowance
  have mono := Nat.pow_le_pow_left (Nat.succ_le_succ fit) 2
  nlinarith [Nat.zero_le (v^2)]

def reportAt (v : ℕ) (w : Word) : Meter (Option (Layout v)) :=
  if pos : 0<v then
    let raw := prepare v w
    match raw.value with
    | none => ⟨none,raw.steps+2⟩
    | some sched =>
      let D := sched.board.directory
      ⟨discover D ⟨0,pos⟩,raw.steps+extra v D.roots.length+3⟩
  else ⟨none,1⟩

def report (w : Word) : Meter (Option (Layout (side w.length))) :=
  let job := reportAt (side w.length) w
  ⟨job.value,TourSwitchRawBranch.sideAllowance w.length+job.steps+2⟩

def read (w : Word) := (report w).value

/-- View the inferred result at a separately named dimension. The sole
runtime input of `read` remains the word. -/
def readAs (v : ℕ) (w : Word) : Option (Layout v) :=
  if h : side w.length=v then h ▸ read w else none

theorem readAs_eq {v : ℕ} (w : Word) (h : side w.length=v) :
    readAs v w=(reportAt v w).value := by subst v; simp [readAs,read,report]

theorem at_value (v : ℕ) (w : Word) (pos : 0<v) :
    (reportAt v w).value=(parse v w).bind (fun B => discover B.directory ⟨0,pos⟩) := by
  unfold reportAt
  rw [dif_pos pos]
  dsimp only
  rw [TourSwitchParse.prepare_value]
  cases parse v w <;> rfl

/-- Every success on arbitrary bytes certifies exact square length, degree,
all edges, all source groups, and their cyclic order. -/
theorem read_sound (w : Word) (out : Layout (side w.length)) (hit : read w=some out) :
    ∃ pos : 0<side w.length, w.length=side w.length*side w.length ∧
      TourSwitchParse.Regular (TourSwitchParse.matrix (side w.length) w) ∧
      Certified (TourSwitchParse.matrix (side w.length) w) ⟨0,pos⟩ out := by
  change (reportAt (side w.length) w).value=some out at hit
  by_cases pos : 0<side w.length
  · rw [at_value _ w pos] at hit
    obtain ⟨B,parsed,ok⟩ := Option.bind_eq_some.mp hit
    have good := (TourSwitchParse.parse_isSome _ w).mp (Option.isSome_iff_exists.mpr ⟨B,parsed⟩)
    exact ⟨pos,good.1,good.2,certified B.directory _ (TourSwitchParse.parse_spec _ _ _ parsed) out ok⟩
  · simp [reportAt,pos] at hit

def origin (e : Fin n ≃ Vertex k s) : Fin n := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (e.symm (0,0)).isLt⟩

/-- On a hidden genuine ring the actual reader recovers the hidden layer
partition and directed order up to the starting layer of vertex zero.
Neither the bijection nor either hidden matching enters the reader. -/
theorem recovered (w : Word) (e : Fin n ≃ Vertex k s) (first second : Arrows k s)
    (square : w.length=n*n) (reg : TourSwitchParse.Regular (TourSwitchParse.matrix n w))
    (model : Presents (TourSwitchParse.matrix n w) e first second) (genuine : Genuine first second) :
    ∃ out, readAs n w=some out ∧ Certified (TourSwitchParse.matrix n w) (origin e) out ∧
      (∀ i j, out.owner.get i=out.owner.get j ↔ (e i).1=(e j).1) ∧
      out.layers.map (fun i => (e i).1) = List.iterate (finRotate (k+1)) (e (origin e)).1 (k+1) := by
  obtain ⟨B,parsed⟩ := Option.isSome_iff_exists.mp ((TourSwitchParse.parse_isSome n w).mpr ⟨square,reg⟩)
  have spec := TourSwitchParse.parse_spec _ _ B parsed
  have ok := discover_genuine B.directory (origin e) spec model genuine
  refine ⟨snapshot B.directory (origin e),?_, certified _ _ spec _ ok,
    roots_iff B.directory spec model genuine,order_geometry B.directory spec model genuine (origin e)⟩
  rw [readAs_eq w (square ▸ TourSwitchWord.side_square n),at_value _ _ reg.positive,parsed]
  exact ok

theorem recovered_encoded (A : Matrix n) (e : Fin n ≃ Vertex k s) (first second : Arrows k s)
    (model : Presents A e first second) (genuine : Genuine first second) (layers : 0<k) (lanes : 0<s) :
    ∃ out, readAs n (TourSwitchWord.encode A)=some out ∧ Certified A (origin e) out ∧
      (∀ i j, out.owner.get i=out.owner.get j ↔ (e i).1=(e j).1) ∧
      out.layers.map (fun i => (e i).1) = List.iterate (finRotate (k+1)) (e (origin e)).1 (k+1) := by
  have matrix_eq := TourSwitchWord.matrix_encode A
  simpa only [matrix_eq] using recovered (TourSwitchWord.encode A) e first second (TourSwitchWord.encode_length A)
    (matrix_eq.symm ▸ regular model genuine layers lanes) (matrix_eq.symm ▸ model) genuine

theorem at_steps (v : ℕ) (w : Word) :
    (reportAt v w).steps ≤ 4*w.length+1500*(v+1)^3+12 := by
  have prep := TourSwitchParse.prepare_steps v w
  have cubic : (v+1)^2≤(v+1)^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold reportAt
  split
  · dsimp only
    cases (prepare v w).value with
    | none => simp only; omega
    | some t =>
      have len : t.board.directory.roots.length≤v := by
        simpa only [TourSwitchParse.Directory.roots,List.length_finRange] using
          List.length_filter_le (fun i => t.board.directory.root i == i) (List.finRange v)
      have charge := extra_le len
      simp only
      omega
  · change 1 ≤ _
    omega

theorem report_steps (w : Word) : (report w).steps ≤ 1526*(w.length+1)^3 := by
  have bound := at_steps (side w.length) w
  have mono := Nat.pow_le_pow_left (Nat.succ_le_succ (TourSwitchWord.side_le w.length)) 3
  change TourSwitchRawBranch.sideAllowance w.length+(reportAt _ w).steps+2 ≤ _
  unfold TourSwitchRawBranch.sideAllowance
  nlinarith [Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]

end PhysicalPnp.TourSwitchRingDiscovery
