import PhysicalPnp.TourSwitchRegularizationRaw

/-! An indexed-operation ledger for the actual raw reduction. It counts
adjacency table reads/writes, list visits/constructors, branch tests, and
arithmetic on vertex indices. The table allocation charge includes coordinate
division, remainder, indexing and the two endpoint maps of a contraction.
At most one recursive call follows each inspection. -/
namespace PhysicalPnp.TourSwitchRegularization

open ClauseEnergyPolynomial (Meter)
open TourSwitchParse (Census matrix)
open TourSwitchWord (encode square)

private def stage (n w : ℕ) := w+20*n^2+20

def report : (n : ℕ) → Board n → Meter Instance
  | 0,_ => ⟨yes,1⟩
  | 1,A => ⟨verdict (A 0 0),3⟩
  | k+2,A =>
    let table := tabulate (clean A)
    let G := lookup table
    let plan := inspect G
    let spent := stage (k+2) plan.work
    match plan.value with
    | .ready => ⟨⟨k+2,G⟩,spent⟩
    | .stop => ⟨no,spent⟩
    | .force i j =>
      match finSuccEquiv' j i with
      | none => ⟨no,spent⟩
      | some u =>
        let child := report (k+1) (shrink G j u)
        ⟨child.value,spent+child.work⟩

theorem report_value (n : ℕ) (A : Board n) : (report n A).value=run n A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      rw [report,run]
      cases a : (inspect (lookup (tabulate (clean A)))).value with
      | ready => rfl
      | stop => rfl
      | force i j =>
        simp only []
        cases finSuccEquiv' j i with
        | none => rfl
        | some u => exact ih (k+1) (by omega) _

theorem report_work (n : ℕ) (A : Board n) : (report n A).work≤64*(n+1)^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact (by decide : 1≤64*(0+1)^3)
    | 1 => exact (by decide : 3≤64*(1+1)^3)
    | k+2 =>
      let G := lookup (tabulate (clean A))
      let spent := stage (k+2) (inspect G).work
      have prior := inspect_work G
      have step : spent+64*(k+2)^3≤64*((k+2)+1)^3 := by
        dsimp only [spent,stage]
        nlinarith [Nat.zero_le (k^2)]
      have early : spent≤64*((k+2)+1)^3 := by omega
      rw [report]
      split
      · exact early
      · exact early
      · rename_i i j _
        split
        · exact early
        · rename_i u _
          exact (Nat.add_le_add_left (ih (k+1) (by omega) (shrink G j u)) spent).trans step

private def atMost : List α → Bool
  | [] | [_] | [_,_] => true
  | _ => false

private theorem atMost_iff (xs : List α) : atMost xs=true ↔ xs.length≤2 := by
  rcases xs with _|⟨a,l⟩; · simp [atMost]
  rcases l with _|⟨b,l⟩; · simp [atMost]
  rcases l with _|⟨c,l⟩
  · simp [atMost]
  · simp [atMost]

private def checkBounds (A : Board n) (C : Census n) : List (Fin n) → Meter Bool
  | [] => ⟨true,1⟩
  | i::is =>
    if !A i i && atMost C.row[i.val] && atMost C.col[i.val] then
      let r := checkBounds A C is
      ⟨r.value,12+r.work⟩
    else ⟨false,12⟩

private theorem checkBounds_spec (A : Board n) (C : Census n) (is : List (Fin n)) :
    ((checkBounds A C is).value=true ↔ ∀i∈is,A i i=false ∧ C.row[i.val].length≤2 ∧ C.col[i.val].length≤2)
      ∧ (checkBounds A C is).work≤12*is.length+1 := by
  induction is with
  | nil => exact ⟨by simp [checkBounds],by rfl⟩
  | cons i is ih =>
    let test := !A i i && atMost C.row[i.val] && atMost C.col[i.val]
    have good : test=true ↔ A i i=false ∧ C.row[i.val].length≤2 ∧ C.col[i.val].length≤2 := by
      simp [test,atMost_iff,and_assoc]
    constructor
    · by_cases h : test=true
      · rw [checkBounds,if_pos h,List.forall_mem_cons]
        exact ih.1.trans (and_iff_right (good.mp h)).symm
      · rw [checkBounds,if_neg h,List.forall_mem_cons]
        exact iff_of_false Bool.false_ne_true (fun yes => h (good.mpr yes.1))
    · rw [checkBounds]
      split
      · change 12+(checkBounds A C is).work≤12*(is.length+1)+1
        omega
      · change 12≤12*(is.length+1)+1
        omega

def admission (A : Board n) : Meter Bool :=
  let c := catalog A
  let check := checkBounds A c.value (List.finRange n)
  ⟨decide (0<n) && check.value,c.work+check.work+2*n+4⟩

theorem admission_spec (A : Board n) : ((admission A).value=true ↔ Admitted A) ∧
    (admission A).work≤8*n^2+22*n+9 := by
  constructor
  · simp only [admission,Bool.and_eq_true,decide_eq_true_eq,checkBounds_spec, (catalog_spec A).1,
      TourSwitchParse.census,Vector.getElem_ofFn,Fin.eta,List.mem_finRange,true_implies,
      neighbor_length,Admitted,Bounded,forall_and]
  · have c := (catalog_spec A).2
    have h := (checkBounds_spec A (catalog A).value (List.finRange n)).2
    simp only [List.length_finRange] at h
    change (catalog A).work+(checkBounds A _ _).work+2*n+4≤_
    omega

private def findSquare (L : ℕ) : List ℕ → Meter (Option ℕ)
  | [] => ⟨none,1⟩
  | k::ks => if k*k=L then ⟨some k,4⟩ else
      let later := findSquare L ks
      ⟨later.value,4+later.work⟩

private theorem findSquare_spec (L : ℕ) (ks : List ℕ) :
    (findSquare L ks).value=ks.find? (fun k => k*k==L) ∧ (findSquare L ks).work≤4*ks.length+1 := by
  induction ks with
  | nil => exact ⟨rfl,by rfl⟩
  | cons k ks ih =>
    by_cases h : k*k=L <;> simp [findSquare,List.find?_cons,h,ih.1] <;> omega

private theorem square_value (L : ℕ) : (findSquare L (List.range (L+1))).value=square L :=
  (findSquare_spec ..).1

def rawReport (bits : Word) : Meter Word :=
  let L := bits.length
  let side := findSquare L (List.range (L+1))
  let setup := side.work+3*L+82
  match side.value with
  | none => ⟨encode no.board,setup⟩
  | some n =>
    let data := bits.toArray
    let table := tabulate (TourSwitchParse.bytes n data)
    let A := lookup table
    let gate := admission A
    let spent := setup+gate.work+12*n^2+4
    if gate.value then
      let out := report n A
      ⟨encode out.value.board,spent+out.work+6*out.value.size^2+4⟩
    else ⟨encode no.board,spent⟩

theorem rawReport_value (bits : Word) : (rawReport bits).value=reduceWord bits := by
  simp only [rawReport,reduceWord,square_value,lookup_tabulate]
  cases square bits.length with
  | none => rfl
  | some n =>
    simp only [word,report_value]
    split
    · next h =>
        rw [if_pos ((admission_spec _).1.mp h)]
        let G := TourSwitchParse.bytes n bits.toArray
        have shared : (report n (lookup (tabulate G))).value=run n G := by rw [lookup_tabulate,report_value]
        exact congrArg (fun s : Instance => encode s.board) shared
    · next h => rw [if_neg (fun pos => h ((admission_spec _).1.mpr pos))]

theorem rawReport_iff (bits : Word) :
    (TourSwitchRawBranch.solve (rawReport bits).value).isSome=true ↔ Source bits := by
  rw [rawReport_value,raw_iff]

theorem rawReport_regular (bits : Word) :
    (TourSwitchWord.decode (rawReport bits).value).isSome=true := by
  rw [rawReport_value]; exact always_regular bits

theorem rawReport_bits (bits : Word) : (rawReport bits).value.length≤max 25 bits.length := by
  rw [rawReport_value]; exact raw_bits bits

theorem rawReport_work (bits : Word) : (rawReport bits).work≤150*(bits.length+1)^3+320 := by
  let L := bits.length
  have find := (findSquare_spec L (List.range (L+1))).2
  simp only [List.length_range] at find
  simp only [rawReport,square_value,lookup_tabulate]
  cases check : square bits.length with
  | none => change (findSquare L _).work+3*L+82≤_; nlinarith [Nat.zero_le (L^2)]
  | some n =>
    simp only []
    let A := matrix n bits
    have shape : n*n=L := (TourSwitchWord.square_iff _ _).mp check
    have size : n≤L := (Nat.le_mul_self n).trans_eq shape
    have validation := (admission_spec A).2
    split
    · next ok =>
      have bounded := ((admission_spec A).1.mp ok).2.2
      have out := (run_spec n A bounded).2.2
      have extent : (run n A).size^2≤25+L := by
        by_cases five : n≤5
        · rw [max_eq_left five] at out
          exact (Nat.pow_le_pow_left out 2).trans (by omega)
        · rw [max_eq_right (by omega : 5≤n)] at out
          exact (Nat.pow_le_pow_left out 2).trans (by nlinarith)
      have work := report_work n A
      have grow := Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 3
      rw [←report_value] at extent
      change (findSquare L _).work+3*L+82+(admission A).work+12*n^2+4+
        (report n A).work+6*(report n A).value.size^2+4≤150*(L+1)^3+320
      nlinarith [Nat.zero_le (L^2)]
    · change (findSquare L _).work+3*L+82+(admission A).work+12*n^2+4≤150*(L+1)^3+320
      nlinarith [Nat.zero_le (L^2)]

end PhysicalPnp.TourSwitchRegularization
