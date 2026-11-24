import PhysicalPnp.TourSwitchParsePorts

/-! Recover the two complementary matchings of a directed degree-two matrix.
Their relative permutation acts on source labels, so all subsequent cycle
choices compose on the right of the recovered base. -/
namespace PhysicalPnp.TourSwitchParse

open private collision_iff from PhysicalPnp.TourSwitchParsePorts

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

structure Board (n : ℕ) where
  base : Perm n
  switch : Perm n
  moves : ∀i,switch i≠i

def Represents (B : Board n) (A : Matrix n) : Prop :=
  ∀i j,A i j=true ↔ j=B.base i ∨ j=B.base (B.switch i)

def Cover (A : Matrix n) (p : Perm n) : Prop := ∀i,A i (p i)=true

variable {n : ℕ} {A : Matrix n} {P : Ports n}

def opposite (x : Fin n→Bool) (i : Fin n) := !(x i)

theorem different (h : Incidence A P) (x : Fin n→Bool) (i : Fin n) :
    P.select (opposite x) i ≠ P.select x i := by
  cases v:x i <;> simp [Ports.select,opposite,pick,v,h.row_ne i,Ne.symm (h.row_ne i)]

def Ports.back (P : Ports n) (x : Fin n→Bool) (j : Fin n) :=
  if P.select x (P.col j).1=j then (P.col j).1 else (P.col j).2

theorem back_right (h : Incidence A P) (x : Fin n→Bool) (inj : Function.Injective (P.select x)) :
    Function.RightInverse (P.back x) (P.select x) := by
  intro j
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) j
  rcases (h.col_mem ..).mp (hi ▸ selected_edge h x i) with a|b
  · simp [Ports.back,a ▸ hi]
  · unfold Ports.back
    split
    next eq => exact eq
    next => exact b ▸ hi

theorem opposite_injective (h : Incidence A P) (x : Fin n→Bool) (inj : Function.Injective (P.select x)) :
    Function.Injective (P.select (opposite x)) := by
  apply (clauses_iff h _).mp
  intro c hc
  obtain ⟨j,rfl⟩ : ∃j,P.collision j=c := by simpa [Ports.clauses] using hc
  apply (collision_iff h _ j).mpr
  rintro ⟨l,r⟩
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) j
  have mem := (h.col_mem ..).mp (hi ▸ selected_edge h x i)
  apply different h x i
  rw [hi]
  rcases mem with a|b
  · exact a ▸ l
  · exact b ▸ r

def makePerm (h : Incidence A P) (x : Fin n→Bool) (inj : Function.Injective (P.select x)) : Perm n where
  toFun := P.select x
  invFun := P.back x
  left_inv i := inj (back_right h x inj (P.select x i))
  right_inv := back_right h x inj

def board (h : Incidence A P) (x : Fin n→Bool) (inj : Function.Injective (P.select x)) : Board n :=
  let p := makePerm h x inj
  let q := makePerm h (opposite x) (opposite_injective h x inj)
  ⟨p,q.trans p.symm,fun i eq=>different h x i
    (show q i=p i by simpa [Equiv.trans_apply] using congrArg p eq)⟩

theorem board_represents (h : Incidence A P) (x : Fin n→Bool) (inj : Function.Injective (P.select x)) :
    Represents (board h x inj) A := by
  intro i j
  rw [h.row_mem]
  simp only [board,Equiv.trans_apply,Equiv.apply_symm_apply]
  change (_ ∨ _) ↔ j=P.select x i ∨ j=P.select (opposite x) i
  cases v:x i <;> simp [Ports.select,pick,opposite,v,or_comm]

/-- Missing offsets read false, but the parser separately checks exact square length. -/
def bytes (n : ℕ) (data : Array Bool) : Matrix n :=
  fun i j=>data[i.val*n+j.val]?.getD false

def matrix (n : ℕ) (bits : List Bool) : Matrix n := bytes n bits.toArray

def analyze (A : Matrix n) : Option (Board n) :=
  let C := census A
  if good : validate A C=true then
    let P := C.ports
    match found : GroundReadoutBinarySolver.solve P.clauses with
    | none => none
    | some v =>
      let h := incidence A ((validate_iff A).mp good)
      let x := GroundReadoutBinarySolver.read v
      some (board h x ((clauses_iff h x).mp (GroundReadoutBinarySolver.sound _ _ found)))
  else none

theorem analyze_isSome (A : Matrix n) : (analyze A).isSome=true ↔ Regular A := by
  by_cases good : validate A (census A)=true
  · have h := (validate_iff _).mp good
    obtain ⟨v,hv⟩ := base_solution (incidence A h)
    simp [analyze,good,h]
    split <;> simp_all
  · have bad : ¬ Regular A := fun h=>(good ((validate_iff A).mpr h))
    simp [analyze,good,bad]

theorem analyze_spec {B : Board n} (found : analyze A=some B) : Represents B A := by
  unfold analyze at found
  dsimp only at found
  split at found
  next good =>
    split at found
    next => contradiction
    next v eq =>
      cases found
      apply board_represents
  next => contradiction

def parse (n : ℕ) (bits : List Bool) : Option (Board n) :=
  let data := bits.toArray
  if data.size=n*n then analyze (bytes n data) else none

theorem parse_isSome (n : ℕ) (bits : List Bool) :
    (parse n bits).isSome=true ↔ bits.length=n*n ∧ Regular (matrix n bits) := by
  by_cases good : bits.length=n*n <;> simp [parse,matrix,good,analyze_isSome]

theorem parse_spec (n : ℕ) (bits : List Bool) (B : Board n) (found : parse n bits=some B) :
    Represents B (matrix n bits) := by
  by_cases good : bits.length=n*n
  · apply analyze_spec
    simpa [parse,matrix,good] using found
  · simp [parse,good] at found

theorem base_cover (r : Represents B A) : Cover A B.base :=
  fun i=>(r i (B.base i)).mpr (Or.inl rfl)

end PhysicalPnp.TourSwitchParse
