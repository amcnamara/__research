import PhysicalPnp.ShellFullPortDistance

/-! An asynchronous start for any full-shell rule. After an activation reaches
a site, three local phases simulate one original tick. A middle-phase site
sees all of its neighbors at the same logical time. A buffered update keeps
the previous value visible for one more physical tick. -/

namespace PhysicalPnp.ShellFullPort.Wave

open ShellSerial

inductive Phase (A : Type) where
  | waiting
  | first (value : A)
  | middle (value : A)
  | buffer (value next : A)
  deriving Fintype

def visible : Phase A→Option A
  | .waiting => none
  | .first a | .middle a | .buffer a _ => some a

def awake (ports : Port k→Option (Phase A)) : Bool :=
  decide (∃ z, ((ports z).bind visible).isSome=true)

def transition (D : Device k A) (tags : Tags k) (kick : Bool) (stored : Mark)
    (phase : Phase A) (ports : Port k→Option (Phase A)) : Phase A :=
  match phase with
  | .waiting => if kick || awake ports then .first (D.load tags stored) else .waiting
  | .first a => .middle a
  | .middle a => .buffer a (D.tick tags a (fun z=>(ports z).bind visible))
  | .buffer _ b => .first b

def phaseAt (D : Device k A) (start : Site k m→A) (age : ℕ) (p : Site k m) : Phase A :=
  let a:=timeline D start (age/3) p
  if age%3=0 then .first a else
    if age%3=1 then .middle a else .buffer a (timeline D start (age/3+1) p)

theorem visible_phase (D : Device k A) (start : Site k m→A) (age : ℕ) (p : Site k m) :
    visible (phaseAt D start age p)=some (timeline D start (age/3) p) := by
  unfold phaseAt
  split_ifs <;> rfl

def wave (D : Device k A) (start : Site k m→A) (t : ℕ) (p : Site k m) : Phase A :=
  if height p≤t then phaseAt D start (t-height p) p else .waiting

def inputs (stage : Site k m→Phase A) (p : Site k m) (z : Port k) : Option (Phase A) :=
  (neighbor p z).map stage

theorem awake_iff (D : Device k A) (start : Site k m→A) (t : ℕ) (p : Site k m) :
    awake (inputs (wave D start t) p)=true ↔
      ∃ z q, neighbor p z=some q ∧ height q≤t := by
  simp only [awake,decide_eq_true_eq]
  constructor
  · rintro ⟨z,active⟩
    cases eq : neighbor p z with
    | none => simp [inputs,eq] at active
    | some q =>
      refine ⟨z,q,eq,?_⟩
      by_contra! later
      simp [inputs,eq,wave,if_neg (Nat.not_le_of_lt later),visible] at active
  · rintro ⟨z,q,touch,here⟩
    exact ⟨z,by simp [inputs,touch,wave,here,visible_phase]⟩

theorem idle_inputs (p : Site k m) :
    awake (inputs (fun _ : Site k m=>Phase.waiting (A:=A)) p)=false := by
  simp only [awake,decide_eq_false_iff_not,not_exists]
  intro z
  cases eq : neighbor p z <;> simp [inputs,eq,visible]

private theorem reaches (D : Device (d+2) A) (start : Site (d+2) m→A) (p : Site (d+2) m)
    (t : ℕ) (future : t<height p) :
    awake (inputs (wave D start t) p)=true ↔ height p≤t+1 := by
  rw [awake_iff]
  constructor
  · rintro ⟨z,q,touch,prior⟩
    have sides:=neighboring p q z touch
    omega
  · intro nextWave
    obtain ⟨z,q,touch,prior⟩:=predecessor p (by omega)
    exact ⟨z,q,touch,by omega⟩

/-- Exactly at the middle phase, both preceding and following neighbors
export the same logical generation as the receiving site. -/
private theorem middle_inputs (D : Device k A) (start : Site k m→A) (p : Site k m)
    (t : ℕ) (here : height p≤t) (middle : (t-height p)%3=1) :
    (fun z=>(inputs (wave D start t) p z).bind visible) =
      (fun z=>(neighbor p z).map (timeline D start ((t-height p)/3))) := by
  funext z
  cases touch : neighbor p z with
  | none => simp [inputs,touch]
  | some q =>
    have direction:=neighboring p q z touch
    have reached : height q≤t := by rcases direction with h|h <;> omega
    have index : (t-height q)/3=(t-height p)/3 := by rcases direction with h|h <;> omega
    simp [inputs,touch,wave,reached,visible_phase,index]

/-- A silent physical tick for an arbitrary local transition advances the
activation front and every active site's own three-phase clock. -/
theorem advance (D : Device (d+2) A) (start : Site (d+2) m→A) (p : Site (d+2) m)
    (t : ℕ) (mark : Mark) (correct : D.load (walls p.val) mark=start p) :
    transition D (walls p.val) false mark (wave D start t p) (inputs (wave D start t) p)=
      wave D start (t+1) p := by
  by_cases here : height p≤t
  · have there : height p≤t+1 := by omega
    let a:=t-height p
    have age : t+1-height p=a+1 := by dsimp [a]; omega
    rw [show wave D start t p=phaseAt D start a p from if_pos here,
        show wave D start (t+1) p=phaseAt D start (t+1-height p) p from if_pos there,age]
    by_cases first : a%3=0
    · have nextIndex : (a+1)/3=a/3 := by omega
      have nextPhase : (a+1)%3=1 := by omega
      simp [phaseAt,first,nextIndex,nextPhase,transition]
    · by_cases middle : a%3=1
      · have nextIndex : (a+1)/3=a/3 := by omega
        have nextPhase : (a+1)%3=2 := by omega
        have neighbors:=middle_inputs D start p t here middle
        simp only [phaseAt,first,if_false,middle,if_true,nextIndex,nextPhase,transition]
        rw [neighbors]
        rfl
      · have nextIndex : (a+1)/3=a/3+1 := by omega
        have nextPhase : (a+1)%3=0 := by omega
        simp [phaseAt,first,middle,nextIndex,nextPhase,transition]
  · have sensor:=reaches D start p t (Nat.lt_of_not_ge here)
    rw [wave,if_neg here,transition]
    by_cases arrival : height p≤t+1
    · have age : t+1-height p=0 := by omega
      simp [sensor.mpr arrival,wave,arrival,age,phaseAt,timeline,correct]
    · have asleep : awake (inputs (wave D start t) p)=false := by
        simpa using mt sensor.mp arrival
      simp [asleep,wave,arrival]

end PhysicalPnp.ShellFullPort.Wave
