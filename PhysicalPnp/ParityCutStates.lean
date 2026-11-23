import PhysicalPnp.ClauseWalshCharacters

/-! How many distinguishable messages must cross a cut in an ordered parity
test? The left input produces a partial syndrome. The right input supplies
the syndrome needed to complete it (including any fixed target). -/

namespace PhysicalPnp.ParityCutStates

variable {A B S : Type*} [Fintype A] [Fintype B] [DecidableEq S]

def live (left : A→S) (right : B→S) : Finset S :=
  Finset.univ.image left ∩ Finset.univ.image right

@[simp] theorem mem_live (left : A→S) (right : B→S) (s : S) :
    s∈live left right ↔ (∃ a,left a=s) ∧ ∃ b,right b=s := by simp [live]

/-- A prefix with no possible accepting continuation has a single shared label. -/
def label (left : A→S) (right : B→S) (a : A) : Option S :=
  if left a∈live left right then some (left a) else none

def accepts (right : B→S) (msg : Option S) (b : B) : Bool := msg==some (right b)

theorem label_correct (left : A→S) (right : B→S) (a : A) (b : B) :
    accepts right (label left right a) b=true ↔ left a=right b := by
  by_cases h : left a∈live left right
  · simp [label,accepts,h]
  · have ne : left a≠right b := fun eq=>h ((mem_live ..).2 ⟨⟨a,rfl⟩,b,eq.symm⟩)
    simp [label,accepts,h,ne]

theorem same_continuations (left : A→S) (right : B→S) (a a' : A) :
    label left right a=label left right a' ↔
      ∀ b,left a=right b ↔ left a'=right b := by
  constructor
  · intro eq b
    simp only [←label_correct left right,eq]
  · intro same
    by_cases ha : left a∈live left right
    · obtain ⟨b,hb⟩ := ((mem_live ..).1 ha).2
      have e := hb.symm.trans ((same b).mp hb.symm).symm
      simp [label,e]
    · have ha' : left a'∉live left right := by
        intro h
        obtain ⟨b,hb⟩ := ((mem_live ..).1 h).2
        exact ha ((mem_live ..).2 ⟨⟨a,rfl⟩,b,((same b).mpr hb.symm).symm⟩)
      simp [label,ha,ha']

def messages (left : A→S) (right : B→S) := Finset.univ.image (label left right)

theorem some_mem (left : A→S) (right : B→S) (s : S) :
    some s∈messages left right ↔ s∈live left right := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    unfold label at ha
    split at ha
    next ok => exact Option.some.inj ha ▸ ok
    next => contradiction
  · intro h
    obtain ⟨a,ha⟩ := ((mem_live ..).mp h).1
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [label,ha,h]⟩

theorem none_mem (left : A→S) (right : B→S) :
    none∈messages left right ↔ ∃ a,left a∉live left right := by
  simp [messages,label]

theorem message_count (left : A→S) (right : B→S) :
    (messages left right).card=(live left right).card+
      (if ∃ a,left a∉live left right then 1 else 0) := by
  let good := (live left right).image some
  have card : good.card=(live left right).card := Finset.card_image_of_injective _ (Option.some_injective _)
  have none_absent : none∉good := by simp [good]
  by_cases dead : ∃ a,left a∉live left right
  · have eq : messages left right=insert none good := by
      ext v; cases v <;> simp [some_mem,none_mem,dead,good,-mem_live]
    rw [eq,Finset.card_insert_of_not_mem none_absent,card,if_pos dead]
  · have eq : messages left right=good := by
      ext v; cases v <;> simp [some_mem,none_mem,dead,good,-mem_live]
    rw [eq,card,if_neg dead,Nat.add_zero]

/-- Any exact one-way reader must distinguish all attainable labels. -/
theorem memory_lower {M : Type*} [Fintype M] (left : A→S) (right : B→S)
    (send : A→M) (read : M→B→Bool)
    (correct : ∀ a b,read (send a) b=true ↔ left a=right b) :
    (messages left right).card ≤ Fintype.card M := by
  classical
  let representative (m : ↥(messages left right)) : A := (Finset.mem_image.mp m.property).choose
  have key (m : ↥(messages left right)) : label left right (representative m)=m.val :=
    (Finset.mem_image.mp m.property).choose_spec.2
  have inj : Function.Injective (fun m=>send (representative m)) := by
    intro m m' eq
    apply Subtype.ext
    rw [←key m,←key m',same_continuations]
    intro b
    simp only [←correct,eq]
  simpa using Fintype.card_le_of_injective _ inj

/-- Sending the label achieves the exact number of states on this cut. -/
def sendLabel (left : A→S) (right : B→S) (a : A) : ↥(messages left right) :=
  ⟨label left right a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

theorem optimal_reader (left : A→S) (right : B→S) :
    ∀ a b,accepts right (sendLabel left right a).val b=true ↔ left a=right b :=
  label_correct left right

end PhysicalPnp.ParityCutStates
