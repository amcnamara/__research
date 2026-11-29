import ThreeDeviceSignatureSeparation

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! Number both sides of the proper three-by-five incidence and count original trials. -/
namespace ThreeDevice

structure NumberedIncidence (R V : Type) where
  port : R × Slot → V × Fin 5
  back : V × Fin 5 → R × Slot
  back_port : ∀ i, back (port i) = i
  port_back : ∀ j, port (back j) = j
  proper : ∀ r s t, (port (r,s)).1 = (port (r,t)).1 → s = t

variable {R V : Type}

def other (i : NumberedIncidence R V) (r : R) (s : Slot) (j : Fin 5) : R × Slot :=
  i.back ((i.port (r,s)).1, j)

theorem same_row_iff (i : NumberedIncidence R V) (r : R) (s : Slot) (j : Fin 5) :
    (other i r s j).1 = r ↔ j = (i.port (r,s)).2 := by
  constructor
  · intro eq
    let t := (other i r s j).2
    have first : other i r s j = (r,t) := Prod.ext eq rfl
    have back : i.port (r,t) = ((i.port (r,s)).1,j) := by
      rw [← first]
      exact i.port_back _
    have site : (i.port (r,t)).1 = (i.port (r,s)).1 := by rw [back]
    have same := i.proper r t s site
    rw [same] at back
    exact (congrArg Prod.snd back).symm
  · rintro rfl
    simpa [other] using congrArg Prod.fst (i.back_port (r,s))

def secondQuestion (i : NumberedIncidence R V) (q : Triple R) (a : Address)
    (j : Triple (Fin 5)) : Triple R :=
  ⟨(other i q.x a.x j.x).1, (other i q.y a.y j.y).1, (other i q.z a.z j.z).1⟩

def secondSlots (i : NumberedIncidence R V) (q : Triple R) (a : Address)
    (j : Triple (Fin 5)) : Address :=
  ⟨(other i q.x a.x j.x).2, (other i q.y a.y j.y).2, (other i q.z a.z j.z).2⟩

def originalPorts (i : NumberedIncidence R V) (q : Triple R) (a : Address) : Triple (Fin 5) :=
  ⟨(i.port (q.x,a.x)).2, (i.port (q.y,a.y)).2, (i.port (q.z,a.z)).2⟩

theorem same_question_iff (i : NumberedIncidence R V) (q : Triple R) (a : Address)
    (j : Triple (Fin 5)) : secondQuestion i q a j = q ↔ j = originalPorts i q a := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨l,m,n⟩ := j
  simp [secondQuestion, originalPorts, same_row_iff]

theorem original_slots (i : NumberedIncidence R V) (q : Triple R) (a : Address) :
    secondSlots i q a (originalPorts i q a) = a := by
  cases a
  simp [secondSlots, other, originalPorts, i.back_port]

def choices : List (Triple (Fin 5)) := triples [0,1,2,3,4]

theorem quotas : addresses.length = 27 ∧ choices.length = 125 ∧
    addresses.length * choices.length = 3375 := by decide

private theorem one_index (u : Triple (Fin 5)) :
    countOn choices (fun j => decide (j = u)) = 1 := by
  obtain ⟨x,y,z⟩ := u
  have all : ∀ (a b c : Fin 5), countOn choices (fun j => decide (j = ⟨a,b,c⟩)) = 1 := by decide
  exact all x y z

theorem same_question_quota [DecidableEq R] (i : NumberedIncidence R V) (q : Triple R)
    (a : Address) : countOn choices (fun j => decide (secondQuestion i q a j = q)) = 1 := by
  simp only [same_question_iff, one_index]

structure CapAnswers where
  left : List LocalAtom
  right : List LocalAtom
  left_bound : left.length ≤ 3
  right_bound : right.length ≤ 3

/-- A pair-question table can record arbitrary coupled outcomes for each ordered question pair. -/
abbrev Table (R : Type) := Triple R → Triple R → CapAnswers

def disagrees (u : CapAnswers) (a b : Address) : Bool :=
  cube.any fun t => signature u.left a t != signature u.right b t

private theorem disagree_same (u : CapAnswers) (a : Address) :
    disagrees u a a = hit (u.left ++ u.right) a := by
  apply Bool.eq_iff_iff.mpr
  rw [hit_iff_different]
  simp [disagrees, List.any_eq_true, in_cube]

def trial (i : NumberedIncidence R V) (table : Table R)
    (q : Triple R) (a : Address) (j : Triple (Fin 5)) : Bool :=
  disagrees (table q (secondQuestion i q a j)) a (secondSlots i q a j)

def actualRejections (i : NumberedIncidence R V) (table : Table R) (q : Triple R) : Nat :=
  (addresses.map fun a => countOn choices (trial i table q a)).sum

def wrongSignature (table : Table R) (q : Triple R) : Bool :=
  addresses.any (hit ((table q q).left ++ (table q q).right))

private theorem filter_at_least (xs : List α) (f : α → Bool) {x : α}
    (hx : x ∈ xs) (hf : f x = true) : 1 ≤ countOn xs f := by
  have mem := List.mem_filter.mpr ⟨hx,hf⟩
  have pos := List.length_pos_of_mem mem
  exact pos

private theorem in_choices (u : Triple (Fin 5)) : u ∈ choices := by
  obtain ⟨x,y,z⟩ := u
  have all : ∀ a b c : Fin 5, (⟨a,b,c⟩ : Triple (Fin 5)) ∈ choices := by decide
  exact all x y z

private theorem sum_from_hits (xs : List α) (f : α → Bool) (g : α → Nat)
    (h : ∀ x, f x = true → 1 ≤ g x) : countOn xs f ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases e : f x with
    | true =>
      have bound := h x e
      simp [countOn, List.filter_cons, e] at ih ⊢
      omega
    | false =>
      simp [countOn, List.filter_cons, e] at ih ⊢
      omega

theorem original_pair_count (i : NumberedIncidence R V) (table : Table R) (q : Triple R) :
    (if wrongSignature table q then 3375 else 0) ≤ 1125 * actualRejections i table q := by
  cases e : wrongSignature table q with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨a,_,ha⟩ := List.any_eq_true.mp e
    let u := table q q
    obtain ⟨t,ht⟩ := (hit_iff_different u.left u.right a).mp ha
    have bound := three_bad_addresses u.left u.right u.left_bound u.right_bound ⟨a,t,ht⟩
    have total : countOn addresses (hit (u.left ++ u.right)) ≤ actualRejections i table q := by
      apply sum_from_hits
      intro b hb
      let j := originalPorts i q b
      apply filter_at_least choices (trial i table q b) (in_choices j)
      have same := (same_question_iff i q b j).mpr rfl
      simpa [trial, same, j, original_slots, disagree_same, u] using hb
    simp only [if_true]
    omega

/-- The numerical event bound is coefficientwise, so every monotone finite expectation preserves it. -/
theorem averaged_original_pair {W : Type} [LE W] (i : NumberedIncidence R V)
    (avg : ((Triple R × Table R) → Nat) → W)
    (mono : ∀ f g, (∀ x, f x ≤ g x) → avg f ≤ avg g) :
    avg (fun x => if wrongSignature x.2 x.1 then 3375 else 0) ≤
      avg (fun x => 1125 * actualRejections i x.2 x.1) := by
  exact mono _ _ (fun x => original_pair_count i x.2 x.1)

def baseClause : Triple Bool := ⟨false,false,true⟩
def alternateClause : Triple Bool := ⟨true,false,true⟩
def sharpLeft : List LocalAtom := [⟨baseClause,baseClause,baseClause⟩]
def sharpRight : List LocalAtom :=
  [⟨alternateClause,baseClause,baseClause⟩, ⟨baseClause,alternateClause,baseClause⟩,
   ⟨alternateClause,alternateClause,baseClause⟩]

/-- The permanently true third literal makes every word legal on the repeated positive clause. -/
theorem sharp_three : countOn addresses (hit (sharpLeft ++ sharpRight)) = 3 ∧
    (sharpLeft ++ sharpRight).all (fun w => w.x.z && w.y.z && w.z.z) = true := by decide

#print axioms nonempty_zero_marginals_full
#print axioms three_bad_addresses
#print axioms same_question_quota
#print axioms original_pair_count
#print axioms averaged_original_pair
#print axioms sharp_three
end ThreeDevice

