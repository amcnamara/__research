import Std.Tactic

/-! Relative certificates for total functions of a finite Boolean table. -/
namespace AdaptiveOracle

abbrev Word (n : Nat) := Fin n → Bool
abbrev Mask (n : Nat) := Fin n → Bool

def Agrees (s : Mask n) (x y : Word n) : Prop :=
  ∀ i, s i = true → x i = y i

def Apart (s t : Mask n) : Prop :=
  ∀ i, s i = true → t i ≠ true

def flip (x : Word n) (s : Mask n) : Word n :=
  fun i => if s i then !(x i) else x i

def disagreement (s : Mask n) (x y : Word n) : Mask n :=
  fun i => s i && (x i != y i)

structure Round (n : Nat) where
  sites : Mask n
  reference : Word n

/-- The most recent round is at the head. The initial pins can be arbitrary. -/
def pins (base : Mask n) : List (Round n) → Mask n
  | [] => base
  | r :: rs => fun i => r.sites i || pins base rs i

/-- The real word determines every reported bit. The choice of the next
reference and its certificate may depend on all the previous reports. -/
inductive Honest (f : Word n → α) (actual : Word n) (base : Mask n) :
    List (Round n) → Prop
  | nil : Honest f actual base []
  | step {rs : List (Round n)} {r : Round n} (past : Honest f actual base rs)
      (consistent : Agrees (pins base rs) r.reference actual)
      (forces : ∀ x, Agrees (pins base rs) x actual → Agrees r.sites x r.reference →
        f x = f r.reference) : Honest f actual base (r :: rs)

def Sensitive (f : Word n → α) (z : Word n) (s : Mask n) : Prop :=
  (∃ i, s i = true) ∧ f (flip z s) ≠ f z

def Packing (f : Word n → α) (z : Word n) (blocks : List (Mask n)) : Prop :=
  blocks.Pairwise Apart ∧ ∀ s ∈ blocks, Sensitive f z s

/-- This is the upper-bound formulation of block sensitivity at one word. -/
def AtMost (f : Word n → α) (z : Word n) (b : Nat) : Prop :=
  ∀ blocks, Packing f z blocks → blocks.length ≤ b

/-- One explicit repair for each reference whose output differs from the
chosen completion's output. This operation needs no causal choice function. -/
def repairs [DecidableEq α] (f : Word n → α) (z : Word n) :
    List (Round n) → List (Mask n)
  | [] => []
  | r :: rs =>
    if f r.reference = f z then repairs f z rs
    else disagreement r.sites z r.reference :: repairs f z rs

private theorem flip_on (s : Mask n) (x y : Word n) :
    Agrees s (flip x (disagreement s x y)) y := by
  intro i hi
  cases hx : x i <;> cases hy : y i <;> simp [flip, disagreement, hi, hx, hy]

private theorem flip_agrees (x y : Word n) (s : Mask n) (i : Fin n)
    (h : x i = y i) : flip x (disagreement s x y) i = x i := by
  simp [flip, disagreement, h]

private theorem supported [DecidableEq α] {f : Word n → α} {z : Word n}
    {rs : List (Round n)} {s : Mask n} (hs : s ∈ repairs f z rs) (base : Mask n) :
    ∀ i, s i = true → pins base rs i = true := by
  induction rs with
  | nil => simp [repairs] at hs
  | cons r rs ih =>
    simp only [repairs] at hs
    split at hs
    · intro i hi
      simp [pins, ih hs i hi]
    · rcases List.mem_cons.mp hs with eq | old
      · subst s
        intro i hi
        by_cases hit : r.sites i = true
        · simp [pins, hit]
        · simp [disagreement, hit] at hi
      · intro i hi
        simp [pins, ih old i hi]

private theorem nonempty_of_change {f : Word n → α} {z : Word n} {s : Mask n}
    (hc : f (flip z s) ≠ f z) : ∃ i, s i = true := by
  by_cases present : (List.ofFn s).contains true = true
  · exact List.mem_ofFn.mp (List.contains_iff_mem.mp present)
  · apply False.elim
    apply hc
    apply congrArg f
    funext i
    have hi : s i ≠ true := fun h =>
      present (List.contains_iff_mem.mpr (List.mem_ofFn.mpr ⟨i, h⟩))
    simp [flip, hi]

/-- Every unlike reference has its own nonempty sensitive block at this
same completion, even if the requested coordinate sets overlap. -/
theorem extracted_packing [DecidableEq α] {f : Word n → α} {actual z : Word n}
    {base : Mask n} {rs : List (Round n)} (h : Honest f actual base rs)
    (hz : Agrees (pins base rs) z actual) : Packing f z (repairs f z rs) := by
  induction h with
  | nil => simp [repairs, Packing]
  | @step rs r past consistent forces ih =>
    have earlier : Agrees (pins base rs) z actual :=
      fun i hi => hz i (by simp [pins, hi])
    have old := ih earlier
    simp only [repairs]
    split
    · exact old
    · rename_i different
      let s := disagreement r.sites z r.reference
      have stable (i : Fin n) (hi : pins base rs i = true) :
          z i = r.reference i := (earlier i hi).trans (consistent i hi).symm
      have hflip : f (flip z s) = f r.reference := forces _
        (fun i hi => (flip_agrees z r.reference r.sites i (stable i hi)).trans (earlier i hi))
        (flip_on r.sites z r.reference)
      have changed : f (flip z s) ≠ f z := fun eq => different (hflip.symm.trans eq)
      refine ⟨List.pairwise_cons.mpr ⟨?_, old.1⟩, ?_⟩
      · intro t ht i hs hi
        have equal := stable i (supported ht base i hi)
        simp [s, disagreement, equal] at hs
      · intro t ht
        rcases List.mem_cons.mp ht with eq | before
        · subst t
          exact ⟨nonempty_of_change changed, changed⟩
        · exact old.2 _ before

/-- A packing supported on still-free sites can be appended in its entirety. -/
theorem residual_budget [DecidableEq α] {f : Word n → α} {actual z : Word n}
    {base : Mask n} {rs : List (Round n)} {b : Nat} (h : Honest f actual base rs)
    (hz : Agrees (pins base rs) z actual) (budget : AtMost f z b)
    (free : List (Mask n)) (hp : Packing f z free)
    (avoids : ∀ t ∈ free, Apart (pins base rs) t) :
    (repairs f z rs).length + free.length ≤ b := by
  have past := extracted_packing h hz
  rw [← List.length_append]
  apply budget
  refine ⟨List.pairwise_append.mpr ⟨past.1, hp.1, ?_⟩, ?_⟩
  · intro s hs t ht i hi
    exact avoids t ht i (supported hs base i hi)
  · intro s hs
    rcases List.mem_append.mp hs with old | new
    · exact past.2 _ old
    · exact hp.2 _ new

/-- One additional compatible output gives one additional fresh block. -/
theorem live_budget [DecidableEq α] {f : Word n → α} {actual z w : Word n}
    {base : Mask n} {rs : List (Round n)} {b : Nat} (h : Honest f actual base rs)
    (hz : Agrees (pins base rs) z actual) (hw : Agrees (pins base rs) w actual)
    (different : f w ≠ f z) (budget : AtMost f z b) :
    (repairs f z rs).length + 1 ≤ b := by
  let allSites : Mask n := fun _ => true
  let s := disagreement allSites z w
  have whole : flip z s = w := funext (fun i => flip_on allSites z w i rfl)
  have changed : f (flip z s) ≠ f z := by rwa [whole]
  apply residual_budget h hz budget [s]
  · refine ⟨by simp, ?_⟩
    intro t ht
    have eq : t = s := by simpa using ht
    exact eq ▸ And.intro (nonempty_of_change changed) changed
  · intro t ht i hi
    have eq : t = s := by simpa using ht
    have same := (hz i hi).trans (hw i hi).symm
    simp [eq, s, disagreement, same]

private theorem every_reference_counts [DecidableEq α] {f : Word n → α}
    {z : Word n} {rs : List (Round n)}
    (each : ∀ r ∈ rs, f r.reference ≠ f z) : (repairs f z rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [repairs, each r (by simp), ih (fun t ht => each t (by simp [ht]))]

/-- In a positive-reference transcript every round contributes a distinct
sensitive block at every compatible zero, including in a final all-zero cube. -/
theorem positive_zero_blocks {f : Word n → Bool} {actual z : Word n}
    {base : Mask n} {rs : List (Round n)} (h : Honest f actual base rs)
    (pos : ∀ r ∈ rs, f r.reference = true) (hz : Agrees (pins base rs) z actual)
    (zero : f z = false) :
    (repairs f z rs).length = rs.length ∧ Packing f z (repairs f z rs) :=
  ⟨every_reference_counts (fun r hr => by simp [pos r hr, zero]), extracted_packing h hz⟩

/-- At the beginning of the next paid positive-reference round a zero and
a one both extend the pins. That round already fits the zero-side budget. -/
theorem positive_paid_round {f : Word n → Bool} {actual z w : Word n}
    {base : Mask n} {rs : List (Round n)} {b : Nat} (h : Honest f actual base rs)
    (pos : ∀ r ∈ rs, f r.reference = true) (hz : Agrees (pins base rs) z actual)
    (hw : Agrees (pins base rs) w actual) (zero : f z = false)
    (one : f w = true) (budget : AtMost f z b) : rs.length + 1 ≤ b := by
  have diff : f w ≠ f z := by simp [one, zero]
  have bound := live_budget h hz hw diff budget
  rwa [every_reference_counts (fun r hr => by simp [pos r hr, zero])] at bound

private theorem count_two [DecidableEq α] {f : Word n → α} {z w : Word n}
    (different : f w ≠ f z) (rs : List (Round n)) :
    rs.length ≤ (repairs f z rs).length + (repairs f w rs).length := by
  induction rs with
  | nil => simp [repairs]
  | cons r rs ih =>
    by_cases a : f r.reference = f z <;> by_cases b : f r.reference = f w
    · exact False.elim (different (b.symm.trans a))
    all_goals simp [repairs, a, b, different, Ne.symm different] <;> omega

/-- A nonconstant residual cube can survive only this many mixed-label
rounds, independent of the number of available labels. -/
theorem mixed_live_rounds [DecidableEq α] {f : Word n → α} {actual z w : Word n}
    {base : Mask n} {rs : List (Round n)} {bz bw : Nat} (h : Honest f actual base rs)
    (hz : Agrees (pins base rs) z actual) (hw : Agrees (pins base rs) w actual)
    (different : f w ≠ f z) (atZ : AtMost f z bz) (atW : AtMost f w bw) :
    rs.length + 2 ≤ bz + bw := by
  have a := live_budget h hz hw different atZ
  have b := live_budget h hw hz (Ne.symm different) atW
  have c := count_two different rs
  omega

/-- After the last allowed batch, evaluating any compatible completion
returns the actual label. The conclusion also covers zero block sensitivity. -/
theorem final_completion [DecidableEq α] {f : Word n → α} {actual w : Word n}
    {base : Mask n} {rs : List (Round n)} {b : Nat} (h : Honest f actual base rs)
    (hw : Agrees (pins base rs) w actual) (bound : ∀ x, AtMost f x b)
    (stop : 2 * b - 1 ≤ rs.length) : f w = f actual := by
  by_cases equal : f w = f actual
  · exact equal
  · have impossible := mixed_live_rounds h (fun _ _ => rfl) hw equal (bound actual) (bound w)
    omega

#print axioms extracted_packing
#print axioms residual_budget
#print axioms positive_zero_blocks
#print axioms positive_paid_round
#print axioms mixed_live_rounds
#print axioms final_completion

end AdaptiveOracle
