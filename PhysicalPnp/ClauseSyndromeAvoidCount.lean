import PhysicalPnp.ClauseSyndromeIndependent
import PhysicalPnp.ClauseFrontierFlatCount

/-! Count words in a public affine binary space that omit at least one
coefficient from each forbidden set. A leaf has one fixed-one equation per
distinct required site, even when forbidden sets overlap or repeat. -/
namespace PhysicalPnp.ClauseSyndrome.Avoid

open ClauseLocalAffine (Bits Equation Satisfies)
open ClauseFrontierFlatCount (space affineCount pinned)
open ClauseFrontierFlatCount.Rank (Report)

def ones (x : Bits k) : Signal k := Finset.univ.filter fun i=>x i

@[simp] theorem mem_ones (x : Bits k) (i : Fin k) : i∈ones x ↔ x i=true := by simp [ones]

def bit (u : Signal k) (i : Fin k) := decide (i∈u)

@[simp] theorem ones_bit (u : Signal k) : ones (bit u)=u := by ext; simp [bit]

@[simp] theorem bit_ones (x : Bits k) : bit (ones x)=x := by funext i; simp [bit]

def Avoids (bad : List (Signal k)) (u : Signal k) : Prop := ∀s∈bad, ¬s⊆u

/-- Specification only. The executable count below never forms this set. -/
def words (es : List (Equation k)) (bad : List (Signal k)) (need : Signal k) :=
  (space es).filter (fun x=>decide (need⊆ones x) && bad.all (fun s=> !decide (s⊆ones x)))

theorem mem_words (es : List (Equation k)) (bad : List (Signal k)) (need : Signal k) (x : Bits k) :
    x∈words es bad need ↔ Satisfies es x ∧ need⊆ones x ∧ Avoids bad (ones x) := by
  simp [words,Avoids,and_assoc]

def pins (need : Signal k) : List (Fin k×Bool) :=
  ((List.finRange k).filter fun j=>decide (j∈need)).map fun j=>(j,true)

theorem pins_length (s : Signal k) : (pins s).length≤k := by
  simpa [pins] using List.length_filter_le (fun j=>decide (j∈s)) (List.finRange k)

theorem force_iff (es : List (Equation k)) (s : Signal k) (x : Bits k) :
    Satisfies (pinned es (pins s)) x ↔ Satisfies es x ∧ s⊆ones x := by
  rw [ClauseFrontierFlatCount.pinned_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    exact (mem_ones ..).mpr (h (i,true) (by simp [pins,hi]))
  · intro h l hl
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hl
    exact (mem_ones ..).mp (h (by simpa using (List.mem_filter.mp mem).2))

theorem words_cons (es : List (Equation k)) (s : Signal k) (bad : List (Signal k)) (need : Signal k) :
    words es (s::bad) need=words es bad need \ words es bad (need∪s) := by
  ext x
  simp only [Finset.mem_sdiff,mem_words,Finset.union_subset_iff,Avoids,List.mem_cons,forall_eq_or_imp]
  tauto

theorem words_sub (es : List (Equation k)) (bad : List (Signal k)) (p q : Signal k) (sub : p⊆q) :
    words es bad q ⊆ words es bad p := by
  intro x hx
  obtain ⟨sat,inc,exc⟩ := (mem_words ..).mp hx
  exact (mem_words ..).mpr ⟨sat,sub.trans inc,exc⟩

/-- Conditional inclusion–exclusion. Counting the second child imposes all
bits in the next forbidden set; natural subtraction removes exactly that
subset of the first child's words. -/
def tally (es : List (Equation k)) : List (Signal k) → Signal k → Report
  | [],need =>
    let fit := ClauseFrontierFlatCount.Rank.report (pinned es (pins need))
    ⟨fit.value,fit.fits,fit.work+10*(k+1)^2+2*(es.length+1)⟩
  | s::ss,need =>
    let whole := tally es ss need
    let blocked := tally es ss (need∪s)
    ⟨whole.value-blocked.value,whole.fits+blocked.fits,
      whole.work+blocked.work+8*(k+1)^2⟩

theorem tally_value (es : List (Equation k)) (bad : List (Signal k)) (need : Signal k) :
    (tally es bad need).value=(words es bad need).card := by
  induction bad generalizing need with
  | nil =>
    change affineCount (pinned es (pins need))=_
    rw [ClauseFrontierFlatCount.affineCount_eq]
    congr 1; ext x
    simp [mem_words,force_iff,Avoids]
  | cons s ss ih =>
    rw [words_cons,Finset.card_sdiff (words_sub es ss need (need∪s) Finset.subset_union_left)]
    exact congrArg₂ Nat.sub (ih need) (ih (need∪s))

theorem positive (es : List (Equation k)) (bad : List (Signal k)) :
    0<(tally es bad ∅).value ↔ ∃x, Satisfies es x ∧ Avoids bad (ones x) := by
  rw [tally_value,Finset.card_pos]
  simp [Finset.Nonempty,mem_words]

theorem count_cap (es : List (Equation k)) (bad : List (Signal k)) (need : Signal k) :
    (tally es bad need).value≤2^k := by
  rw [tally_value]
  exact (Finset.card_le_card (Finset.filter_subset ..)).trans
    ((ClauseFrontierFlatCount.affineCount_eq es) ▸ ClauseFrontierFlatCount.affineCount_le es)

theorem tally_fits (es : List (Equation k)) (bad : List (Signal k)) (need : Signal k) :
    (tally es bad need).fits=2^bad.length := by
  induction bad generalizing need with
  | nil => rfl
  | cons s ss ih => simp [tally,ih,pow_succ]; omega

end PhysicalPnp.ClauseSyndrome.Avoid
