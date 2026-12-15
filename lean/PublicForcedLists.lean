import Mathlib.Data.Finset.Card

/-!
Lists contain forbidden public answers. A sound list has some impossible answer
whose opposite is feasible. Which position works need not be recognizable.

The class assumptions below isolate the use of complexity theory. The note
supplies the bounded nondeterministic guess and the deterministic closure
maps for the application to public trials. No cost model is axiomatized here.
-/

namespace PublicForcedLists

variable {X : Type*}

abbrev Atom (X : Type*) := X × Bool
abbrev Test (X : Type*) := Atom X → Prop

def flip (a : Atom X) : Atom X := (a.1, !a.2)

theorem flip_flip (a : Atom X) : flip (flip a) = a := by simp [flip]

def hits (D : Test X) (L : Finset (Atom X)) : Prop := ∃ a ∈ L, D a

def few (E : Test X) (k : ℕ) (L : Finset (Atom X)) : Prop :=
  ∃ T : Finset (Atom X), T.card ≤ k ∧ ∀ a ∈ L, a ∉ T → E a

def sound (E : Test X) (L : Finset (Atom X)) : Prop :=
  ∃ a ∈ L, ¬E a ∧ E (flip a)

variable [DecidableEq X]

/-- Positions with all but at most j other answers extendible inside a list
where no previous prohibition has been encountered. -/
def suspect (A : Finset (Atom X) → Prop) (E D : Test X) (j : ℕ) (a : Atom X) : Prop :=
  ∃ L, A L ∧ ¬hits D L ∧ a ∈ L ∧ few E j (L.erase a)

def safe (E D : Test X) : Prop := ∀ a, D a → ¬E a ∧ ¬D (flip a)

/-- Freeze previous decisions. A new prohibition is added only in the absence
of a conflicting old or new one. -/
def extend (D S : Test X) (a : Atom X) : Prop :=
  D a ∨ (S a ∧ ¬S (flip a) ∧ ¬D (flip a))

omit [DecidableEq X] in
theorem safe_extend {E D S : Test X} (hd : safe E D) (hs : ∀ a, S a → ¬E a) :
    safe E (extend D S) := by
  intro a ha
  constructor
  · rcases ha with h|h
    · exact (hd a h).1
    · exact hs a h.1
  · intro h
    rcases h with h|h
    · exact ha.elim (fun d => (hd a d).2 h) (fun s => s.2.2 h)
    · rw [flip_flip] at h
      exact ha.elim h.2.2 (fun s => s.2.1 h.1)

/-- One violation of the proposed disjointness would leave an unhit list
with no more than j infeasible answers. -/
theorem suspect_disjoint {A : Finset (Atom X) → Prop} {E D : Test X} {j : ℕ}
    (prior : ∀ L, A L → few E j L → hits D L) :
    ∀ a, suspect A E D j a → ¬ E a := by
  rintro a ⟨L,hL,miss,_,T,hT,rest⟩ ha
  apply miss
  apply prior L hL
  refine ⟨T,hT,?_⟩
  intro b hb outside
  by_cases h : b = a
  · exact h.symm ▸ ha
  · exact rest b (Finset.mem_erase.mpr ⟨h,hb⟩) outside

theorem step {A : Finset (Atom X) → Prop} {E D S : Test X} {j : ℕ}
    (hd : safe E D) (hs : ∀ a, S a → ¬E a)
    (cover : ∀ a, suspect A E D j a → S a)
    (L : Finset (Atom X)) (hL : A L) (g : sound E L) (low : few E (j+1) L) :
    hits (extend D S) L := by
  by_cases old : hits D L
  · obtain ⟨a,ha,d⟩ := old
    exact ⟨a,ha,Or.inl d⟩
  obtain ⟨a,ha,na,yes⟩ := g
  obtain ⟨T,ht,rest⟩ := low
  have bad : a ∈ T := by_contra fun h => na (rest a ha h)
  refine ⟨a,ha,Or.inr ⟨cover a ⟨L,hL,old,ha,?_⟩,fun h => hs _ h yes,
    fun h => (hd _ h).1 yes⟩⟩
  refine ⟨T.erase a,?_,?_⟩
  · exact Nat.le_of_succ_le_succ ((Finset.card_erase_add_one bad).le.trans ht)
  · intro b hb outside
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hb
    exact rest b mem (fun h => outside (Finset.mem_erase.mpr ⟨ne,h⟩))

/-- The projection rule uses list balance in the handwritten application.
The last rule is just deterministic separation of disjoint predicates
from the nondeterministic class. -/
structure Closure (A : Finset (Atom X) → Prop) (E : Test X)
    (P NP : Test X → Prop) : Prop where
  empty : P (fun _ => False)
  freeze : ∀ D S, P D → P S → P (extend D S)
  possible : NP E
  project : ∀ D j, P D → NP (suspect A E D j)
  separate : ∀ B C, NP B → NP C → (∀ a, B a → ¬C a) →
    ∃ S, P S ∧ (∀ a, B a → S a) ∧ (∀ a, S a → ¬C a)

theorem cover_up_to {A : Finset (Atom X) → Prop} {E : Test X}
    {P NP : Test X → Prop} (rules : Closure A E P NP)
    (soundness : ∀ L, A L → sound E L) (k : ℕ) :
    ∃ D, P D ∧ safe E D ∧ ∀ L, A L → few E k L → hits D L := by
  induction k with
  | zero =>
    refine ⟨_,rules.empty,fun _ h => False.elim h,?_⟩
    rintro L hL ⟨T,ht,rest⟩
    obtain ⟨a,ha,na,_⟩ := soundness L hL
    have eq := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    exact False.elim (na (rest a ha (by simp [eq])))
  | succ j ih =>
    obtain ⟨D,pd,hd,prior⟩ := ih
    obtain ⟨S,ps,cover,hs⟩ := rules.separate _ _ (rules.project D j pd)
      rules.possible (suspect_disjoint prior)
    exact ⟨_,rules.freeze D S pd ps,safe_extend hd hs,
      fun L hL => step hd hs cover L hL (soundness L hL)⟩

/-- Run the *same* predicate on each public input. Default false if neither
answer was prohibited. -/
theorem bounded_reader {A : Finset (Atom X) → Prop} {E : Test X}
    {P NP : Test X → Prop} (rules : Closure A E P NP)
    (soundness : ∀ L, A L → sound E L) (k : ℕ) (budget : ∀ L, A L → few E k L) :
    ∃ D, P D ∧ safe E D ∧ ∀ R : X → Bool, (∀ x, R x = true ↔ D (x,false)) →
      ∀ L, A L → ∃ a ∈ L, R a.1 ≠ a.2 := by
  obtain ⟨D,pd,hd,hitsAll⟩ := cover_up_to rules soundness k
  refine ⟨D,pd,hd,?_⟩
  intro R defn L hL
  obtain ⟨⟨x,b⟩,mem,d⟩ := hitsAll L hL (budget L hL)
  refine ⟨(x,b),mem,?_⟩
  change R x ≠ b
  cases b
  · rw [(defn x).mpr d]
    decide
  · exact fun h => (hd _ d).2 ((defn x).mp h)

#print axioms safe_extend
#print axioms suspect_disjoint
#print axioms step
#print axioms cover_up_to
#print axioms bounded_reader

end PublicForcedLists
