import PhysicalPnp.Transmission
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
A pin experiment on an arbitrary subset reports whether it contains any
member of an unknown witness family. A deterministic batch must output a
witness whenever the family is nonempty. Local computation is unrestricted.
For the version also reporting an empty family, see G. O. H. Katona,
https://www.renyi.hu/~ohkatona/paper_127.pdf, and D. Gerbner and M. Vizer,
https://doi.org/10.1016/j.dam.2019.11.016.
-/

namespace PhysicalPnp.PinBatchSearch

variable {A : Type*} [DecidableEq A]

def reply (w q : Finset A) : Bool := decide ((w ∩ q).Nonempty)

/-- The full vector is stored as the set of indices returning yes. -/
def answers {k : ℕ} (Q : Fin k → Finset A) (w : Finset A) : Finset (Fin k) :=
  Finset.univ.filter fun i => reply w (Q i)

theorem mem_answers (Q : Fin k → Finset A) (w : Finset A) (i : Fin k) :
    i ∈ answers Q w ↔ (w ∩ Q i).Nonempty := by simp [answers, reply]

theorem monotone_answers (Q : Fin k → Finset A) {v w : Finset A} (sub : v ⊆ w) :
    answers Q v ⊆ answers Q w := by
  intro i hi
  obtain ⟨x,hx⟩ := (mem_answers Q v i).mp hi
  obtain ⟨hv,hq⟩ := Finset.mem_inter.mp hx
  exact (mem_answers Q w i).mpr ⟨x,Finset.mem_inter.mpr ⟨sub hv,hq⟩⟩

def Nested (C : Finset (Finset A)) := ∀ v ∈ C, ∀ w ∈ C, v ⊆ w ∨ w ⊆ v

/-- Equal numbers of positive replies on comparable inputs imply that the
entire batch response agrees, including which experiments fired. -/
theorem batch_chain (Q : Fin k → Finset A) (C : Finset (Finset A)) (chain : Nested C) :
    (C.image (answers Q)).card ≤ k+1 := by
  have maps (s : Finset (Fin k)) : s.card ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  have inj : Set.InjOn (@Finset.card (Fin k)) (C.image (answers Q)).toSet := by
    intro s hs t ht eq
    obtain ⟨v,hv,rv⟩ := Finset.mem_image.mp hs
    obtain ⟨w,hw,rw'⟩ := Finset.mem_image.mp ht
    subst s
    subst t
    rcases chain v hv w hw with sub | sub
    · exact Finset.eq_of_subset_of_card_le (monotone_answers Q sub) eq.ge
    · exact (Finset.eq_of_subset_of_card_le (monotone_answers Q sub) eq.le).symm
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn Finset.card (fun s _ => maps s) inj

/-- Delete the member just reported, then ask the same solver again on
the remaining candidates. Its outputs are distinct on this nested chain.
The construction works inside any supplied pool, which allows size promises. -/
theorem removal_chain (f : Finset A → A) (pool : Finset A)
    (valid : ∀ w ⊆ pool, w.Nonempty → f w ∈ w) :
    ∃ C : Finset (Finset A), Nested C ∧ (∀ w ∈ C, w ⊆ pool ∧ w.Nonempty) ∧
      Set.InjOn f C ∧ C.image f = pool := by
  induction pool using Finset.strongInductionOn with
  | _ pool ih =>
    by_cases h : pool.Nonempty
    · let a := f pool
      have ha : a ∈ pool := valid pool (fun _ x => x) h
      let R := pool.erase a
      have sr : R ⊂ pool := Finset.erase_ssubset ha
      obtain ⟨C, nested, sub, inj, img⟩ := ih R sr
        (fun w hw hn => valid w (hw.trans (Finset.erase_subset _ _)) hn)
      have avoid (w) (hw : w ∈ C) : f w ≠ f pool := by
        have hit := Finset.mem_image_of_mem f hw
        rw [img] at hit
        exact (Finset.mem_erase.mp hit).1
      refine ⟨insert pool C, ?_, ?_, ?_, ?_⟩
      · intro v hv w hw
        rcases Finset.mem_insert.mp hv with hv' | iv <;> rcases Finset.mem_insert.mp hw with hw' | iw
        · subst v; subst w; exact Or.inl fun _ h => h
        · subst v; exact Or.inr ((sub _ iw).1.trans (Finset.erase_subset _ _))
        · subst w; exact Or.inl ((sub _ iv).1.trans (Finset.erase_subset _ _))
        · exact nested _ iv _ iw
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ⟨fun _ h => h,h⟩
        · exact ⟨(sub _ hw).1.trans (Finset.erase_subset _ _),(sub _ hw).2⟩
      · intro v hv w hw eq
        rcases Finset.mem_insert.mp hv with hv' | iv <;> rcases Finset.mem_insert.mp hw with hw' | iw
        · exact hv'.trans hw'.symm
        · subst v; exact (avoid _ iw eq.symm).elim
        · subst w; exact (avoid _ iv eq).elim
        · exact inj iv iw eq
      · rw [Finset.image_insert, img]
        exact Finset.insert_erase ha
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp [Nested],by simp,by simp,by simp⟩

theorem batch_lower (Q : Fin k → Finset A) (dec : Finset (Fin k) → A) (pool : Finset A)
    (valid : ∀ w ⊆ pool, w.Nonempty → dec (answers Q w) ∈ w) : pool.card ≤ k+1 := by
  obtain ⟨C, chain, _, _, outputs⟩ := removal_chain (dec ∘ answers Q) pool valid
  rw [← outputs, ← Finset.image_image]
  exact Finset.card_image_le.trans (batch_chain Q C chain)

def singletonMasks (k : ℕ) (i : Fin k) : Finset (Fin (k+1)) := {i.castSucc}

def pick (k : ℕ) (ans : Finset (Fin k)) : Fin (k+1) :=
  if h : ans.Nonempty then (ans.min' h).castSucc else Fin.last k

theorem singleton_correct (w : Finset (Fin (k+1))) (hn : w.Nonempty) :
    pick k (answers (singletonMasks k) w) ∈ w := by
  have test (i : Fin k) : i ∈ answers (singletonMasks k) w ↔ i.castSucc ∈ w := by
    rw [mem_answers]; simp [singletonMasks, Finset.Nonempty]
  unfold pick
  split
  · exact (test _).mp (Finset.min'_mem _ _)
  · rename_i none
    obtain ⟨x,hx⟩ := hn
    by_cases last : x = Fin.last k
    · exact last ▸ hx
    · obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last last
      exact (none ⟨i,(test i).mpr hx⟩).elim

/-- Mere existence needs one unrestricted pool measurement even when the
empty relation is possible. -/
theorem decide_nonempty [Fintype A] (w : Finset A) : reply w Finset.univ = true ↔ w.Nonempty := by
  simp [reply]

theorem singleton_info [Fintype A] (Q : Fin k → Finset A) (dec : Finset (Fin k) → A)
    (valid : ∀ a, dec (answers Q {a}) = a) : Fintype.card A ≤ 2^k := by
  have inj : Function.Injective (fun a : A => answers Q {a}) := by
    intro a b eq
    simpa only [valid] using congrArg dec eq
  simpa using Fintype.card_le_of_injective _ inj

def coord (s : ℕ) (i : Fin s) : Finset (Transmission.Word s) := Finset.univ.filter fun x => x i

def bits (ans : Finset (Fin s)) : Transmission.Word s := fun i => decide (i ∈ ans)

theorem unique_word (a : Transmission.Word s) : bits (answers (coord s) {a}) = a := by
  funext i
  cases h : a i <;> simp [bits,mem_answers,coord,h]

theorem unrestricted_word (Q : Fin k → Finset (Transmission.Word s))
    (dec : Finset (Fin k) → Transmission.Word s)
    (valid : ∀ w, w.Nonempty → dec (answers Q w) ∈ w) : 2^s ≤ k+1 := by
  simpa [Transmission.Word, Fintype.card_fun] using batch_lower Q dec Finset.univ (fun w _ => valid w)

end PhysicalPnp.PinBatchSearch
