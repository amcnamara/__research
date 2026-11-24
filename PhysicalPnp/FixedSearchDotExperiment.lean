import PhysicalPnp.FixedSearchDotDialogue
import PhysicalPnp.FixedSearchDotWitnessFiles
import PhysicalPnp.FixedSearchDotWitnessSize
import PhysicalPnp.FixedSearchSharedTests

/-! Distributional failure of checked witness search on the unpadded raw
inner-product family. The restriction is on the first guest query alone.
The probe can inspect both complete local pieces and retain any answers to
subsequent queries. Every input file in the experiment has a unique model. -/
namespace PhysicalPnp.FixedSearch.DotExperiment

open QuantumRawParity (Bits)
open ClockedDescription (decode)
open ClockedDescription.SharedTests (misses)
open Crossing.Preparation (Dialog transcript)
open DotWitness (file query prefixBits suffix)

def raw (p : Bits n × Bits n) : Word := file p.1 p.2

def cutoff (n : ℕ) := 1 + (2*(DotWitness.width n).size+3)*(24*n+5)

theorem valid (p : Bits n × Bits n) : (raw p).length ≤ cutoff n ∧ HistoryCNF.BinarySAT (raw p) :=
  ⟨(DotWitness.raw_size p.1 p.2).1, DotWitness.satisfiable p.1 p.2⟩

/-- Precompose the two local inputs independently, keeping every message
and its sender. -/
def pull (left right : B → A) : {h : ℕ} → Dialog A h → Dialog B h
  | _, .done => .done
  | _, .left f next => .left (f ∘ left) (fun bit => pull left right (next bit))
  | _, .right f next => .right (f ∘ right) (fun bit => pull left right (next bit))

theorem pull_transcript (left right : B → A) (D : Dialog A h) (a b : B) :
    transcript (pull left right D) a b = transcript D (left a) (right b) := by
  induction D with
  | done => rfl
  | left f next ih => simp only [pull,transcript,Function.comp_apply,ih]
  | right f next ih => simp only [pull,transcript,Function.comp_apply,ih]

/-- A clocked guest with a valid program/timeout pair can give its actual
reply on the first query by an h-bit two-way dialogue on the raw file halves. -/
def Limited (n h : ℕ) (c : Word) : Prop :=
  let (i,u) := (OracleCantorCode.rank c).unpair
  i ≤ u → ∃ (D : Dialog Word h) (read : Word → Bits h → Bool),
    ∀ a b : Bits n, read (suffix b) (transcript D (prefixBits a) (suffix b)) =
      Program.answer (catalog i) u (query a b)

private theorem misses_of_first (a b : Bits n) (ask : Word → Bool)
    (wrong : ask (query a b) ≠ DotDialogue.dot a b) : trial ask (file a b) = none := by
  cases out : trial ask (file a b) with
  | none => rfl
  | some w => exact False.elim (wrong (DotWitness.first_reply a b ask (by simp [out])))

/-- Includes ineligible descriptions, which fail on every file. For an eligible
guest each erroneous first answer prevents a checked witness, regardless of
all later computation and output storage. -/
theorem frequent (n h : ℕ) (c : Word) (small : h+2 ≤ n) (limited : Limited n h c) :
    Fintype.card (Bits n × Bits n) ≤ 4*(misses (@raw n) c).card := by
  let i := (OracleCantorCode.rank c).unpair.1
  let u := (OracleCantorCode.rank c).unpair.2
  by_cases listed : i ≤ u
  · obtain ⟨D,read,first⟩ := limited listed
    change ∀ a b : Bits n, read (suffix b) (transcript D (prefixBits a) (suffix b)) =
      Program.answer (catalog i) u (query a b) at first
    let protocol := pull (@prefixBits n) (@suffix n) D
    let reply (b : Bits n) (z : Bits h) := read (suffix b) z
    have subset : DotDialogue.errors protocol reply ⊆ misses (@raw n) c := by
      intro p hp
      obtain ⟨a,b⟩ := p
      have bad := (Finset.mem_filter.mp hp).2
      change read (suffix b) (transcript (pull (@prefixBits n) (@suffix n) D) a b)
        ≠ DotDialogue.dot a b at bad
      rw [pull_transcript,first] at bad
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change (if i ≤ u then trial (Program.answer (catalog i) u) (file a b) else none).isNone=true
      rw [if_pos listed,misses_of_first _ _ _ bad]
      rfl
    calc
      _ = 2^(2*n) := by simp [Bits,Fintype.card_fun,pow_mul',pow_two]
      _ ≤ _ := DotDialogue.quarter protocol reply small
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card subset)
  · have all : misses (@raw n) c = Finset.univ := by
      ext p
      simp only [misses,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      change (if i ≤ u then trial _ _ else none).isNone = true
      rw [if_neg listed]
      rfl
    rw [all,Finset.card_univ]
    omega

/-- The same list of raw satisfiable files defeats every member of the given
catalogue. Each eligible description may have its own protocol and budget. -/
theorem suite (n m : ℕ) (C : Finset Word) (short : ∀ c∈C, c.length≤m)
    (limited : ∀ c∈C, ∃ h, h+2≤n ∧ Limited n h c) :
    ∃ files : List Word, files.length=4*(m+1) ∧
      (∀ x∈files, x.length≤cutoff n ∧ HistoryCNF.BinarySAT x ∧ ∃ p : Bits n × Bits n, x=raw p) ∧
      ∀ c∈C, ∃ x∈files, decode c x=none := by
  obtain ⟨tests,detected⟩ := ClockedDescription.SharedTests.small_suite (@raw n) C m 4
    (by decide) short (fun c hc => by
      obtain ⟨h,small,lim⟩ := limited c hc
      exact frequent n h c small lim)
  refine ⟨List.ofFn (fun j => raw (tests j)),List.length_ofFn,?_,?_⟩
  · intro x member
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
    exact ⟨(valid _).1,(valid _).2,tests j,rfl⟩
  · intro c member
    obtain ⟨j,failed⟩ := detected c member
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,failed⟩

/-- If all words below the description cutoff meet this access hypothesis,
the list passes the existing executable whole-catalogue verifier. -/
theorem list_certificate (n m : ℕ) (limited : ∀ c : Word, c.length≤m → ∃ h, h+2≤n ∧ Limited n h c) :
    ∃ xs : List Word, xs.length=4*(m+1) ∧ ClockedDescription.SharedTests.verify m (cutoff n) xs=true := by
  apply ClockedDescription.SharedTests.list_certificate (@raw n) m 4 (cutoff n) (by decide) valid
  intro c short
  obtain ⟨h,small,lim⟩ := limited c short
  exact frequent n h c small lim

end PhysicalPnp.FixedSearch.DotExperiment
