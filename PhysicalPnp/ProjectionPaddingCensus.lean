import PhysicalPnp.ProjectionPaddingDiagonal
import PhysicalPnp.OracleCantorCode

/-! A bounded executable experiment for any numbered family of readers.
The digit bound controls search effort only. A reported raw file is permanent
as the bound increases. The same experiment is defined on either answer
to P versus NP. -/
namespace PhysicalPnp.ProjectionPadding.Census

open Diagonal (Width)
open OracleCantorCode (rank unrank)

private def firstHit (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | b+1 => match firstHit p b with
    | some i => some i
    | none => if p b then some b else none

private theorem hit_sound {p : ℕ → Bool} {b i : ℕ} (ok : firstHit p b=some i) : p i=true := by
  induction b generalizing i with
  | zero => simp [firstHit] at ok
  | succ b ih =>
    cases early : firstHit p b with
    | some j => have eq : j=i := by simpa [firstHit,early] using ok
                exact eq ▸ ih early
    | none => cases latest : p b <;> simp_all [firstHit]

private theorem persists {p : ℕ → Bool} {b c i : ℕ} (le : b≤c) (early : firstHit p b=some i) :
    firstHit p c=some i := by
  induction c,le using Nat.le_induction with
  | base => exact early
  | succ c _ ih => simp [firstHit,ih]

private theorem appears {p : ℕ → Bool} (i : ℕ) (hit : p i=true) : ∃ j, firstHit p (i+1)=some j := by
  cases early : firstHit p i <;> simp [firstHit,early,hit]

private def degree (i prior : ℕ) := max (i+1) prior.size
private def output (i prior code : ℕ) := record (degree i prior) (unrank code)
private def fails (R : ℕ → Language) (i prior code : ℕ) :=
  let x:=output i prior code
  R i.unpair.1 x != HistoryCNF.binarySATLanguage (unrank code)

def next? (R : ℕ → Language) (b i prior : ℕ) : Option Word :=
  (firstHit (fails R i prior) b).map (output i prior)

/-- Try at most b source codes for each stage up to i. The file itself
contains the padded formula only. The tester identity and stage stay outside. -/
def sample (R : ℕ → Language) (b : ℕ) : ℕ → Option Word
  | 0 => next? R b 0 0
  | i+1 => (sample R b i).bind (fun previous => next? R b (i+1) previous.length)

private theorem next_stable {R : ℕ → Language} {b c i prior : ℕ} {x : Word} (le : b≤c)
    (yes : next? R b i prior=some x) : next? R c i prior=some x := by
  obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp yes
  simp [next?,persists le found]

theorem stable {R : ℕ → Language} {b c i : ℕ} {x : Word} (le : b≤c) (yes : sample R b i=some x) :
    sample R c i=some x := by
  induction i generalizing x with
  | zero => exact next_stable le yes
  | succ i ih =>
    obtain ⟨earlier,found,reached⟩ := Option.bind_eq_some_iff.mp yes
    simpa [sample,ih found] using next_stable le reached

theorem unique {R : ℕ → Language} {b c i : ℕ} {x y : Word} (left : sample R b i=some x)
    (right : sample R c i=some y) : x=y :=
  Option.some.inj ((stable (le_max_left b c) left).symm.trans (stable (le_max_right b c) right))

private theorem next_facts {R : ℕ → Language} {b i prior : ℕ} {x : Word} (yes : next? R b i prior=some x) :
    R i.unpair.1 x ≠ HistoryCNF.binarySATLanguage x ∧ (Width x)^(i+1)≤x.length ∧
      0<Width x ∧ prior<x.length := by
  obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp yes
  let d:=degree i prior
  have raw : HistoryCNF.binarySATLanguage (output i prior j)=HistoryCNF.binarySATLanguage (unrank j) :=
    sat_prepend _ _
  have miss : R i.unpair.1 (output i prior j) ≠ HistoryCNF.binarySATLanguage (output i prior j) := by
    rw [raw]
    exact bne_iff_ne.mp (hit_sound found)
  have pos : 0<Width (output i prior j) := by simp only [output,Width,port_count]; omega
  have exp : prior<(output i prior j).length := calc
    prior < 2^prior.size := Nat.lt_size_self _
    _ ≤ 2^d := Nat.pow_le_pow_right (by decide) (le_max_right ..)
    _ ≤ ((unrank j).length+2)^d := Nat.pow_le_pow_left (by omega) d
    _ ≤ _ := private_width _ _
  exact ⟨miss,(Nat.pow_le_pow_right pos (le_max_left ..)).trans (powered_bound d _),
    pos,exp⟩

theorem report {R : ℕ → Language} {b i : ℕ} {x : Word} (yes : sample R b i=some x) :
    R i.unpair.1 x≠HistoryCNF.binarySATLanguage x ∧ (Width x)^(i+1)≤x.length ∧ 0<Width x := by
  cases i with
  | zero => obtain ⟨miss,size,pos,_⟩ := next_facts yes; exact ⟨miss,size,pos⟩
  | succ i =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨miss,size,pos,_⟩ := next_facts ok
    exact ⟨miss,size,pos⟩

/-- This one set contains the outputs of all finite experiments. -/
def Listed (R : ℕ → Language) (x : Word) := ∃ i b, sample R b i=some x

theorem prefix_bound (R : ℕ → Language) (d : ℕ) :
    ∃ cutoff, ∀ i<d, ∀ b x, sample R b i=some x → x.length<cutoff := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨cap,prior⟩ := ih
    by_cases nonempty : ∃ b x, sample R b d=some x
    · obtain ⟨b,x,atD⟩ := nonempty
      refine ⟨max cap (x.length+1),fun i hi c y hy => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with before | rfl
      · exact (prior i before c y hy).trans_le (le_max_left ..)
      · rw [unique hy atD]; exact (Nat.lt_succ_self _).trans_le (le_max_right ..)
    · refine ⟨cap,fun i hi b x hx => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with before | rfl
      · exact prior i before b x hx
      · exact (nonempty ⟨b,x,hx⟩).elim

/-- An unconditional limit by actual raw length, even if the experiment
eventually runs out of incorrect readers and reports only finitely many files. -/
theorem subpower (R : ℕ → Language) (d : ℕ) :
    ∃ cutoff, ∀ x, Listed R x → cutoff≤x.length → (Width x)^d≤x.length := by
  obtain ⟨cap,prior⟩ := prefix_bound R d
  refine ⟨cap,?_⟩
  rintro x ⟨i,b,yes⟩ large
  have before : d ≤ i := by
    by_contra! small
    exact (Nat.not_lt_of_ge large) (prior i small b x yes)
  obtain ⟨_,size,pos⟩ := report yes
  exact (Nat.pow_le_pow_right pos (by omega : d ≤ i+1)).trans size

/-- If P differs from NP, every stage eventually finds an error by its
reader. This proves termination for each requested prefix without supplying
an upper bound on the search for the next record. -/
theorem reaches {R : ℕ → Language} (fast : ∀ i,InP (R i)) (apart : ¬PEqualsNP) (i : ℕ) :
    ∃ b x, sample R b i=some x := by
  have next (j prior : ℕ) : ∃ b x, next? R b j prior=some x := by
    obtain ⟨source,wrong⟩ := Diagonal.missed apart _ (fast j.unpair.1) (degree j prior)
    have raw : HistoryCNF.binarySATLanguage (record (degree j prior) source)=HistoryCNF.binarySATLanguage source :=
      sat_prepend _ _
    rw [raw] at wrong
    have hit : fails R j prior (rank source)=true := by simp [fails,output,OracleCantorCode.unrank_rank,wrong]
    obtain ⟨k,found⟩ := appears _ hit
    exact ⟨rank source+1,output j prior k,by simp [next?,found]⟩
  induction i with
  | zero => exact next 0 0
  | succ i ih =>
    obtain ⟨b,prev,atPrev⟩ := ih
    obtain ⟨c,x,reached⟩ := next (i+1) prev.length
    exact ⟨max b c,x,by simpa [sample,stable (le_max_left b c) atPrev] using next_stable (le_max_right b c) reached⟩

theorem earlier {R : ℕ → Language} {b i j : ℕ} {x : Word} (le : i≤j) (ok : sample R b j=some x) :
    ∃ y, sample R b i=some y := by
  induction j generalizing x with
  | zero =>
    obtain rfl : i=0 := by omega
    exact ⟨x,ok⟩
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le le with less | rfl
    · obtain ⟨prev,previous,_⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (by omega) previous
    · exact ⟨x,ok⟩

private theorem length_ordered {R : ℕ → Language} {b i j : ℕ} {x y : Word} (order : i<j)
    (one : sample R b i=some x) (two : sample R b j=some y) : x.length<y.length := by
  induction j generalizing y with
  | zero => omega
  | succ j ih =>
    obtain ⟨prev,found,step⟩ := Option.bind_eq_some_iff.mp two
    have later := (next_facts step).2.2.2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ order) with h|rfl
    · exact (ih h found).trans later
    · exact Option.some.inj (one.symm.trans found) ▸ later

theorem one_per_length {R : ℕ → Language} {x y : Word} (hx : Listed R x) (hy : Listed R y)
    (size : x.length=y.length) : x=y := by
  obtain ⟨i,b,one⟩ := hx
  obtain ⟨j,c,two⟩ := hy
  have h₁ := stable (le_max_left b c) one
  have h₂ := stable (le_max_right b c) two
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (Nat.ne_of_lt (length_ordered lt h₁ h₂) size).elim
  · exact unique one two
  · exact (Nat.ne_of_lt (length_ordered gt h₂ h₁) size.symm).elim

/-- One unrestricted bit of advice per raw length suffices on the promise.
Its existence gives no ordinary uniform algorithm for extracting that bit. -/
theorem advice_bit (R : ℕ → Language) :
    ∃ bit : ℕ → Bool, ∀ x, Listed R x → bit x.length=HistoryCNF.binarySATLanguage x := by
  classical
  refine ⟨fun n => decide (∃ y, Listed R y ∧ y.length=n ∧ HistoryCNF.binarySATLanguage y=true),?_⟩
  intro x listed
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨y,hy,len,yes⟩ => one_per_length hy listed len ▸ yes,fun yes => ⟨x,listed,rfl,yes⟩⟩

end PhysicalPnp.ProjectionPadding.Census
