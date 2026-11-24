import PhysicalPnp.ProjectionPaddingReadout
import PhysicalPnp.VerifierSparseMask
import PhysicalPnp.FiniteObservation

/-! A single promise with subpolynomially many open sign ports. The
exponent varies between examples selected against different readers.
No variable-exponent polynomial-time many-one reduction is assumed. -/
namespace PhysicalPnp.ProjectionPadding.Diagonal

open private countable_machines from PhysicalPnp.FiniteObservation

def Width (x : Word) := (ports x).count true
def Subpower (files : ℕ → Word) := ∀ d : ℕ, ∃ K, ∀ n≥K, (Width (files n))^d≤(files n).length
def Agrees (L : Language) (files : ℕ → Word) := ∀ n, L (files n)=HistoryCNF.binarySATLanguage (files n)

private theorem catalogue : ∃ R : ℕ → {L : Language // InP L}, Function.Surjective R := by
  classical
  letI := countable_machines
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ →₀ ℕ))
    exact (Polynomial.toFinsupp_injective (R:=ℕ)).countable
  letI : Nonempty {L : Language // InP L} := ⟨⟨_,FiniteObservation.truncated_inP (fun _ => false) 0⟩⟩
  let representation (L : {L : Language // InP L}) : ∃ c : Machine × Polynomial ℕ,
      ∀ x, (c.1.run (c.1.initial x []) (c.2.eval x.length)).control=.halt (L.val x) := by
    obtain ⟨M,p,ok⟩ := L.property
    exact ⟨(M,p),ok⟩
  let code (L : {L : Language // InP L}) := Classical.choose (representation L)
  have inject : Function.Injective code := by
    intro A B eq
    apply Subtype.ext
    funext x
    have hA : ((code A).1.run ((code A).1.initial x []) ((code A).2.eval x.length)).control=.halt (A.val x) :=
      Classical.choose_spec (representation A) x
    have hB := Classical.choose_spec (representation B) x
    rw [eq] at hA
    exact Control.halt.inj (hA.symm.trans hB)
  letI : Countable {L : Language // InP L} := inject.countable
  exact exists_surjective_nat _

/-- Any one ordinary polynomial reader misses an actual padded file at
every fixed exponent if P and NP differ. Both labels are native raw SAT. -/
theorem missed (apart : ¬PEqualsNP) (L : Language) (p : InP L) (d : ℕ) :
    ∃ x, L (record d x)≠HistoryCNF.binarySATLanguage (record d x) := by
  by_contra! all
  apply apart ((reader_iff d).mp ⟨L,p,?_⟩)
  intro x
  rw [all,attains_iff]

private noncomputable def pick (apart : ¬PEqualsNP) (R : ℕ → {L : Language // InP L}) (n d : ℕ) : Word :=
  record d (Classical.choose (missed apart _ (R n.unpair.1).property d))

private theorem pick_facts (apart : ¬PEqualsNP) (R : ℕ → {L : Language // InP L}) (n d : ℕ) :
    let x:=pick apart R n d
    (R n.unpair.1).val x≠HistoryCNF.binarySATLanguage x ∧ (Width x)^d≤x.length ∧
    0<Width x ∧ d≤x.length := by
  let u:=Classical.choose (missed apart _ (R n.unpair.1).property d)
  change _ ∧ (Width (record d u))^d≤_ ∧ 0<Width (record d u) ∧ d≤(record d u).length
  have size : d≤(u.length+2)^d := calc
    d ≤ 2^d := Nat.lt_two_pow_self.le
    _ ≤ _ := Nat.pow_le_pow_left (by omega) d
  exact ⟨Classical.choose_spec (missed apart _ (R n.unpair.1).property d),powered_bound d u,
    by simp only [Width,port_count]; omega,size.trans (private_width d u)⟩

private noncomputable def files (apart : ¬PEqualsNP) (R : ℕ → {L : Language // InP L}) : ℕ → Word
  | 0 => pick apart R 0 1
  | n+1 => pick apart R (n+1) (max (n+2) ((files apart R n).length+1))

private theorem step_facts (apart : ¬PEqualsNP) (R : ℕ → {L : Language // InP L}) (n : ℕ) :
    let x:=files apart R n
    (R n.unpair.1).val x≠HistoryCNF.binarySATLanguage x ∧ (Width x)^(n+1)≤x.length ∧ 0<Width x := by
  cases n with
  | zero =>
    obtain ⟨miss,cap,pos,_⟩ := pick_facts apart R 0 1
    exact ⟨miss,cap,pos⟩
  | succ i =>
    let d:=max (i+2) ((files apart R i).length+1)
    obtain ⟨miss,cap,pos,_⟩ := pick_facts apart R (i+1) d
    exact ⟨miss,(Nat.pow_le_pow_right pos (le_max_left ..)).trans cap,pos⟩

/-- The witness sequence is a single increasing sequence of actual raw
files. Each native P reader errs at arbitrarily large indices on it. -/
theorem hard_sequence (apart : ¬PEqualsNP) :
    ∃ data : ℕ → Word, StrictMono (fun n => (data n).length) ∧ Subpower data ∧
      ∀ L : Language, InP L → ∀ K : ℕ, ∃ n≥K, L (data n)≠HistoryCNF.binarySATLanguage (data n) := by
  obtain ⟨R,onto⟩ := catalogue
  refine ⟨files apart R,strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · intro i
    let d:=max (i+2) ((files apart R i).length+1)
    exact (Nat.lt_succ_self _).trans_le ((le_max_right ..).trans (pick_facts apart R (i+1) d).2.2.2)
  · intro d
    refine ⟨d,fun n hn => ?_⟩
    obtain ⟨_,bound,pos⟩ := step_facts apart R n
    exact (Nat.pow_le_pow_right pos (by omega : d≤n+1)).trans bound
  · intro L fast K
    obtain ⟨i,hi⟩ := onto ⟨L,fast⟩
    refine ⟨Nat.pair i K,Nat.right_le_pair ..,?_⟩
    simpa only [Nat.unpair_pair,hi] using (step_facts apart R (Nat.pair i K)).1

/-- The quantifiers allow a different finite-control reader for each sparse
promise. Requiring all those readers to exist still entails ordinary P=NP. -/
theorem all_subpower_iff :
    (∀ data : ℕ → Word, StrictMono (fun n => (data n).length) → Subpower data →
      ∃ L : Language, InP L ∧ Agrees L data) ↔ PEqualsNP := by
  constructor
  · intro all
    by_contra apart
    obtain ⟨data,incr,thin,hard⟩ := hard_sequence apart
    obtain ⟨L,p,ok⟩ := all data incr thin
    obtain ⟨n,_,miss⟩ := hard L p 0
    exact miss (ok n)
  · intro equal data _ _
    exact ⟨_,HistoryWriter.Reduction.raw_sat_iff.mpr equal,fun _ => rfl⟩

/-- Any such hard sequence escapes every fixed multiple of logarithmic
slot width infinitely often, tested using the actual native sparse decider. -/
theorem past_logarithmic (data : ℕ → Word)
    (hard : ∀ L : Language, InP L → ∀ K : ℕ, ∃ n≥K, L (data n)≠HistoryCNF.binarySATLanguage (data n))
    (c K : ℕ) : ∃ n≥K, c*((data n).length+1).size<Width (data n) := by
  obtain ⟨n,hn,miss⟩ := hard _ (VerifierSparseMask.limited_inP c) K
  refine ⟨n,hn,?_⟩
  by_contra! small
  exact miss (VerifierSparseMask.limited_correct c (data n) small)

end PhysicalPnp.ProjectionPadding.Diagonal
