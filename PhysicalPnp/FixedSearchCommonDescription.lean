import PhysicalPnp.FixedSearchClockedDescription

/-! A single clocked program for an entire finite input range. Ordinary
equality gives a logarithmic common word at each range, so ruling out all
short common words may use a different counterexample for each word. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription

open private power_bound from PhysicalPnp.FixedSearchClockedDescription
open private rank_upper from PhysicalPnp.FixedSearchClockedDescription
open private eval_grows from PhysicalPnp.BackgroundAdvice

/-- Every decoded hit has been checked on the original input. -/
theorem decoded_sound {c x : Word} (found : (decode c x).isSome=true) : HistoryCNF.BinarySAT x :=
  yes_of_hit (to_hit found)

/-- Put a correct ordinary query machine and one common timeout into the
word. Every file through the cutoff may then use exactly that word. -/
private theorem common_read (M : Machine) (t N : ℕ) (listed : index M≤t)
    (correct : ∀q : Word, q.length≤querySize N →
      (M.run (M.initial q []) t).control=.halt (HistoryCNF.binarySATLanguage q)) :
    ∀x : Word,x.length≤N → ((decode (code (index M) t) x).isSome=true ↔ HistoryCNF.BinarySAT x) := by
  intro x short
  refine ⟨decoded_sound,fun yes=>?_⟩
  rw [read_code _ _ listed,catalog_index]
  apply complete _ x _ yes
  intro q small
  rw [Program.answer,Program.native,correct q (small.trans (querySize_mono short))]
  cases HistoryCNF.binarySATLanguage q <;> rfl

/-- Even without a uniform algorithm, one possibly very long binary word
covers every file through each finite cutoff. No runtime or setup bound is
placed on choosing this common word. -/
theorem common_at_cutoff (N : ℕ) : ∃c,∀x : Word,x.length≤N →
    ((decode c x).isSome=true ↔ HistoryCNF.BinarySAT x) := by
  obtain ⟨M,onTime⟩ := FiniteObservation.finite_observation_linear HistoryCNF.binarySATLanguage (querySize N)
  let t := index M+querySize N+1
  refine ⟨code (index M) t,common_read M t N (by dsimp [t]; omega) (fun q h=>?_)⟩
  have paid := M.halt_persists _ (show q.length+1≤t by dsimp [t]; omega) (onTime q)
  simpa only [FiniteObservation.truncated,if_pos h] using paid

/-- The common word for each cutoff can be chosen logarithmically short
under ordinary P=NP. Both its guest and its timeout are shared throughout
the range; the same guest machine works at every cutoff. -/
theorem common_of_equality (equal : PEqualsNP) :
    ∃ (M : Machine) (p : Polynomial ℕ) (k : ℕ), ∀N : ℕ, let c := code (index M) (p.eval N)
      c.length≤k*(N+1).size ∧ ∀x : Word,x.length≤N →
        ((decode c x).isSome=true ↔ HistoryCNF.BinarySAT x) := by
  obtain ⟨M,clock,decides⟩ := HistoryWriter.Reduction.raw_sat_iff.mpr equal
  let p := deadline M clock
  obtain ⟨k,cap⟩ := power_bound (p+1)
  refine ⟨M,p,2*k,fun N=>?_⟩
  let t := p.eval N
  have timer : t=index M+clock.eval (querySize N) := deadline_eval M clock N
  have listed : index M≤t := by omega
  constructor
  · apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have paid : t+1≤(N+2)^k := by simpa [t] using cap N
    have scale : N+2≤2^(N+1).size := Nat.lt_size_self _
    calc
      _ ≤ (t+1)^2 := cost (index M) t listed
      _ ≤ ((N+2)^k)^2 := Nat.pow_le_pow_left paid 2
      _ ≤ ((2^(N+1).size)^k)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left scale k) 2
      _ = 2^(2*k*(N+1).size) := by rw [←pow_mul,←pow_mul]; congr 1; ring
  · apply common_read M t N listed
    intro q short
    have enough : clock.eval q.length≤t :=
      (eval_grows clock short).trans ((Nat.le_add_left _ _).trans timer.ge)
    exact M.halt_persists _ enough (decides q)

/-- At each proposed logarithmic budget, it now suffices to find a cutoff
where each short code fails on some yes file. The individual file can
depend on the code, while the size cutoff must be common to them all. -/
theorem separates_common (bad : ∀k : ℕ, ∃N : ℕ, ∀c : Word, c.length≤k*(N+1).size →
    ∃x : Word,x.length≤N ∧ HistoryCNF.BinarySAT x ∧ decode c x=none) : ¬PEqualsNP := by
  intro equal
  obtain ⟨M,p,k,program⟩ := common_of_equality equal
  obtain ⟨N,fail⟩ := bad k
  obtain ⟨short,all⟩ := program N
  obtain ⟨x,inside,yes,miss⟩ := fail _ short
  have hit := (all x inside).mpr yes
  simp [miss] at hit

/-- No finite reusable book succeeds on every file at all input lengths,
even if its words are arbitrarily long and selection is free. -/
theorem finite_book (book : Finset Word) (cutoff : ℕ) :
    ∃x : Word,cutoff<x.length ∧ HistoryCNF.BinarySAT x ∧ ∀c∈book,decode c x=none := by
  let t := cutoff+1+book.sup (fun c=>2^(c.length+1))
  obtain ⟨d,a,v,large,_,yes,miss⟩ := Padded.linear_delay t
  have beyond : cutoff<t := by dsimp [t]; omega
  refine ⟨Padded.file t a v,by omega,yes,fun c member=>?_⟩
  cases out : decode c (Padded.file t a v) with
  | none => rfl
  | some w =>
    have early : 2^(c.length+1)≤t :=
      (Finset.le_sup (f:=fun c : Word=>2^(c.length+1)) member).trans (Nat.le_add_left ..)
    have later := persistent early _ (to_hit (c:=c) (x:=Padded.file t a v) (by simp [out]))
    simp [miss] at later

/-- Pairing an index and a clock puts the square of the actual guest
timeout below the length-dependent bound, including for empty codes. -/
theorem clock_square {c x : Word} (found : (decode c x).isSome=true) :
    ∃u,(search u x).isSome=true ∧ u^2<2^(c.length+1) := by
  let i := (OracleCantorCode.rank c).unpair.1
  let u := (OracleCantorCode.rank c).unpair.2
  change (if i≤u then trial (Program.answer (catalog i) u) x else none).isSome=true at found
  split at found
  next listed =>
    refine ⟨u,(search_hits u x).mpr ⟨u,le_rfl,(stage_hits u x).mpr ⟨i,listed,found⟩⟩,?_⟩
    have sq := Nat.max_sq_add_min_le_pair i u
    rw [max_eq_right listed] at sq
    have same : Nat.pair i u=OracleCantorCode.rank c := Nat.pair_unpair _
    rw [same] at sq
    have cap := rank_upper c
    omega
  next => contradiction

/-- At cutoffs N=200(t+1), a single positive file blocks all descriptions
with 80000·2^length ≤ N². This reaches a fixed logarithmic coefficient
and leaves the all-coefficients obstruction open. -/
theorem simultaneous_at_scale (t : ℕ) :
    let N := 200*(t+1)
    ∃x : Word,8*t≤x.length ∧ x.length≤N ∧ HistoryCNF.BinarySAT x ∧
      ∀c : Word,80000*2^c.length≤N^2 → decode c x=none := by
  obtain ⟨d,a,v,large,small,yes,miss⟩ := Padded.linear_delay t
  refine ⟨Padded.file t a v,large,small,yes,fun c short=>?_⟩
  cases out : decode c (Padded.file t a v) with
  | none => rfl
  | some w =>
    obtain ⟨u,found,sq⟩ := clock_square (c:=c) (x:=Padded.file t a v) (by simp [out])
    have late : t<u := by
      by_contra! early
      have caught := persistent early _ found
      simp [miss] at caught
    have impossible : (200*(t+1))^2<80000*2^c.length := calc
      _ = 40000*(t+1)^2 := by ring
      _ ≤ 40000*u^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left late 2)
      _ < 40000*2^(c.length+1) := Nat.mul_lt_mul_of_pos_left sq (by decide)
      _ = _ := by rw [pow_succ]; ring
    exact False.elim ((Nat.not_lt.mpr short) impossible)

end PhysicalPnp.FixedSearch.ClockedDescription
