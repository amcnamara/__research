import PhysicalPnp.FixedSearchWitnessView
import PhysicalPnp.FixedSearchEscape

/-! A binary description of a successful search stores the guest index
and its timeout. The public file is side information. With this fixed
decoder, logarithmic description length and a polynomial search horizon
cover exactly the same families of satisfiable files. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription

open OracleCantorCode (rank unrank)
open private power_size_upper from PhysicalPnp.FixedSearchDelay

/-- The single bit string includes the clock. Invalid program/clock pairs
are rejected, following the original order in which guests became eligible. -/
def decode (c x : Word) : Option Word :=
  let (i,u) := (rank c).unpair
  if i≤u then trial (Program.answer (catalog i) u) x else none

def code (i u : ℕ) : Word := unrank (Nat.pair i u)

theorem read_code (i u : ℕ) (listed : i≤u) (x : Word) :
    decode (code i u) x=trial (Program.answer (catalog i) u) x := by
  simp [decode,code,OracleCantorCode.rank_unrank,Nat.unpair_pair,listed]

private theorem rank_upper (c : Word) : rank c+1<2^(c.length+1) := by
  induction c with
  | nil => decide
  | cons b c ih =>
    cases b <;> simp only [List.length_cons,pow_succ _ (c.length+1),rank,
      Bool.false_eq_true,if_false,if_true] <;> omega

theorem cost (i u : ℕ) (listed : i≤u) : 2^(code i u).length≤(u+1)^2 := by
  have low := OracleCantorCode.first_at_length (code i u)
  rw [code,OracleCantorCode.rank_unrank] at low
  exact low.trans (by simpa [max_eq_right listed] using Nat.pair_lt_max_add_one_sq i u)

/-- Every success by t provides a description. The square comes from
pairing two integers both no larger than the successful stage. -/
theorem from_hit {x : Word} {t : ℕ} (hit : (search t x).isSome=true) :
    ∃c,2^c.length≤(t+1)^2 ∧ (decode c x).isSome=true := by
  obtain ⟨u,hu,stageHit⟩ := (search_hits t x).mp hit
  obtain ⟨i,hi,ok⟩ := (stage_hits u x).mp stageHit
  exact ⟨code i u,(cost i u hi).trans (Nat.pow_le_pow_left (by omega) 2),by rwa [read_code i u hi]⟩

/-- A short description cannot silently buy a longer timeout. -/
theorem to_hit {c x : Word} (yes : (decode c x).isSome=true) :
    (search (2^(c.length+1)) x).isSome=true := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  change (if i≤u then trial (Program.answer (catalog i) u) x else none).isSome=true at yes
  split at yes
  next listed =>
    have time := Nat.unpair_right_le (rank c)
    have cap := rank_upper c
    exact (search_hits _ x).mpr ⟨u,by dsimp [u]; omega,(stage_hits u x).mpr ⟨i,listed,yes⟩⟩
  next => contradiction

private theorem power_bound (p : Polynomial ℕ) : ∃k : ℕ, ∀n : ℕ,p.eval n≤(n+2)^k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b+1,fun n=>?_⟩
    have before (j : ℕ) (hj : j≤max a b) : (n+2)^j≤(n+2)^(max a b) := Nat.pow_le_pow_right (by omega) hj
    have one := (ha n).trans (before a (le_max_left ..))
    have two := (hb n).trans (before b (le_max_right ..))
    rw [Polynomial.eval_add,pow_succ]
    exact (Nat.add_le_add one two).trans (by rw [←Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  | monomial j a =>
    refine ⟨a+j,fun n=>?_⟩
    have acap : a≤(n+2)^a := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) a)
    simpa only [Polynomial.eval_monomial,pow_add] using Nat.mul_le_mul acap (Nat.pow_le_pow_left (show n≤n+2 by omega) j)

/-- F may be any class of public files for which a checked witness is
required. A description and its timeout may differ for every input. -/
def LogCover (F : Word → Prop) : Prop :=
  ∃k : ℕ, ∀x, F x → ∃c : Word,c.length≤k*(x.length+1).size ∧ (decode c x).isSome=true

def StageCover (F : Word → Prop) : Prop :=
  ∃p : Polynomial ℕ, ∀x, F x → (search (p.eval x.length) x).isSome=true

theorem cover_iff (F : Word → Prop) : LogCover F ↔ StageCover F := by
  constructor
  · rintro ⟨k,cover⟩
    let p : Polynomial ℕ := 2*(2*(Polynomial.X+1))^k
    refine ⟨p,fun x hx=>?_⟩
    obtain ⟨c,small,yes⟩ := cover x hx
    apply persistent _ x (to_hit yes)
    have bound := Nat.pow_le_pow_right (by decide : 0<2) small
    calc
      2^(c.length+1) ≤ 2*2^(k*(x.length+1).size) := by rw [pow_succ,Nat.mul_comm 2]; omega
      _ = 2*(2^(x.length+1).size)^k := by rw [←pow_mul,Nat.mul_comm k]
      _ ≤ 2*(2*(x.length+1))^k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (power_size_upper _) k)
      _ = p.eval x.length := by simp [p]
  · rintro ⟨p,cover⟩
    obtain ⟨k,cap⟩ := power_bound (p+1)
    refine ⟨2*k,fun x hx=>?_⟩
    obtain ⟨c,bound,ok⟩ := from_hit (cover x hx)
    refine ⟨c,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_,ok⟩
    have clock : p.eval x.length+1≤(x.length+2)^k := by simpa using cap x.length
    have scale : x.length+2≤2^(x.length+1).size := Nat.lt_size_self _
    calc
      2^c.length ≤ _ := bound
      _ ≤ ((x.length+2)^k)^2 := Nat.pow_le_pow_left clock 2
      _ ≤ ((2^(x.length+1).size)^k)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left scale k) 2
      _ = 2^(2*k*(x.length+1).size) := by rw [←pow_mul,←pow_mul]; congr 1; ring

theorem logarithmic_of_equality (equal : PEqualsNP) : LogCover HistoryCNF.BinarySAT := by
  apply (cover_iff _).mpr
  obtain ⟨p,all⟩ := deadline_of_equality equal
  exact ⟨p,fun x yes=>(all x).mpr yes⟩

/-- A superlogarithmic lower bound for this one decoder is equivalent
to the previously isolated physical resource obstruction. -/
theorem hard_iff (ok : e+s≤239) :
    (∀k : ℕ, ∃x : Word,HistoryCNF.BinarySAT x ∧ ∀c : Word,(decode c x).isSome=true → k*(x.length+1).size<c.length) ↔
    (∀r : Polynomial ℕ, ∃x : Word,HistoryCNF.BinarySAT x ∧ ∀b : PhysicalRace.Bench e s, ∀t : ℕ,
      (PhysicalRace.record b t x).1.isSome=true → r.eval x.length<(PhysicalRace.record b t x).2) := by
  classical
  rw [←PhysicalRace.stage_iff_ports ok]
  have categories := not_congr (cover_iff HistoryCNF.BinarySAT)
  unfold LogCover StageCover at categories
  push_neg at categories
  have switch (c x : Word) (k : ℕ) :
      ((decode c x).isSome=true → k<c.length) ↔ (c.length≤k → decode c x=none) := by
    cases v : decode c x <;> simp
  simp_rw [switch]
  simpa using categories

theorem padded_cover : ∃k : ℕ, ∀ (d t : ℕ) (a : Fin d) (v : Fin d → Bool),
    let x := Padded.file t a v
    ∃c : Word,c.length≤k*(x.length+1).size ∧ (decode c x).isSome=true := by
  let family (x : Word) := ∃ (d t : ℕ) (a : Fin d) (v : Fin d → Bool),x=Padded.file t a v
  obtain ⟨p,solver⟩ := Padded.family_ceiling
  have covers : StageCover family := ⟨p,fun _ ⟨d,t,a,v,eq⟩=>eq ▸ solver d t a v⟩
  obtain ⟨k,short⟩ := (cover_iff family).mpr covers
  exact ⟨k,fun d t a v=>short _ ⟨d,t,a,v,rfl⟩⟩

/-- Arbitrarily long uniquely satisfiable files have shortest descriptions
of logarithmic order for this decoder. Every successful c satisfies
L ≤ 400·2^|c|, and one uniform logarithmic upper coefficient suffices. -/
theorem calibrated : ∃k : ℕ, ∀t : ℕ, ∃ (d : ℕ) (a : Fin d) (v : Fin d → Bool),
    let x := Padded.file t a v
    8*t≤x.length ∧ (∀z,(Padded.formula t a v).eval z=true ↔ z=v) ∧
    (∀c : Word,(decode c x).isSome=true → x.length≤400*2^c.length) ∧
    ∃c : Word,c.length≤k*(x.length+1).size ∧ (decode c x).isSome=true := by
  obtain ⟨k,short⟩ := padded_cover
  refine ⟨k,fun t=>?_⟩
  obtain ⟨d,a,v,large,small,_,miss⟩ := Padded.linear_delay t
  refine ⟨d,a,v,large,Padded.forced t a v,fun c yes=>?_,short d t a v⟩
  have late : t<2^(c.length+1) := by
    by_contra! early
    have contradiction := persistent early _ (to_hit yes)
    simp [miss] at contradiction
  rw [pow_succ] at late
  omega

end PhysicalPnp.FixedSearch.ClockedDescription
