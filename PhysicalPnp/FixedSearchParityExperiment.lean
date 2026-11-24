import PhysicalPnp.FixedSearchParityCover
import PhysicalPnp.FixedSearchParityReaderRun
import PhysicalPnp.FixedSearchParityProbeErrors
import PhysicalPnp.FixedSearchSharedTests

/-! A distribution of distinct, satisfiable raw files defeats any timed
description with sparse first reads. The unrestricted catalogue contains a
single polynomial-clock machine that returns the whole witness. -/
namespace PhysicalPnp.FixedSearch.ParityWitness

open QuantumRawParity (Bits word)
open ClockedDescription (code decode)
open ClockedDescription.SharedTests (misses)
open OracleCantorCode (rank)
open private rank_upper from PhysicalPnp.FixedSearchClockedDescription
open private frame emitLiteral from PhysicalPnp.HistoryCNF

theorem restored (x : Bits n) : word x = [true,true,false,false,false] ++ file x := by
  have head : commonBits [[((0 : Fin (n+1)),false)]] = [true,true,false,false,false] := by
    simp [commonBits,Std.Sat.CNF.Clause.relabel,emitLiteral,frame]
  rw [word,←pin_chain]
  simpa only [head] using serialize_append [[(0,false)]] (core x)

theorem injective (n : ℕ) : Function.Injective (@file n) := by
  intro x y h
  apply ParityProbe.word_injective n
  rw [restored,restored,h]

theorem input_length (x : Bits n) : (file x).length+5 = (QuantumRawParity.layout n).length := by
  have h := QuantumRawParity.fixed_length x
  rw [restored,List.length_append] at h
  change 5+(file x).length = _ at h
  omega

def sparse (n : ℕ) (c : Word) : Prop :=
  let (i,u) := (rank c).unpair
  i ≤ u → ∀x : Bits n,ParityProbe.observed (catalog i) u x ≠ Finset.univ

private theorem misses_of_first (x : Bits n) (ask : Word → Bool)
    (wrong : ask (word x) ≠ ClauseOverlapLadder.total x) : trial ask (file x) = none := by
  cases out : trial ask (file x) with
  | none => rfl
  | some w => exact False.elim (wrong (first_reply x ask (by simp [out])))

theorem frequent (n : ℕ) (c : Word) (short : sparse n c) :
    Fintype.card (Bits n) ≤ 2*(misses (@file n) c).card := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  by_cases listed : i ≤ u
  · have failures := ParityProbe.half_when_sparse (catalog i) u n (short listed)
    have subset : ParityProbe.failures (catalog i) u n ⊆ misses (@file n) c := by
      intro x hx
      have wrong := (Finset.mem_filter.mp hx).2
      rw [QuantumRawParity.decision] at wrong
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change (if i ≤ u then trial (Program.answer (catalog i) u) (file x) else none).isNone = true
      rw [if_pos listed,misses_of_first x _ wrong]
      rfl
    rw [show Fintype.card (Bits n) = 2^n by simp [Bits],←failures]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card subset)
  · have all : misses (@file n) c = Finset.univ := by
      ext x
      simp only [misses,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      change (if i ≤ u then trial _ _ else none).isNone = true
      rw [if_neg listed]
      rfl
    rw [all,Finset.card_univ]
    omega

theorem suite (n m : ℕ) (C : Finset Word) (size : ∀c∈C,c.length ≤ m) (short : ∀c∈C,sparse n c) :
    ∃tests : Fin (2*(m+1)) → Bits n,∀c∈C,∃j,decode c (file (tests j)) = none :=
  ClockedDescription.SharedTests.small_suite _ C m 2 (by decide) size (fun c hc => frequent n c (short c hc))

/-- This range of clocks follows from the bits of the description alone.
No reader restriction is imposed on any of these programs. -/
theorem short_description (j : ℕ) (c : Word) (small : c.length ≤ 2*j+1) : sparse (2^(j+1)) c := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  intro listed x full
  change i ≤ u at listed
  change ParityProbe.observed (catalog i) u x = Finset.univ at full
  have pairEq : Nat.pair i u = rank c := Nat.pair_unpair _
  have atLeast : u*u ≤ rank c := by
    rw [←pairEq,Nat.pair]
    split
    · omega
    · have same : i=u := by omega
      rw [same]
      omega
  have low := rank_upper c
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show c.length+1 ≤ (j+1)+(j+1) by omega)
  have strict := (Nat.lt_of_succ_lt low).trans_le high
  rw [pow_add] at strict
  have early : u < 2^(j+1) := by
    by_contra! late
    have sq := Nat.mul_le_mul late late
    exact (Nat.lt_irrefl _) ((sq.trans atLeast).trans_lt strict)
  have read := ParityProbe.card_le (catalog i) u x
  rw [full,Finset.card_univ,Fintype.card_fin] at read
  omega

theorem catalogue_certificate (j : ℕ) :
    let n := 2^(j+1)
    let N := 1+(2*(n+1).size+3)*(6*n+2)
    ∃xs : List Word,xs.length = 2*(2*j+2) ∧ ClockedDescription.SharedTests.verify (2*j+1) N xs = true := by
  exact ClockedDescription.SharedTests.list_certificate (@file (2^(j+1))) (2*j+1) 2 _ (by decide)
    (fun x => ⟨raw_size x,satisfiable x⟩) (fun c hc => frequent _ c (short_description j c hc))

theorem scanner : Predicts ParityReader.machine ParityReader.clock := fun _ => ParityReader.predicts

/-- The very same upper bound that times the real tape program pays for
every greedy round at once, including the arbitrary prior pin lengths. -/
theorem shared_scanner (N : ℕ) :
    let u := (deadline ParityReader.machine ParityReader.clock).eval N
    let c := code (index ParityReader.machine) u
    2^c.length ≤ (u+1)^2 ∧ ∀(n : ℕ) (x : Bits n),(file x).length ≤ N →
      decode c (file x) = some (List.ofFn (witness x)) := shared_of_predicts scanner N

end PhysicalPnp.FixedSearch.ParityWitness
