import PhysicalPnp.FixedSearchCrossingProtocol
import PhysicalPnp.FixedSearchCrossingCacheTape
import PhysicalPnp.FixedSearchPortCompression

/-! The two holders of a raw SAT file can communicate before the native
clock starts. The receiver may append any finite tape, of unrestricted
length, computed from its own name and the transcript. A linear native
deadline then needs nearly the full n bits of communication. -/
namespace PhysicalPnp.FixedSearch.Crossing.Preparation

open Files (Payload file)

/-- Load the unmodified raw SAT file and a cache determined by the right
holder. The costs of forming, placing and expanding the cache are free. -/
def prepared (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (a b : Payload n) : M.Config := M.initial (file a b) (load b (transcript D a b))

theorem local_at_cut (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (k : ℤ) (hk : k∈Files.cuts n) :
    Synopsis.LocalAt M (prepared M D load) (fun a=>transcript D a a) k := by
  intro a b eq
  refine ⟨rfl,?_⟩
  change splice M k (side k 0) _ _=_
  unfold prepared
  rw [CacheTape.cached_splice_right M a b _ _ k hk,(rectangle D eq).1.trans eq]

/-- Every such reader has a hard diagonal. The floor uses only the
uncommunicated payload bits, even for an arbitrarily large decoded cache. -/
theorem prepared_lower (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (shorter : h<n)
    (works : ∀a b, ∃t,(M.run (prepared M D load a b) t).control=.halt (HistoryCNF.binarySATLanguage (file a b))) :
    ∃a, ∀t,(M.run (prepared M D load a a) t).control=.halt false →
      n*((n-h-1)/bits M)≤2*t := by
  simpa only [Files.cut_count] using Synopsis.worst_case M (prepared M D load) (fun a=>transcript D a a)
    (Files.cuts n) (local_at_cut M D load) shorter (by simpa only [Files.sat] using works)

/-- A linear post-preparation clock leaves only a length-independent
number of bits that the preparation can save. -/
theorem linear_needs_bits (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (large : 11≤n) (K : ℕ)
    (fast : ∀a b, ∃t≤K*(file a b).length,
      (M.run (prepared M D load a b) t).control=.halt (HistoryCNF.binarySATLanguage (file a b))) :
    n≤h+(18*K+1)*bits M := by
  by_cases enough : n≤h
  · omega
  have short : h<n := by omega
  obtain ⟨a,lower⟩ := prepared_lower M D load short (fun x y=>by
    obtain ⟨t,_,yes⟩ := fast x y
    exact ⟨t,yes⟩)
  obtain ⟨t,small,halt⟩ := fast a a
  have paid := lower t (by simpa only [Files.sat,ne_self_iff_false,decide_false] using halt)
  rw [Files.file_length] at small
  have high : 2*t≤n*(18*K) := calc
    _ ≤ 2*(K*(9*n)) := Nat.mul_le_mul_left 2 (small.trans (Nat.mul_le_mul_left K (by omega)))
    _ = n*(18*K) := by ring
  have div := Nat.le_of_mul_le_mul_left (paid.trans high) (show 0<n by omega)
  have pos : 0<bits M := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))
  have rest := (Nat.div_lt_iff_lt_mul pos).mp (show (n-h-1)/bits M<18*K+1 by omega)
  omega

/-- At h=n there is an explicit communication protocol and one fixed
native reader achieving L+2 for SAT and the minimum physical record code. -/
theorem full_exchange (n : ℕ) (bch : PhysicalRace.Bench e s) :
    ∃ (D : Dialog (Payload n) n) (load : Payload n → Payload n → Word), ∀ a b,
      ∃ c, (CacheTape.reader.run (prepared CacheTape.reader D load a b) ((file a b).length+2)).control=.halt c ∧
        c=HistoryCNF.binarySATLanguage (file a b) ∧
        PhysicalRace.expand bch c=(PhysicalRace.log bch 0 (file a b)).2 := by
  obtain ⟨D,read,correct⟩ := (installs_bit_iff n n).mpr le_rfl
  refine ⟨D,(fun b v=>[read b v]),fun a b=>⟨decide (a≠b),?_,(Files.sat a b).symm,PhysicalRace.expands bch a b⟩⟩
  change (CacheTape.reader.run (CacheTape.reader.initial (file a b) [read b (transcript D a b)]) _).control=_
  rw [correct]
  exact CacheTape.read_cache _ _ []

end PhysicalPnp.FixedSearch.Crossing.Preparation
