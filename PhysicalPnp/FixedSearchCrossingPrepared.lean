import PhysicalPnp.FixedSearchCrossingProtocol
import PhysicalPnp.FixedSearchCrossingTraffic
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

/-- Charging the label once at each cut and each ordinary head step once
removes the averaging and rounding losses from the preceding estimate. -/
theorem prepared_exact (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (works : ∀a b, ∃t,(M.run (prepared M D load a b) t).control=.halt (HistoryCNF.binarySATLanguage (file a b))) :
    ∃a, ∀t,(M.run (prepared M D load a a) t).control=.halt false → n*n≤n*h+bits M*t := by
  let profile : Traffic.Profile M n := ⟨prepared M D load,Files.cuts n,fun _=>h,
    fun _ a=>transcript D a a,local_at_cut M D load⟩
  have exactBound := Traffic.exact_worst profile (by simpa [profile,Files.sat] using works)
  simpa [profile,Traffic.preparation,Files.cut_count] using exactBound

/-- A linear post-preparation clock can save at most 9K times the
control-record bit width in communication, independently of n. -/
theorem linear_savings (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (large : 11≤n) (K : ℕ)
    (fast : ∀a b, ∃t≤K*(file a b).length,
      (M.run (prepared M D load a b) t).control=.halt (HistoryCNF.binarySATLanguage (file a b))) :
    n≤h+9*K*bits M := by
  obtain ⟨a,lower⟩ := prepared_exact M D load (fun x y=>by
    obtain ⟨t,_,halt⟩ := fast x y
    exact ⟨t,halt⟩)
  obtain ⟨t,short,halt⟩ := fast a a
  have paid := lower t (by simpa only [Files.sat,ne_self_iff_false,decide_false] using halt)
  rw [Files.file_length] at short
  have late := short.trans (Nat.mul_le_mul_left K (show 8*n+11≤9*n by omega))
  apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
  calc
    _ ≤ n*h+bits M*t := paid
    _ ≤ n*h+bits M*(K*(9*n)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ late) _
    _ = _ := by ring

theorem linear_needs_bits (M : Machine) (D : Dialog (Payload n) h) (load : Payload n → Payload h → Word)
    (large : 11≤n) (K : ℕ)
    (fast : ∀a b, ∃t≤K*(file a b).length,
      (M.run (prepared M D load a b) t).control=.halt (HistoryCNF.binarySATLanguage (file a b))) :
    n≤h+(18*K+1)*bits M :=
  (linear_savings M D load large K fast).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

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
