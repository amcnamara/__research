import PhysicalPnp.ClauseTwoTerminalReplicaData
import PhysicalPnp.ClauseTwoTerminalReplicaBlind

/-! A fixed menu suffices uniformly on sources whose assignment range is
smaller than its product of distinct primes. The decision rule uses just the
nonzero bit from each residue and receives no source-specific information. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Menu

open scoped Function

def flags (ps : List ℕ) (x : Word) := (Blind.readings ps x).map (fun z=>z != 0)

def ReadsResidues (ps : List ℕ) (v : ℕ) : Prop := ∃read : List ℕ→Bool,
  ∀x,DataMeter.namesCount x≤v → (read (Blind.readings ps x)=true ↔ HistoryCNF.BinarySAT x)

def ReadsFlags (ps : List ℕ) (v : ℕ) : Prop := ∃read : List Bool→Bool,
  ∀x,DataMeter.namesCount x≤v → (read (flags ps x)=true ↔ HistoryCNF.BinarySAT x)

theorem flags_to_residues {ps : List ℕ} {v : ℕ} (h : ReadsFlags ps v) : ReadsResidues ps v := by
  obtain ⟨read,ok⟩:=h
  exact ⟨fun rs=>read (rs.map (fun z=>z != 0)),ok⟩

theorem flag_mem (ps : List ℕ) (x : Word) :
    true∈flags ps x ↔ ∃p∈ps,volume (file x p)%p≠0 := by
  simp [flags,Blind.readings,List.mem_map,Function.comp_def]

theorem any_iff (ps : List ℕ) (nd : ps.Nodup) (primes : Blind.OddPrimes ps)
    (v : ℕ) (room : 2^v<ps.prod) (x : Word) (cap : DataMeter.namesCount x≤v) :
    true∈flags ps x ↔ HistoryCNF.BinarySAT x := by
  rw [flag_mem,←models_positive]
  constructor
  · rintro ⟨p,hp,nonzero⟩
    obtain ⟨pr,odd⟩:=primes p hp
    have nz:=(DataMeter.flag_iff x p pr odd).mp nonzero
    exact Nat.pos_of_ne_zero fun e=>nz (e ▸ dvd_zero _)
  · intro positive
    by_contra! absent
    have all (p : ℕ) (hp : p∈ps) : p ∣ models x := by
      by_contra missing
      obtain ⟨pr,odd⟩:=primes p hp
      exact (DataMeter.flag_iff x p pr odd).mpr missing (absent p hp)
    have co : ps.Pairwise (Nat.Coprime on id) := nd.pairwise_of_forall_ne
      fun a ha b hb ne=>(Nat.coprime_primes (primes a ha).1 (primes b hb).1).mpr ne
    have joint : models x≡0 [MOD (ps.map id).prod] := (Nat.modEq_list_prod_iff' co).mpr
      fun p hp=>Nat.modEq_zero_iff_dvd.mpr (all _ hp)
    have div : ps.prod∣models x := by simpa only [List.map_id] using Nat.modEq_zero_iff_dvd.mp joint
    have range:=(DataMeter.model_bound x).trans (Nat.pow_le_pow_right (by decide : 0<2) cap)
    exact (not_lt_of_ge ((Nat.le_of_dvd positive div).trans range)) room

def capacity (ps : List ℕ) := ps.dedup.prod

theorem sufficient (ps : List ℕ) (primes : Blind.OddPrimes ps)
    (v : ℕ) (room : 2^v<capacity ps) : ReadsFlags ps v := by
  refine ⟨fun bits=>bits.contains true,?_⟩
  intro x cap
  have ok:=any_iff ps.dedup (List.nodup_dedup _) (fun p h=>primes p (List.mem_dedup.mp h)) v room x cap
  simpa only [List.contains_iff_mem,flag_mem,List.mem_dedup] using ok

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Menu
