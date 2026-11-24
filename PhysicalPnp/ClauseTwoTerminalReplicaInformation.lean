import PhysicalPnp.ClauseTwoTerminalReplicaMenu
import PhysicalPnp.ClauseTwoTerminalReplicaBlindBudget

/-! Exact information threshold for a fixed menu of physical count residues.
The postprocessor receives just the replies, in the menu's specified order.
Repeated requests do not increase the product. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Menu

theorem necessary (ps : List ℕ) (primes : Blind.OddPrimes ps) (v : ℕ)
    (reader : ReadsResidues ps v) : 2^v<capacity ps := by
  by_contra! cap
  have good : Blind.OddPrimes ps.dedup := fun p hp=>primes p (List.mem_dedup.mp hp)
  have pair : ∃x y,DataMeter.namesCount x≤v ∧ DataMeter.namesCount y≤v ∧
      HistoryCNF.BinarySAT x ∧ ¬HistoryCNF.BinarySAT y ∧
      Blind.readings ps.dedup x=Blind.readings ps.dedup y := by
    cases v with
    | zero=>exact Blind.Budget.collision_zero ps.dedup good cap
    | succ v=>exact Blind.Budget.collision (v+1) (by omega) ps.dedup good cap
  obtain ⟨x,y,hx,hy,yes,no,same⟩:=pair
  have all : Blind.readings ps x=Blind.readings ps y := List.map_congr_left
    fun p hp=>(List.map_inj_left.mp same) p (List.mem_dedup.mpr hp)
  obtain ⟨read,ok⟩:=reader
  have result:=(ok x hx).mpr yes
  rw [all] at result
  exact no ((ok y hy).mp result)

/-- This is an if and only if for every variable bound, including zero,
every order of the odd primes, and every function of the full reply list. -/
theorem exact_residues (ps : List ℕ) (primes : Blind.OddPrimes ps) (v : ℕ) :
    ReadsResidues ps v ↔ 2^v<capacity ps :=
  ⟨necessary ps primes v,fun room=>flags_to_residues (sufficient ps primes v room)⟩

theorem exact_flags (ps : List ℕ) (primes : Blind.OddPrimes ps) (v : ℕ) :
    ReadsFlags ps v ↔ 2^v<capacity ps :=
  ⟨fun h=>necessary ps primes v (flags_to_residues h),sufficient ps primes v⟩

/-- One returned bit suffices at a single level exactly when the number of
physical copies exceeds the whole assignment range. -/
theorem single (p : ℕ) (prime : p.Prime) (odd : 2<p) (v : ℕ) :
    ReadsFlags [p] v ↔ 2^v<p := by
  have ok : Blind.OddPrimes [p] := fun q h=>List.mem_singleton.mp h ▸ ⟨prime,odd⟩
  simpa [capacity] using exact_flags [p] ok v

private theorem product_le (ps : List ℕ) (K : ℕ) (bound : ∀p∈ps,p≤K) : ps.prod≤K^ps.length := by
  induction ps with
  | nil=>simp
  | cons p ps ih=>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (bound p List.mem_cons_self) (ih fun q h=>bound q (List.mem_cons_of_mem _ h))

/-- A menu with h distinct experiments, each using at most 2^b copies,
must satisfy v < b*h even if all remainders are transmitted. -/
theorem bounded_copies (ps : List ℕ) (primes : Blind.OddPrimes ps) (v b : ℕ)
    (limit : ∀p∈ps,p≤2^b) (read : ReadsResidues ps v) : v<b*ps.dedup.length := by
  have cap:=product_le ps.dedup (2^b) (fun p h=>limit p (List.mem_dedup.mp h))
  have strict:=(necessary ps primes v read).trans_le cap
  rw [←pow_mul] at strict
  by_contra! no
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) no)) strict

theorem three_and_five : ReadsFlags [3,5,3] 3 ∧ ¬ReadsResidues [3,5,3] 4 := by
  have odd : Blind.OddPrimes [3,5,3] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  rw [exact_flags _ odd,exact_residues _ odd]
  decide

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.Menu
