import PhysicalPnp.FixedSearchFingerprintState
import PhysicalPnp.FixedSearchCrossingParallelSAT

/-! A one-way bounded-error equality experiment on the two opposed unit
clauses in the crossing family. The receiver has the second local name,
and a positive equality response means that these actual clauses conflict. -/
namespace PhysicalPnp.FixedSearchFingerprint

open FixedSearch.Crossing.Files (Payload file)
open PinHashSearch (hash collisions)
open private primePool_pos from PhysicalPnp.PinHashSearch

def evaluations (q : ℕ) (a : Payload n) (z : ZMod q) := hash z a

/-- A sender rolling a single uniform field element and sending both field
coordinates has exactly this classical equality probability. -/
noncomputable def collisionRate (q : ℕ) [NeZero q] (a b : Payload n) :=
  ((collisions (p:=q) a b).card:ℝ)/q

noncomputable def satProbability (q : ℕ) [NeZero q] (a b : Payload n) :=
  1-equalityProbability (evaluations q a) (evaluations q b)

theorem sat_probability (q : ℕ) [NeZero q] (a b : Payload n) :
    satProbability q a b=1-(collisionRate q a b)^2 := by
  rw [satProbability,born]
  rfl

theorem shared_sample (q : ℕ) [NeZero q] (a b : Payload n) :
    collisionRate q a b=(∑ z : ZMod q,if (evaluations q a z, z)=(evaluations q b z,z) then (1:ℝ) else 0)/q := by
  simp [collisionRate,collisions,evaluations,Finset.sum_boole]

@[simp] theorem collision_self (q : ℕ) [NeZero q] (a : Payload n) : collisionRate q a a=1 := by
  have nz : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp [collisionRate,collisions,ZMod.card,nz]

theorem collision_le (q : ℕ) [Fact q.Prime] (a b : Payload n) (ne : a≠b) :
    collisionRate q a b≤((n-1:ℕ):ℝ)/q := by
  unfold collisionRate
  gcongr
  exact PinHashSearch.collision_bound ne

/-- A bounded executable prime choice, using Bertrand's theorem. -/
def prime (n : ℕ) := PinHashSearch.modulus n 2

instance (n : ℕ) : Fact (prime n).Prime := PinHashSearch.modulusPrime n 2

theorem prime_bounds (n : ℕ) (hn : 0<n) : 2*n<prime n ∧ prime n≤4*n := by
  have listed : prime n ∈ PinHashSearch.primePool (max 1 (n*2)) := Finset.min'_mem _ (primePool_pos _ (by omega))
  have range := Finset.mem_Ioc.mp (Finset.mem_filter.mp listed).1
  omega

theorem half_bound (q : ℕ) [Fact q.Prime] (large : 2*n<q) (a b : Payload n) (ne : a≠b) :
    0≤collisionRate q a b ∧ collisionRate q a b≤1/2 := by
  have lower : 0≤collisionRate q a b := by unfold collisionRate; positivity
  have positive : 0<(q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  refine ⟨lower,(collision_le q a b ne).trans ?_⟩
  apply (div_le_iff₀ positive).mpr
  have maxRoots : 2*(n-1)≤q := by omega
  have cast : 2*((n-1:ℕ):ℝ)≤q := by exact_mod_cast maxRoots
  linarith

/-- On the original SAT files, contradiction is reported with certainty when
names agree. The satisfiable outcome has probability at least 3/4 otherwise. -/
theorem raw_verdict (q : ℕ) [Fact q.Prime] (large : 2*n<q) (a b : Payload n) :
    (HistoryCNF.binarySATLanguage (file a b)=false → satProbability q a b=0) ∧
    (HistoryCNF.binarySATLanguage (file a b)=true → 3/4≤satProbability q a b) := by
  rw [FixedSearch.Crossing.Files.sat]
  constructor
  · intro no
    have eq : a=b := by simpa using no
    simp [eq,sat_probability]
  · intro yes
    have ne : a≠b := by simpa using yes
    obtain ⟨low,upper⟩ := half_bound q large a b ne
    have square := pow_le_pow_left₀ low upper 2
    rw [sat_probability]
    norm_num at square
    linarith

/-- Two binary registers of this total width contain all q² message modes. -/
def qubits (q : ℕ) := 2*Nat.clog 2 q

theorem modes (q : ℕ) [NeZero q] : Module.finrank ℂ (Space q)=q^2 := by
  simp [Space,Index,finrank_euclideanSpace,ZMod.card,pow_two]

theorem fits (q : ℕ) : q^2 ≤ 2^qubits q := by
  rw [qubits,Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) q) 2

theorem message_bound (n : ℕ) (hn : 0<n) : qubits (prime n)≤2*(Nat.clog 2 n+2) := by
  apply Nat.mul_le_mul_left
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  have room := Nat.le_pow_clog (by decide : 1<2) n
  calc prime n ≤ 4*n := (prime_bounds n hn).2
       _ ≤ 4*2^Nat.clog 2 n := Nat.mul_le_mul_left 4 room
       _ = 2^(Nat.clog 2 n+2) := by rw [Nat.pow_add,Nat.mul_comm]

/-- An exact field choice for 100-bit local names, stored in sixteen qubits. -/
theorem hundred (a b : Payload 100) : qubits 211=16 ∧ Module.finrank ℂ (Space 211)=44521 ∧
    (HistoryCNF.binarySATLanguage (file a b)=false → satProbability 211 a b=0) ∧
    (HistoryCNF.binarySATLanguage (file a b)=true → 3/4≤satProbability 211 a b) := by
  letI : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have hi : Nat.clog 2 211≤8 := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (by decide)
  have lo : ¬Nat.clog 2 211≤7 := fun h=>(by decide : ¬211≤2^7) ((Nat.le_pow_iff_clog_le (by decide : 1<2)).mpr h)
  exact ⟨by unfold qubits; omega,modes _,raw_verdict 211 (n:=100) (by decide) a b⟩

end PhysicalPnp.FixedSearchFingerprint
