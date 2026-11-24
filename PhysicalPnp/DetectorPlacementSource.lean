import PhysicalPnp.DetectorPlacement

/-! An exact fair-bit source for the placement experiment. The padding pulse
lights both reserved sites and preserves the entire set of perfect designs.
Each binary address selects one listed pulse with its specified multiplicity. -/
namespace PhysicalPnp.DetectorPlacement

open Std.Sat

def seedBits (F : CNF (Fin n)) := (patterns F).length.log2+1

def filler : Pattern n := {anchor,beacon}

def padded (F : CNF (Fin n)) :=
  patterns F ++ List.replicate (2^(seedBits F) - (patterns F).length) filler

theorem base_ne_nil (F : CNF (Fin n)) : patterns F ≠ [] := by
  intro e
  have h := congrArg List.length e
  rw [pattern_count] at h
  simp at h

theorem address_bounds (F : CNF (Fin n)) :
    (patterns F).length<2^seedBits F ∧ 2^seedBits F≤2*(patterns F).length := by
  let m := (patterns F).length
  have pos : m≠0 := by simp [m,base_ne_nil]
  refine ⟨Nat.lt_log2_self,?_⟩
  change 2^(m.log2+1) ≤ 2*m
  rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le pos)

theorem padded_length (F : CNF (Fin n)) : (padded F).length=2^seedBits F := by
  simp only [padded,List.length_append,List.length_replicate]
  have h := (address_bounds F).1
  omega

theorem padded_ne_nil (F : CNF (Fin n)) : padded F≠[] := by
  intro e
  have h := congrArg List.length e
  rw [padded_length] at h
  simp at h

theorem padded_mem (F : CNF (Fin n)) (p : Pattern n) : p ∈ padded F ↔ p ∈ patterns F ∨ p=filler := by
  have diff : 2^seedBits F-(patterns F).length≠0 := by have := (address_bounds F).1; omega
  simp [padded,diff,List.mem_replicate]

theorem hit_padded (F : CNF (Fin n)) (S : Pattern n) :
    Hits (padded F) S ↔ Hits (patterns F) S := by
  constructor
  · intro all_ p h
    exact all_ p ((padded_mem F p).mpr (Or.inl h))
  · intro all_ p h
    rcases (padded_mem F p).mp h with mem|rfl
    · exact all_ p mem
    · exact ⟨anchor,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,((hits_iff F S).mp all_).1⟩⟩

theorem all_lit (F : CNF (Fin n)) (p : Pattern n) (mem : p∈padded F) : p.Nonempty := by
  rcases (padded_mem F p).mp mem with h|rfl
  · have alt : p={anchor} ∨ (∃ i, pair i=p) ∨ ∃ c∈F,row c=p := by
      simpa [patterns,or_assoc] using h
    rcases alt with rfl|⟨i,rfl⟩|⟨c,_,rfl⟩
    · exact ⟨anchor,Finset.mem_singleton_self _⟩
    · exact ⟨signal (i,false),Finset.mem_insert_self ..⟩
    · exact ⟨beacon,Finset.mem_insert_self ..⟩
  · exact ⟨anchor,Finset.mem_insert_self ..⟩

def slotEquiv (F : CNF (Fin n)) :
    (Fin (seedBits F)→Bool) ≃ Fin (padded F).length :=
  (Transmission.wordIndex _).trans (finCongr (padded_length F).symm)

def slot (F : CNF (Fin n)) (seed : Fin (seedBits F)→Bool) := slotEquiv F seed
def emit (F : CNF (Fin n)) (seed : Fin (seedBits F)→Bool) := (padded F).get (slot F seed)

/-- Uniform fair input addresses realize a uniform draw from the list
of slots, even when different slots carry the same pattern. -/
theorem unique_seed (F : CNF (Fin n)) (i : Fin (padded F).length) :
    ∃! seed, slot F seed=i := (slotEquiv F).bijective.existsUnique i

theorem emitted (F : CNF (Fin n)) (p : Pattern n) :
    (∃ seed,emit F seed=p) ↔ p∈patterns F ∨ p=filler := by
  rw [←padded_mem]
  constructor
  · rintro ⟨seed,rfl⟩
    exact List.get_mem ..
  · intro mem
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
    exact ⟨(slotEquiv F).symm i,by simpa [emit,slot] using eq⟩

theorem raw_pulses (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p) :
    (padded p.formula).length≤4*w.length+2 ∧
    Fintype.card (Site p.names.length)≤2*w.length+2 := by
  have sz := raw_size w p parsed
  rw [padded_length]
  have pulses := (address_bounds p.formula).2
  omega

end PhysicalPnp.DetectorPlacement
