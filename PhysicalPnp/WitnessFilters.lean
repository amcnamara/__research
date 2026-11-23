import PhysicalPnp.WitnessIsolation
import PhysicalPnp.IsolationAdvice

/-! A concrete fixed-width code for bounded certificates, including their length. -/

namespace PhysicalPnp.WitnessFilters

open Thermal

/-- Bits before the marker are the word. The highest occupied position is its length. -/
def code {w : ℕ} (c : Certificate w) : Finset (Fin (w+1)) :=
  Finset.univ.filter fun i => if h : i.val < c.1.val then c.2 ⟨i.val,h⟩ else i=c.1

@[simp] theorem marker {w} (c : Certificate w) : c.1 ∈ code c := by simp [code]

private theorem position_le {w} {c : Certificate w} {i : Fin (w+1)} (h : i ∈ code c) : i ≤ c.1 := by
  by_contra! bigger
  have notLt : ¬ i < c.1 := not_lt_of_ge bigger.le
  have ne : i ≠ c.1 := ne_of_gt bigger
  simp [code,notLt,ne] at h

theorem injective {w} : Function.Injective (@code w) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ eq
  have kl : k ≤ l := position_le (eq ▸ (marker ⟨k,a⟩))
  have lk : l ≤ k := position_le (eq.symm ▸ (marker ⟨l,b⟩))
  obtain rfl := le_antisymm kl lk
  have same : a = b := by
    funext i
    let j : Fin (w+1) := ⟨i.val, i.isLt.trans k.isLt⟩
    have member := Finset.ext_iff.mp eq j
    have before : j < k := i.isLt
    apply Bool.eq_iff_iff.mpr
    simpa [code, before, j, i.isLt] using member
  subst b
  rfl

def witnesses (V : Machine) (x : Word) (w t : ℕ) : Finset (Finset (Fin (w+1))) :=
  Finset.univ.map ⟨fun c : AcceptingCertificates V x w t => code c.val, injective.comp Subtype.val_injective⟩

theorem witness_count (V : Machine) (x : Word) (w t : ℕ) :
    (witnesses V x w t).card = Fintype.card (AcceptingCertificates V x w t) := by simp [witnesses]

theorem witnesses_nonempty (V : Machine) (x : Word) (w t : ℕ) :
    (witnesses V x w t).Nonempty ↔ Accepts V x w t := by
  rw [← Finset.card_pos, witness_count, Fintype.card_pos_iff]
  constructor
  · rintro ⟨c⟩
    exact ⟨word c.val,word_bound c.val,c.property⟩
  · rintro ⟨w,hw,yes⟩
    exact ⟨⟨encodeWord w hw,by simpa using yes⟩⟩

open WitnessIsolation

def useful {d} (s : Finset (Input d)) (k : ℕ) : Finset (Seed d k) :=
  Finset.univ.filter fun h => (survivors s h).card = 1

private theorem many {d} (s : Finset (Input d)) (yes : s.Nonempty) :
    Fintype.card (Seed d (level s.card)) ≤ 8*(useful s (level s.card)).card := by
  let k := level s.card
  have rate := (known_level s yes).2
  change (1:ℚ)/8 ≤ (∑ h : Seed d k, if (survivors s h).card = 1 then 1 else 0) /
    (Fintype.card (Seed d k) : ℚ) at rate
  have num : (∑ h : Seed d k, if (survivors s h).card = 1 then (1:ℚ) else 0) =
      (useful s k).card := by
    calc
      _ = ∑ _ ∈ useful s k, (1:ℚ) := (Finset.sum_filter ..).symm
      _ = _ := by simp
  rw [num] at rate
  have positive : 0 < (Fintype.card (Seed d k) : ℚ) := by exact_mod_cast Fintype.card_pos
  have le := (le_div_iff₀ positive).mp rate
  have clean : (Fintype.card (Seed d k) : ℚ) ≤ 8 * (useful s k).card := by linarith
  exact_mod_cast clean

abbrev Advice (n d : ℕ) := (k : Fin (d+3)) → Fin (8*(n+1)) → Seed d k.val

/-- The same table works for all n-bit public inputs for a fixed family. The table
has no dependency on the individual public input; polynomial-time uniform construction is an extra condition. -/
theorem common_filters {n d} (family : (Fin n → Bool) → Finset (Input d)) :
    ∃ table : Advice n d, ∀ x, (family x).Nonempty ↔
      ∃ (k : Fin (d+3)) (i : Fin (8*(n+1))), Odd (survivors (family x) (table k i)).card := by
  classical
  let pool (k : ℕ) := Finset.univ.filter fun x => (family x).Nonempty ∧ level (family x).card = k
  have lists (k : Fin (d+3)) : ∃ list : Fin (8*(n+1)) → Seed d k.val,
      ∀ x ∈ pool k, ∃ i, list i ∈ useful (family x) k := by
    apply IsolationAdvice.per_length (by decide)
    intro x hx
    obtain ⟨yes,eq⟩ := (Finset.mem_filter.mp hx).2
    rw [← eq]
    exact many (family x) yes
  choose table works using lists
  refine ⟨table,fun x => ⟨fun yes => ?_, fun found => ?_⟩⟩
  · let k : Fin (d+3) := ⟨level (family x).card, by have := (known_level (family x) yes).1; omega⟩
    obtain ⟨i,good⟩ := works k x (by simp [pool,k,yes])
    exact ⟨k,i,(Finset.mem_filter.mp good).2.symm ▸ (by decide : Odd 1)⟩
  · obtain ⟨k,i,h⟩ := found
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty] at h
    simp [survivors] at h

/-- A table can be stored verbatim in polynomially many bits. Each seed consists
of a binary k by d matrix and a binary length-k offset. -/
def tableBits (n d : ℕ) := ∑ k : Fin (d+3), (8*(n+1)) * ((d+1)*k.val)

theorem advice_card (n d : ℕ) : Fintype.card (Advice n d) = 2^tableBits n d := by
  simp only [Advice, Fintype.card_pi, Fintype.card_fin, seed_bits, Finset.prod_const,
    Finset.card_univ, ← pow_mul]
  unfold tableBits
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem advice_bound (n d : ℕ) : tableBits n d ≤ (d+3)*(8*(n+1))*((d+1)*(d+2)) := by
  calc
    _ ≤ ∑ _ : Fin (d+3), (8*(n+1))*((d+1)*(d+2)) := by
      apply Finset.sum_le_sum
      exact fun k _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by simp; ring

/-- Specialization to every original input of length n and its accepting certificates.
The length marker handles shorter and empty witnesses without multiplicities. -/
theorem raw_advice (V : Machine) (n w t : ℕ) :
    ∃ table : Advice n (w+1), ∀ x : Fin n → Bool, Accepts V (List.ofFn x) w t ↔
      ∃ (k : Fin ((w+1)+3)) (i : Fin (8*(n+1))),
        Odd (survivors (witnesses V (List.ofFn x) w t) (table k i)).card := by
  obtain ⟨table,works⟩ := common_filters (fun x : Fin n → Bool => witnesses V (List.ofFn x) w t)
  exact ⟨table,fun x => (witnesses_nonempty V (List.ofFn x) w t).symm.trans (works x)⟩

/-- At fixed input length a single polynomial-size collection of actual filtered-CNF
residue experiments serves every public input of a bounded total verifier. -/
theorem compiled_advice (V : Machine) (n w t : ℕ)
    (total : ∀ x : Fin n → Bool, TotalAt V (List.ofFn x) w t) :
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
    ∃ table : Advice n d, ∀ x : Fin n → Bool, Accepts V (List.ofFn x) w t ↔
      ∃ (k : Fin (d+3)) (i : Fin (8*(n+1))),
        observedBit (ParsimoniousCNF.verifierCNF V (List.ofFn x) w t) (table k i) = 1 := by
  let f := fun x : Fin n → Bool => ParsimoniousCNF.verifierCNF V (List.ofFn x) w t
  obtain ⟨table,works⟩ := common_filters (fun x => modelSet (f x))
  refine ⟨table,fun x => ?_⟩
  have eq : (modelSet (f x)).Nonempty ↔ Accepts V (List.ofFn x) w t :=
    (modelSet_nonempty (f x)).trans (ParsimoniousCNF.verifierCNF_sat_iff V _ _ _ (total x))
  rw [← eq, works x]
  simp only [observedBit_one, Nat.odd_iff, f]

end PhysicalPnp.WitnessFilters
