import PhysicalPnp.WiringProbeDecisionCapacity

/-! Numerical trials on the actual binary files give exactly the information
in the abstract channel bank. The upper bound includes a finite Boolean
search on the copy sources reconstructed from the measured labels. -/
namespace PhysicalPnp.WiringProbeExchange.DecisionCapacity

open SharingCircle (Order Site data word)
open Recovery (readings signature)
variable {R : Type*} [CommRing R]

def address (n : ℕ) (i : Fin n) : ℕ := WiringNineReader.canonical n (data i)
private theorem address_inj (n : ℕ) : Function.Injective (address n) :=
  fun _ _ h => congrArg Prod.fst ((WiringNineReader.canonical n).injective h)

private theorem parsed (rail p : Order n) : HistoryCNF.parse (word rail p)=some
    ((SharingCircle.formula rail p).relabel (WiringNineReader.canonical n)) := by
  simp only [word,HistoryCNF.parse_serialize,SharingCircle.coded,Std.Sat.CNF.relabel_relabel]
  rfl

def bank (weights : Fin k → Fin n → R) (w : Word) (c : Fin k) (trial : ℕ → R) :=
  reply (fun i => if h : i<n then weights c ⟨i,h⟩ else 0) w trial

theorem bank_word (rail p : Order n) (weights : Fin k → Fin n → R) (c : Fin k) (trial : ℕ → R) :
    bank weights (word rail p) c trial=some (readings rail weights p c (trial ∘ address n)) := by
  unfold bank
  rw [reply_named rail p _ _ _ (parsed rail p)]
  simp [readings,address,Function.comp_def]

theorem bank_iff (rail p q : Order n) (weights : Fin k → Fin n → R) :
    bank weights (word rail p)=bank weights (word rail q) ↔ readings rail weights p=readings rail weights q := by
  constructor
  · intro equal
    funext c trial
    let x := Function.extend (address n) trial (fun _ => 0)
    have ext_ : x ∘ address n=trial := by
      funext i
      exact (address_inj n).extend_apply trial (fun _ => 0) i
    have hit := congrFun (congrFun equal c) x
    simpa only [bank_word,ext_,Option.some.injEq] using hit
  · intro equal
    funext c trial
    simp only [bank_word,equal]

def RawPreservesSAT (weights : Fin k → Fin n → R) : Prop :=
  ∀ rail p q : Order n, bank weights (word rail p)=bank weights (word rail q) →
    (HistoryCNF.BinarySAT (word rail p) ↔ HistoryCNF.BinarySAT (word rail q))

theorem raw_iff (weights : Fin k → Fin n → R) : RawPreservesSAT weights ↔ PreservesSAT weights := by
  simp only [RawPreservesSAT,PreservesSAT,bank_iff]

theorem raw_capacity (j k : ℕ) :
    (∃ weights : Fin k → Fin (12+j*3) → ZMod 9, RawPreservesSAT weights) ↔ 12+j*3≤9^k := by
  simpa only [raw_iff] using nine_capacity j k

private def accepts (rail : Order n) (back : Fin n → Fin n) : Bool :=
  decide (∃ a : Fin n → Bool, ∀ v,
    (a (back v)).toNat+(a (rail (back v))).toNat+(a v).toNat=1)

private theorem accepts_iff (rail p : Order n) :
    accepts rail p.symm=true ↔ HistoryCNF.BinarySAT (word rail p) := by
  rw [accepts,decide_eq_true_eq,SharingCircle.word_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun i => by simpa using h (p i)⟩
  · rintro ⟨a,h⟩
    exact ⟨a,fun v => by simpa using h (p.symm v)⟩

/-- Enumerate Boolean models after decoding a stored table of measurements.
The capacity theorem bounds information in the fixed measurement bank. -/
def decideSamples (rail : Order n) (capacity : n≤9^k) (observed : Fin k → Option (Fin n) → ZMod 9) :
    Option Bool :=
  let back := Recovery.source rail capacity observed
  if (List.finRange n).all (fun v => (back v).isSome) then
    some (accepts rail (fun v => (back v).getD v))
  else none

theorem decide_samples_iff (rail p : Order n) (capacity : n≤9^k) :
    decideSamples rail capacity (Recovery.samples rail (Recovery.digits capacity) p)=some true ↔
      HistoryCNF.BinarySAT (word rail p) := by
  simpa [decideSamples,Recovery.source_correct] using accepts_iff rail p

end PhysicalPnp.WiringProbeExchange.DecisionCapacity
