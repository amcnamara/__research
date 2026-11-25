import PhysicalPnp.WiringProbeRecovery

/-! Read zero and single-wire trials from the public binary word. The known
rail, row count, and data-wire addresses specify the calibration. The copy
permutation is absent from the input arguments of the decoder. -/
namespace PhysicalPnp.WiringProbeExchange.Recovery

open SharingCircle (Order Site data)
variable {R : Type*} [CommRing R]

def rawSample (weights : Fin k → ℕ → R) (w : Word) (address : Fin n → ℕ)
    (c : Fin k) (t : Option (Fin n)) : Option R :=
  reply (weights c) w fun j => t.elim 0 (fun v => if j=address v then 1 else 0)

theorem rawSample_named (rail p : Order n) (name : Site n ↪ ℕ) (weights : Fin k → ℕ → R)
    {w : Word} (parsed : HistoryCNF.parse w=some ((SharingCircle.formula rail p).relabel name))
    (c : Fin k) (t : Option (Fin n)) :
    rawSample weights w (fun i => name (data i)) c t =
      some (samples rail (fun ch i => weights ch i.val) p c t) := by
  rw [rawSample,reply_named _ _ _ _ _ parsed]
  cases t with
  | none => rfl
  | some v =>
    simp [samples,unitTrial,name.injective.eq_iff,SharingCircle.data]
    rfl

def numericDigits (capacity : n≤9^k) (c : Fin k) (i : ℕ) : ZMod 9 :=
  if h : i<n then digits capacity c ⟨i,h⟩ else 0

/-- Use only the baseline and the chosen destination's pulse in each
channel. A failed parse or an out-of-range reconstructed label returns none. -/
def readSource (rail : Order n) (capacity : n≤9^k) (address : Fin n → ℕ) (w : Word)
    (v : Fin n) : Option (Fin n) :=
  let read := rawSample (numericDigits capacity) w address
  if (List.finRange k).all (fun c => (read c none).isSome && (read c (some v)).isSome) then
    source rail capacity (fun c t => (read c t).getD 0) v
  else none

theorem readSource_named (rail p : Order n) (name : Site n ↪ ℕ) (capacity : n≤9^k)
    {w : Word} (parsed : HistoryCNF.parse w=some ((SharingCircle.formula rail p).relabel name))
    (v : Fin n) :
    readSource rail capacity (fun i => name (data i)) w v=some (p.symm v) := by
  have reading (c : Fin k) (t : Option (Fin n)) :
      rawSample (numericDigits capacity) w (fun i => name (data i)) c t =
        some (samples rail (digits capacity) p c t) := by
    simpa [numericDigits,Fin.isLt] using rawSample_named rail p name (numericDigits capacity) parsed c t
  simp [readSource,reading,source_correct]

end PhysicalPnp.WiringProbeExchange.Recovery
