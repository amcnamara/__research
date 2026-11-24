import PhysicalPnp.DetectorPlacementQuenchCalibration

/-! Exact randomness and decision content of a one-quench program. The finite
tape generates one independent occupancy decision per site. Mixing public
programs preserves their probability of proposing a satisfying direction. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open Std.Sat Cooling
open scoped BigOperators

abbrev Tape (n k : ℕ) := Fin n → Fin k → Bool

def trial (F : CNF (Fin n)) (w : Fin n→Bool) (t : Tape n k) : Bool :=
  F.eval w && decide (∀ i,t i≠fun _=>false)

theorem trial_count (F : CNF (Fin n)) (w : Fin n→Bool) (k : ℕ) :
    (Finset.univ.filter (fun t : Tape n k=>trial F w t=true)).card =
      if F.eval w then (2^k-1)^n else 0 := by
  by_cases sat : F.eval w=true
  · let live := (Finset.univ : Finset (Fin k→Bool)).erase (fun _=>false)
    have eq : Finset.univ.filter (fun t : Tape n k=>trial F w t=true)=
        Fintype.piFinset (fun _ : Fin n=>live) := by
      ext t
      simp [trial,sat,live,Fintype.mem_piFinset]
    rw [eq,Fintype.card_piFinset,if_pos sat]
    simp [live,Finset.card_erase_of_mem,Fintype.card_fun]
  · simp [trial,sat]

theorem tape_size (n k : ℕ) : Fintype.card (Tape n k)=2^(n*k) := by
  simp only [Tape,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [←pow_mul,Nat.mul_comm]

noncomputable section

theorem fair_tape (F : CNF (Fin n)) (w : Fin n→Bool) (k : ℕ) (hk : 2≤2^k) :
    ((Finset.univ.filter (fun t : Tape n k=>trial F w t=true)).card:ℝ)/Fintype.card (Tape n k) =
      Locality.scheduleHit F (schedule F (calibration F (2^k)) w) := by
  rw [trial_count,tape_size,calibrated_hit F _ hk w]
  by_cases sat : F.eval w=true
  · simp only [sat,if_true,Nat.cast_pow,Nat.cast_sub (show 1≤2^k by omega),Nat.cast_one,Nat.cast_ofNat]
    rw [Nat.mul_comm n k,pow_mul,←div_pow]
    congr 1
    field_simp
  · simp [sat]

def mixture (F : CNF (Fin n)) (β : ℝ) (directions : (Fin n→Bool)→ℝ) :=
  ∑ w,directions w*Locality.scheduleHit F (schedule F β w)

theorem mixture_exact (F : CNF (Fin n)) (β : ℝ) (hβ : 0≤β) (directions : (Fin n→Bool)→ℝ) :
    mixture F β directions = (∑w∈ClauseFrontierForest.models F,directions w)*(occupancy F β)^n := by
  simp only [mixture,schedule_hit F β hβ,ClauseFrontierForest.models,Finset.sum_mul,
    Finset.sum_filter,mul_ite,ite_mul,mul_zero,zero_mul]

theorem fair_directions (F : CNF (Fin n)) (β : ℝ) (hβ : 0≤β) :
    mixture F β (fun _=>1/(2:ℝ)^n) =
      ((ClauseFrontierForest.models F).card:ℝ)/(2:ℝ)^n*(occupancy F β)^n := by
  rw [mixture_exact F β hβ]
  simp [div_eq_mul_inv]

/-- The raw physical design predicate asks whether some direction program can
succeed with probability at least one half. Malformed inputs reject. -/
noncomputable def word (v : Word) : Bool := by
  classical
  exact match SpectralRawFormula.parse v with
  | none=>false
  | some p=>decide (∃ w,1/2 ≤ Locality.scheduleHit p.formula
      (schedule p.formula (calibration p.formula (levels p.names.length)) w))

theorem word_eq (v : Word) : word v=DetectorPlacement.decides v := by
  apply Bool.eq_iff_iff.mpr
  cases h : SpectralRawFormula.parse v with
  | none => simp [word,DetectorPlacement.decides,h]
  | some p =>
    simp only [word,DetectorPlacement.decides,h,decide_eq_true_eq,exists_iff]
    exact exists_congr (half_iff p.formula)

theorem native_iff : InP word ↔ PEqualsNP := by
  rw [funext word_eq]
  exact DetectorPlacement.native_iff

end
end PhysicalPnp.DetectorPlacement.Quench
