import PhysicalPnp.PlanarCapacity
import PhysicalPnp.PlanarSpinGrid

/-! Recording the actual finite rectangular thermometer on a plane in the
ambient three-dimensional lattice. -/

namespace PhysicalPnp.PlanarRecords

open AreaSimulation PlanarCapacity PlanarSpinGrid

variable {v m : ℕ}

def address (b : Bit v m) : Column × Fin 4 :=
  (((loc b).1.val,(loc b).2.val),channel b)

theorem address_injective : Function.Injective (@address v m) := by
  intro a b eq
  have row : ((loc a).1.val : ℤ) = (loc b).1.val := congrArg (fun p : Column × Fin 4 => p.1.1) eq
  have col : ((loc a).2.val : ℤ) = (loc b).2.val := congrArg (fun p : Column × Fin 4 => p.1.2) eq
  have rail : channel a=channel b := congrArg (fun p : Column × Fin 4 => p.2) eq
  apply layout_injective v m
  exact Prod.ext (Prod.ext (Fin.ext (Int.ofNat_inj.mp row)) (Fin.ext (Int.ofNat_inj.mp col))) rail

/-- Four fixed slots per physical square. Unused slots are initialized to false. -/
def display (s : State v m) (c : Column) (k : Fin 4) : Bool :=
  decide (∃ b : Bit v m, address b=(c,k) ∧ s b=true)

theorem read_slot (s : State v m) (b : Bit v m) : display s (address b).1 (address b).2 = s b := by
  apply Bool.eq_iff_iff.mpr
  simp only [display,decide_eq_true_eq,Prod.mk.eta]
  exact ⟨fun ⟨a,e,h⟩ => address_injective e ▸ h,fun h => ⟨b,rfl,h⟩⟩

theorem display_injective : Function.Injective (@display v m) := by
  intro a b eq
  funext i
  rw [← read_slot a i,eq,read_slot]

def observations (v m : ℕ) (R : Finset Point) : Finset (R → Option (Fin 4 → Bool)) :=
  Finset.univ.image (fun s : State v m => fun p : R =>
    if p.val.2.2=0 then some (display s (column p.val)) else none)

theorem observed_subset (v m : ℕ) (R : Finset Point) :
    observations v m R ⊆ PlanarCapacity.records (Fin 4 → Bool) R := by
  intro x hx
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
  exact snapshot _ R (display s)

/-- The same face scale works for every grid dimension, input and containing region,
including disconnected regions and those containing only part of the thermometer. -/
theorem entropy (v m : ℕ) (R : Finset Point) {planck faceArea : ℝ} (hp : 0<planck)
    (scale : 2*planck*Real.log 16 ≤ faceArea) :
    Real.log (observations v m R).card ≤ (boundary R).card*faceArea/(4*planck) := by
  have pos : 0<(observations v m R).card := by
    apply Finset.card_pos.mpr
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ : Bit v m => false))⟩
  have le := Finset.card_le_card (observed_subset v m R)
  exact (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)).trans (four_tracks R hp scale)

end PhysicalPnp.PlanarRecords
