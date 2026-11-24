import PhysicalPnp.TourSwitchClauseStationaryResidue
import PhysicalPnp.TourSwitchClauseRaw
import Mathlib.Data.Nat.Size

/-! Uniform independent switches and microscopic register bits give a
stationarity flag on an explicit dyadic grid. An estimate strictly within
half a grid step suffices for integer rounding and the model-count residue.
The precision theorem takes that estimate as an input. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat

abbrev Ambient (F : CNF (Fin n)) (h : ℕ) :=
  (Fin n→Bool) × (Site (slots F) F.length→Replica h)

def totalBits (F : CNF (Fin n)) (h : ℕ) := n+h*states (slots F) F.length

def places (F : CNF (Fin n)) (h : ℕ) := n+h*(states (slots F) F.length-1)

theorem ambient_card (F : CNF (Fin n)) (h : ℕ) : Nat.card (Ambient F h)=2^(totalBits F h) := by
  simp [Ambient,Replica,Nat.card_eq_fintype_card,Site,Phase,Block,totalBits,pow_add,pow_mul]

theorem total_split (F : CNF (Fin n)) (h : ℕ) : totalBits F h=h+places F h := by
  let S:=states (slots F) F.length
  have pos : 0<S := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have eq := Nat.sub_add_cancel (show 1≤S by omega)
  change n+h*S=h+(n+h*(S-1))
  calc
    _ = n+h*((S-1)+1) := by rw [eq]
    _ = _ := by ring

theorem count_bits (F : CNF (Fin n)) (h : ℕ) : (Nat.card (Ensemble F h)).size≤totalBits F h+1 := by
  let forget (z : Ensemble F h) : Ambient F h := (z.1,z.2.1)
  have inject : Function.Injective forget := by
    rintro ⟨a,f⟩ ⟨b,g⟩ eq
    obtain rfl : a=b := congrArg Prod.fst eq
    exact congrArg (Sigma.mk a) (Subtype.ext (congrArg Prod.snd eq))
  have le := Nat.card_le_card_of_injective forget inject
  rw [ambient_card] at le
  exact (Nat.size_le_size le).trans_eq Nat.size_pow

/-- Probability that all independently and uniformly loaded records are
stationary under the same uniformly sampled Boolean switch setting. -/
noncomputable def recordFlag (F : CNF (Fin n)) (h : ℕ) : ℝ :=
  (Nat.card (Ensemble F h):ℝ)/(Nat.card (Ambient F h):ℝ)

theorem flag_grid (F : CNF (Fin n)) (h : ℕ) :
    recordFlag F h=(quotientCount F h:ℝ)/(2:ℝ)^places F h := by
  rw [recordFlag,quotient_factor,ambient_card,total_split,pow_add]
  push_cast
  field_simp
  ring

/-- Half a grid step suffices; some individual programs may have a coarser
set of possible flag probabilities. -/
theorem round_count (F : CNF (Fin n)) (h : ℕ) (y : ℝ)
    (error : |y-recordFlag F h|<1/(2:ℝ)^(places F h+1)) :
    ⌊y*(2:ℝ)^places F h+1/2⌋₊=quotientCount F h := by
  let D : ℝ:=2^places F h
  let z : ℝ:=quotientCount F h
  have pos : 0<D := by dsimp [D]; positivity
  have near : |y-z/D|<1/(2*D) := by
    simpa only [D,z,flag_grid,pow_succ,mul_comm] using error
  have scaled : |y*D-z|<1/2 := by
    calc
      _ = |(y-z/D)*D| := by rw [sub_mul,div_mul_cancel₀ _ pos.ne']
      _ = |y-z/D| * D := by rw [abs_mul,abs_of_pos pos]
      _ < (1/(2*D))*D := mul_lt_mul_of_pos_right near pos
      _ = _ := by field_simp; ring
  apply Nat.floor_eq_on_Ico
  change z≤y*D+1/2 ∧ y*D+1/2<z+1
  obtain ⟨lo,hi⟩:=abs_lt.mp scaled
  constructor <;> linarith

theorem models_from_flag (F : CNF (Fin n)) (y : ℝ)
    (error : |y-recordFlag F (n+1)|<1/(2:ℝ)^(places F (n+1)+1)) :
    ⌊y*(2:ℝ)^places F (n+1)+1/2⌋₊ % radix F (n+1)=modelCount F := by
  rw [round_count F (n+1) y error]
  exact models_from_records F

/-- The number of binary places is polynomial in the original parsed file
length. The allowed absolute probability error is exponential in those places. -/
theorem raw_places (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p) :
    places p.formula (p.names.length+1)+1≤totalBits p.formula (p.names.length+1)+1 ∧
    totalBits p.formula (p.names.length+1)+1≤3*(w.length+1)^3 := by
  obtain ⟨names,sites,_⟩:=raw_sizes w p parsed
  constructor
  · rw [total_split]
    omega
  · have bound:=Nat.mul_le_mul (Nat.succ_le_succ names) sites
    unfold totalBits
    nlinarith [Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]

end PhysicalPnp.TourSwitchClauseRouter
