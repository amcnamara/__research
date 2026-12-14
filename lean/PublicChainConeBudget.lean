import Std

/- Integer certificates for the field size in the one-phase readout test.
   The hybrid and the quantum measurement inequality are separate arguments. -/
namespace PublicChainConeBudget

def q : Nat := 2^64
def length : Nat := 1024
def width : Nat := 1024 * length
def errorUnits : Nat := 20 * (width - 1) + 648
def sumExponents : Nat := 1024 * (length * (length + 1) / 2) - length

-- Lower bound 444 / 10^6 on the active fraction.
theorem active_floor :
    10^6 * 649 * 63^21 * 2^19 >
      444 * 2 * 128^19 * 64^2 * (2^19 + 648) := by decide

-- rnum / rden is a lower bound for rho at gap 1/16.
def rden : Nat := 10^6 * 16 * 20 * q
def debit : Nat := (2 + sumExponents) * 10^6 * 16 * 20
def rnum : Nat := 2 * 444 * q - debit

theorem decoder_slack :
    q ≥ 64 * width ∧ 2 * 444 * q > debit ∧
    q * rnum^2 ≥ 64 * width * rden^2 := by decide

-- sqrt(2^20) times the hybrid cost divided by the active floor is < 1/32.
theorem light_cone_error :
    32 * 2^10 * errorUnits * 10^6 < 444 * q := by decide

-- If score ≥ 1/16 and score ≤ error + 2 * amplitude with error ≤ 1/32,
-- the candidate amplitude is ≥ 1/64. All quantities share a denominator.
theorem amplitude_floor (den score err amp : Nat)
    (gap : den ≤ 16 * score) (charge : score ≤ err + 2 * amp)
    (small : 32 * err ≤ den) : den ≤ 64 * amp := by omega

end PublicChainConeBudget
