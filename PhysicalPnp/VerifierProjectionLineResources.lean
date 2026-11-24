import PhysicalPnp.VerifierProjectionLine

/-! Explicit site and gate bounds for the uniform four-opcode line, as
polynomials of the public file length. Every record acts on two adjacent
cells, and the finite gate library is the same at every length. -/
namespace PhysicalPnp.VerifierProjectionLine

open ReversibleLine

theorem time_bound (n : ℕ) : deadline n≤49*(n+1)^4 := by
  have pad : BinarySATVerifier.ticks n+(n^3+6*n^2+5*n)=3*(n+1)^3 := by
    simp only [BinarySATVerifier.ticks,BinarySATVerifier.outerTicks,BinarySATVerifier.pairTicks]; ring
  have h : BinarySATVerifier.ticks n≤3*(n+1)^3 := by omega
  have pos : 0<(n+1)^4 := by positivity
  calc
    _ = 16*BinarySATVerifier.ticks n*(n+1)+1 := by unfold deadline; ring
    _ ≤ 16*(3*(n+1)^3)*(n+1)+1 := by gcongr
    _ = 48*(n+1)^4+1 := by ring
    _ ≤ _ := by omega

theorem space_bound (n : ℕ) : slots n≤2453*(n+1)^8 := by
  have p18 : n+1≤(n+1)^8 := by simpa using Nat.pow_le_pow_right (by omega : 0<n+1) (by decide : 1≤8)
  have p48 := Nat.pow_le_pow_right (by omega : 0<n+1) (by decide : 4≤8)
  have time:=time_bound n
  have sq : (deadline n)^2≤2401*(n+1)^8 := calc
    _ ≤ (49*(n+1)^4)^2 := Nat.pow_le_pow_left time 2
    _ = _ := by ring
  unfold slots space firstFresh
  omega

theorem gates_bound (n : ℕ) : (instructions n).length≤2453*(6*49^2+2)*(n+1)^16 := by
  have h:=(resources n).2
  have area:=space_bound n
  have time:=time_bound n
  have p8 := Nat.pow_le_pow_right (by omega : 0<n+1) (by decide : 8≤16)
  calc
    _ ≤ 6*(2453*(n+1)^8)*(49*(n+1)^4)^2+2*(2453*(n+1)^8) := by rw [h.2]; exact h.1.trans (by gcongr)
    _ = 2453*(6*49^2)*(n+1)^16+2*2453*(n+1)^8 := by ring
    _ ≤ 2453*(6*49^2)*(n+1)^16+2*2453*(n+1)^16 := by gcongr
    _ = _ := by ring

end PhysicalPnp.VerifierProjectionLine
