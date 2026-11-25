import PhysicalPnp.IncidenceBagColorSATMenuMass
import PhysicalPnp.OraclePhysicalDiagonal
import PhysicalPnp.MachineReduction

/-! A covering pool can be chosen separately for each public input.
On the signed-unit files its subset count still exceeds any polynomial
in the original bit length at arbitrarily large sizes. This quantity
is the parameter in the indexed reader's sufficient work bound. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Limits

theorem bit_length (k : ℕ) : bitLength k ≤ 1+13*k+6*k^2 := by
  have names (xs : List (Fin k)) : (xs.map (fun i=>i.val.size)).sum ≤ xs.length*k := by
    induction xs with
    | nil=>simp
    | cons i xs ih=>
      have digit : i.val.size ≤ i.val := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have sum:=names (List.finRange k)
  rw [List.length_finRange] at sum
  unfold bitLength
  rw [pow_two]
  omega

/-- All sign patterns at one chosen length work simultaneously, even if
each input supplies its own list after the file has been read. -/
theorem cofinal (p : Polynomial ℕ) (lower : ℕ) :
    ∃ k>lower,∀ (s : Bits k) (tips : List ℕ),PoolRead.Covered (file s) tips →
      p.eval (file s).length < 2^(PoolRead.clip (raw (file s)).sites tips).card := by
  let lengthPoly : Polynomial ℕ:=1+13*Polynomial.X+6*Polynomial.X^2
  obtain ⟨k,large,exceeds⟩:=OraclePhysical.fresh_length (p.comp lengthPoly) lower
  have beyond : p.eval (1+13*k+6*k^2) < 2^k := by
    simpa [lengthPoly,Polynomial.eval_comp] using exceeds
  refine ⟨k,large,?_⟩
  intro s tips ok
  have cap := MachineReduction.mono p ((file_length s).le.trans (bit_length k))
  have many := Mass.covered_size s tips ok
  exact (cap.trans_lt beyond).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- A complete list generator cannot satisfy the subset-count premise
of `PoolRead.polynomial_work`, regardless of its own generation cost. -/
theorem no_polynomial_pool (propose : Word→Work.Job (List ℕ))
    (covers : ∀ x,HistoryCNF.BinarySAT x → PoolRead.Covered x (propose x).value) :
    ¬∃ p : Polynomial ℕ,∀ x,2^(PoolRead.clip (raw x).sites (propose x).value).card≤p.eval x.length := by
  rintro ⟨p,bound⟩
  obtain ⟨k,_,big⟩:=cofinal p 0
  let s : Bits k:=fun _=>false
  exact Nat.not_lt_of_ge (bound (file s)) (big s _ (covers (file s) (file_sat s)))

end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Limits
