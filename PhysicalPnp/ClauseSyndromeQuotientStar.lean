import PhysicalPnp.ClauseSyndromeQuotientBinary
import PhysicalPnp.ClauseSyndromeQuotientWork
import PhysicalPnp.ClauseSyndromeFiberStar

/-! The free center of the original star makes the two physical readings of
every leaf coincide in the quotient. The full cell list disappears before
the general fiber reader has to materialize any of its label words. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Star

open Fiber.Star (cells edge signal)

private theorem leaf_equal (i : Fin n) :
    project {0} (edge i).right=project {0} (edge i).left := by
  simp [edge,signal,Fiber.prependBit,Finset.erase_eq_of_not_mem,Ne.symm (Fin.succ_ne_zero i)]

theorem empty (n : ℕ) (t : Signal (n+1)) : (prepare (cells n) t).leaf.1=[] := by
  unfold prepare
  rw [cells]
  simp only [List.length_cons,List.length_map,List.length_finRange]
  rw [build_front n _ .left _ t (by simp [binary])]
  apply empty_of_binary
  · simp
  · intro c h
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu
    exact (binary_iff _).mpr (Or.inr (Or.inl (leaf_equal i)))

theorem comparison (n : ℕ) (t : Signal (n+1)) :
    (Fiber.scan (Independent.basis (cells n)) t).value.length=2^n ∧
    (solve (cells n) t).isSome=true ∧
    (Work.measure (cells n) t).work≤64*(n+2)^4 := by
  have source:=Fiber.Star.write_first n t
  obtain ⟨ks,h⟩:=Option.isSome_iff_exists.mp source
  have read : reading (cells n) ks=some t := by simpa using Rails.write_sound _ t ks h
  have ok:= (reachable (cells n) t).mpr ⟨ks,read⟩
  have len : (cells n).length=n+1 := by simp [cells]
  have w:=Work.empty_bound (cells n) t (empty n t)
  rw [len] at w
  exact ⟨Fiber.Star.materialized n t,(complete (cells n) t).mpr ok,w.trans_eq (by ring)⟩

end PhysicalPnp.ClauseSyndrome.Quotient.Star
