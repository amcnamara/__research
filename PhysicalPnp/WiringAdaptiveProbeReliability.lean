import PhysicalPnp.WiringAdaptiveProbeCapacity

/-! A shared, finite uniform random seed can choose the full adaptive reader.
Averaging the deterministic count bounds its permutation identification rate. -/
namespace PhysicalPnp.WiringAdaptiveProbe

open SharingCircle (Order word)

def successes [Fintype σ] (rail : Order n) (P : σ → Protocol (Order n) t) (p : Order n) : ℕ :=
  ∑ seed, if (P seed).run (meter (word rail p))=p then 1 else 0

theorem successes_le [Fintype σ] (rail : Order n) (P : σ → Protocol (Order n) t) :
    (∑ p, successes rail P p) ≤ Fintype.card σ*9^t := by
  unfold successes
  rw [Finset.sum_comm]
  calc
    _ = ∑ seed, (identified rail (P seed)).card := by
      apply Finset.sum_congr rfl
      intro seed _
      exact (Finset.card_filter _ _).symm
    _ ≤ ∑ _ : σ, 9^t := Finset.sum_le_sum (fun seed _ => identified_le rail (P seed))
    _ = _ := by simp

/-- In particular a worst-case success rate of two thirds requires
`2*n! ≤ 3*9^t`. The seed is independent of the unknown copy permutation. -/
theorem reliable_identification [Fintype σ] [Nonempty σ] (rail : Order n)
    (P : σ → Protocol (Order n) t) (a d : ℕ)
    (rate : ∀ p, a*Fintype.card σ ≤ d*successes rail P p) :
    a*n.factorial ≤ d*9^t := by
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => rate p)
  simp only [←Finset.mul_sum] at total
  have bound := total.trans (Nat.mul_le_mul_left d (successes_le rail P))
  apply Nat.le_of_mul_le_mul_left (c:=Fintype.card σ) _ Fintype.card_pos
  simpa [Order,Fintype.card_perm,mul_assoc,mul_left_comm,mul_comm] using bound

/-- All nine dial positions can occur on a single fixed physical query, even
with the rail already specified. Each desired position is attained by a
concrete transposition of the unobserved copy permutation. -/
theorem single_dial_onto (rail : Order n) (enough : 9 ≤ n) :
    ∃ s : Setting, ∀ r : Digit, ∃ p : Order n, read s (word rail p)=some r := by
  let v : Fin n := ⟨0,by omega⟩
  let w (i : Fin n) : Digit := i.val
  let adr := WiringProbeExchange.DecisionCapacity.address n
  have inj : Function.Injective adr :=
    fun _ _ h => congrArg Prod.fst ((WiringNineReader.canonical n).injective h)
  let s : Setting := ⟨fun i => i, fun j => if j=adr v then 1 else 0⟩
  refine ⟨s, fun r => ?_⟩
  let d := (∑ i, w i)-w v-w (rail.symm v)-r
  let j : Fin n := ⟨d.val,lt_of_lt_of_le (ZMod.val_lt d) enough⟩
  let p := Equiv.swap v j
  have back : p.symm v=j := by simp [p]
  have wj : w j=d := ZMod.natCast_zmod_val d
  have obs : (s.trial ∘ adr) = WiringProbeExchange.Recovery.unitTrial v := by
    funext i
    simp [s,Function.comp_def,WiringProbeExchange.Recovery.unitTrial,inj.eq_iff]
  refine ⟨p,?_⟩
  rw [read_word]
  congr 1
  change WiringProbeExchange.score rail p w (s.trial ∘ adr)=r
  rw [obs]
  have col := WiringProbeExchange.Recovery.column rail p w v
  have zero : WiringProbeExchange.score rail p w (fun _ => 0)=∑ i,w i := by
    simp [WiringProbeExchange.score]
  rw [zero,back,wj] at col
  unfold d at col
  linear_combination -col

end PhysicalPnp.WiringAdaptiveProbe
