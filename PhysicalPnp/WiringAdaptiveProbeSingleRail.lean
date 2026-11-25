import PhysicalPnp.WiringAdaptiveProbeScan
import PhysicalPnp.WiringSingleRailStates

/-! The seven-station compiler preserves scalar-query power for a publicly
specified rail. Restriction preserves copy-dependent differences and adds a
known offset. A pulse supported on the fifth lane reproduces an old reading. -/
namespace PhysicalPnp.WiringAdaptiveProbe.SingleRail

open SharingCircle (Order word rot)
open WiringProbeExchange (score)
open WiringProbeExchange.DecisionCapacity (address)
open WiringSingleRail (port parts Lane)
open private destination inside from PhysicalPnp.WiringSingleRail

def file (e p : Order n) := word (rot _) (WiringSingleRail.copies e p)

/-- Write indexed weights on station rows and trial values on canonical data
addresses. The trial away from those addresses does not affect the response. -/
def indexed (w a : Fin n → Digit) : Setting :=
  ⟨fun i => if h : i<n then w ⟨i,h⟩ else 0,
   fun j => if h : j/4<n then a ⟨j/4,h⟩ else 0⟩

private theorem address_val (i : Fin n) : address n i = 4*i.val := by
  change 0+4*i.val = _
  omega

theorem indexed_word (e p : Order n) (w a : Fin n → Digit) :
    meter (word e p) (indexed w a)=score e p w a := by
  rw [meter,read_word,Option.getD_some]
  congr 1
  · funext i
    simp [indexed,Fin.isLt]
  · funext i
    simp [Function.comp_apply,indexed,address_val,Fin.isLt]

private theorem content (e p : Order n) (i : Fin n) :
    WiringSingleRail.copies e p (port i 5)=port (p i) 5 := by rw [destination]; rfl

private theorem unchanged (e p q : Order n) (i : Fin n) (l : Lane) (other : l ≠ 5) :
    WiringSingleRail.copies e p (port i l)=WiringSingleRail.copies e q (port i l) := by
  rw [destination,destination]
  fin_cases l <;> first | rfl | exact (other rfl).elim

private theorem port_sum (f : Fin (n*7) → Digit) (off : ∀ i l, l≠5 → f (port i l)=0) :
    ∑ s, f s = ∑ i, f (port i 5) := by
  calc
    _ = ∑ z : Fin n × Lane, f (finProdFinEquiv z) := (finProdFinEquiv.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_eq_single 5 (fun l _ h => off i l h) (by simp)

private theorem score_difference (e p q : Order n) (w a : Fin n → Digit) :
    score e p w a-score e q w a = ∑ i,w i*(a (q i)-a (p i)) := by
  rw [score,score,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Keep the tests and weights presented at the old data lane. -/
def restrict (n : ℕ) (s : Setting) : Setting :=
  indexed (fun i : Fin n => s.weight (port i 5).val)
    (fun i : Fin n => s.trial (address _ (port i 5)))

theorem difference (e p q : Order n) (s : Setting) :
    meter (file e p) s-meter (file e q) s =
      meter (word e p) (restrict n s)-meter (word e q) (restrict n s) := by
  rw [restrict,indexed_word,indexed_word,file,file,meter,meter,read_word,read_word,
    Option.getD_some,Option.getD_some,score_difference,score_difference]
  rw [port_sum]
  · simp only [content,Function.comp_apply]
  · intro i l other
    simp only [unchanged e p q i l other,sub_self,mul_zero]

/-- The offset depends only on the public calibration and the current query.
Both reference replies are evaluated on a prescribed identity copy table. -/
def offset (e : Order n) (s : Setting) : Digit :=
  meter (file e (Equiv.refl _)) s-meter (word e (Equiv.refl _)) (restrict n s)

theorem corrected (e p : Order n) (s : Setting) :
    meter (word e p) (restrict n s)+offset e s=meter (file e p) s := by
  unfold offset
  linear_combination -(difference e p (Equiv.refl _) s)

/-- Put an old data trial at lane five and its old rail neighbor's trial
at lane six. Only the data lanes receive nonzero weights. -/
def lift (e : Order n) (s : Setting) : Setting :=
  indexed (fun v => if (parts v).2=5 then s.weight (parts v).1.val else 0)
    (fun v => s.trial (address n (if (parts v).2=6 then e (parts v).1 else (parts v).1)))

theorem lifted (e p : Order n) (s : Setting) :
    meter (file e p) (lift e s)=meter (word e p) s := by
  rw [file,lift,indexed_word,meter,read_word,Option.getD_some,score,score,port_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [inside i 5 6 rfl,content]
    simp [Function.comp_apply]
  · intro i l other
    simp [other]

end PhysicalPnp.WiringAdaptiveProbe.SingleRail
