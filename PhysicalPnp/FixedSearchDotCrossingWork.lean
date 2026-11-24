import PhysicalPnp.FixedSearchDotCrossing
import PhysicalPnp.FixedSearchDotDialoguePartial

/-! A finite error/time tradeoff with no assumed traffic cap. At a given
cut, only the short-record fibers must form rectangles. Summing the
result over separated cuts charges each real tape transition at most once. -/
namespace PhysicalPnp.FixedSearch.DotCrossing

open DotDialogue (Sign)
open Crossing (record side splice alphabet)

theorem separated_of_layout (M : Machine) (j : ℤ) (input : A→B→Word) (positive : 0<j)
    (before : ∀ (a : A) (b b' : B) (i : ℤ), i<j → layout (input a b) [] i=layout (input a b') [] i)
    (after : ∀ (a a' : A) (b : B) (i : ℤ), j ≤ i → layout (input a b) [] i=layout (input a' b) [] i) :
    Separated M j input := by
  intro a b c d
  have west : side j 0=false := decide_eq_false (by omega)
  simp only [west,splice,Machine.initial,Machine.Config.mk.injEq,true_and]
  funext i
  by_cases h : i<j
  · simp only [side,not_le.mpr h,decide_false,if_true,Sum.inl.injEq]
    exact before a b d i h
  · simp only [side,not_lt.mp h,decide_true,Bool.true_eq_false,if_false,Sum.inl.injEq]
    exact after c a d i (not_lt.mp h)

def loadAt (M : Machine) (j : ℤ) (input : A→B→Word) (time : A→B→ℕ) (p : A×B) :=
  (record M j (M.initial (input p.1 p.2) []) (time p.1 p.2)).length

def heavy (M : Machine) (j : ℤ) (input : Sign n→Sign n→Word) (time : Sign n→Sign n→ℕ) (k : ℕ) :=
  Finset.univ.filter (fun p=>k<loadAt M j input time p)

/-- Every input is charged to the same uniform pair distribution. Exceeding
the permitted traffic on an individual pair is counted explicitly. -/
theorem partial_quarter (M : Machine) (j : ℤ) (input : Sign n→Sign n→Word) (separate : Separated M j input)
    (time : Sign n→Sign n→ℕ) (out : Sign n→Sign n→Bool)
    (halts : ∀a b,(M.run (M.initial (input a b) []) (time a b)).control=.halt (out a b))
    (k : ℕ) (small : 8*(alphabet M)^k≤2^n) :
    2^(2*n) ≤ 4*(errors out).card+2*(heavy M j input time k).card := by
  let tag a b := short k (trace M j input time out a b)
  have rect : DotDialogue.PartialRectangular tag :=
    fun _ _ _ _ _ hab hcd=>short_rectangle M j input separate time out halts k hab hcd
  have agrees (a b : Sign n) (z : Label M k) (label : tag a b=some z) : out a b=z.2 := by
    by_cases h : (trace M j input time out a b).1.length≤k
    · have eq : pack k (trace M j input time out a b)=z := by simpa only [tag,short,if_pos h,Option.some.injEq] using label
      exact congrArg (fun w : Label M k=>w.2) eq
    · simp [tag,short,h] at label
  have budget : 4*Fintype.card (Label M k)≤2^n := by rw [label_count,←Nat.mul_assoc]; exact small
  have loss := DotDialogue.partial_quarter tag rect out (fun _ z=>z.2) agrees budget
  have uncaptured : DotDialogue.uncaptured tag=heavy M j input time k := by
    ext p
    simp only [DotDialogue.uncaptured,heavy,Finset.mem_filter,Finset.mem_univ,true_and,tag,short,trace,loadAt]
    split <;> simp_all
  rwa [uncaptured] at loss

private theorem heavy_paid (M : Machine) (j : ℤ) (input : Sign n→Sign n→Word) (time : Sign n→Sign n→ℕ)
    (k : ℕ) : (k+1)*(heavy M j input time k).card≤∑p,loadAt M j input time p := by
  calc
    _ = ∑ _p ∈ heavy M j input time k,(k+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ heavy M j input time k,loadAt M j input time p := by
      apply Finset.sum_le_sum
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)

/-- Summing over an actual finite set of cuts gives the total native
running time. Neither the answer nor the elapsed time must be uniform
across inputs. -/
theorem sum_cuts (M : Machine) (C : Finset ℤ) (input : Sign n→Sign n→Word)
    (separate : ∀j∈C,Separated M j input) (time : Sign n→Sign n→ℕ) (out : Sign n→Sign n→Bool)
    (halts : ∀a b,(M.run (M.initial (input a b) []) (time a b)).control=.halt (out a b))
    (k : ℕ) (small : 8*(alphabet M)^k≤2^n) :
    C.card*(k+1)*2^(2*n) ≤ 4*C.card*(k+1)*(errors out).card + 2*∑p : Sign n×Sign n,time p.1 p.2 := by
  have paid (j : ℤ) (hj : j∈C) : (k+1)*2^(2*n)≤4*(k+1)*(errors out).card+2*∑p,loadAt M j input time p := calc
    _ ≤ (k+1)*(4*(errors out).card+2*(heavy M j input time k).card) :=
      Nat.mul_le_mul_left _ (partial_quarter M j input (separate j hj) time out halts k small)
    _ = 4*(k+1)*(errors out).card+2*((k+1)*(heavy M j input time k).card) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (heavy_paid M j input time k)) _
  have order : (∑j ∈ C,∑p,loadAt M j input time p) = ∑p,∑j ∈ C,loadAt M j input time p := Finset.sum_comm
  have twice : (∑j ∈ C,2*(∑p,loadAt M j input time p)) = 2*(∑j ∈ C,∑p,loadAt M j input time p) :=
    (Finset.mul_sum ..).symm
  calc
    _ = ∑ _j ∈ C, (k+1)*2^(2*n) := by simp [Nat.mul_assoc]
    _ ≤ ∑j ∈ C, (4*(k+1)*(errors out).card+2*∑p,loadAt M j input time p) := Finset.sum_le_sum paid
    _ = 4*C.card*(k+1)*(errors out).card+2*(∑p,∑j ∈ C,loadAt M j input time p) := by
      rw [Finset.sum_add_distrib,twice,order]
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum
      (fun p _=>Crossing.total_crossings M C (M.initial (input p.1 p.2) []) (time p.1 p.2)))) _

theorem guest_partial (n i u k : ℕ) (small : 8*((u+1)*(i+5)+4)^k≤2^n) :
    2^(2*n) ≤ 4*(errors (guestReply (n:=n) i u)).card +
      2*(Finset.univ.filter (fun p : Sign n×Sign n=>k<guestCrossings i u p.1 p.2)).card := by
  apply partial_quarter (TimedGuest.machine i u) (DotWitness.cut n) DotWitness.query
    (query_separated _ n) (fun _ _=>u+1) (guestReply i u) (fun a b=>TimedGuest.native i u (DotWitness.query a b)) k
  rwa [guest_alphabet]

end PhysicalPnp.FixedSearch.DotCrossing
