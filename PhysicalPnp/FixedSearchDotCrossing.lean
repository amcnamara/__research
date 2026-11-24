import PhysicalPnp.FixedSearchDotCrossingPartition
import PhysicalPnp.FixedSearchDotDialogue
import PhysicalPnp.FixedSearchDotWitnessFiles
import PhysicalPnp.FixedSearchTimedGuest

/-! Crossing traffic on the actual first raw SAT query of the positive
inner-product family. A guest with an external timeout can instead be run
on the repository's ordinary tape with the elapsed clock in finite control;
the resulting larger crossing alphabet is charged explicitly. -/
namespace PhysicalPnp.FixedSearch.DotCrossing

open DotDialogue (Sign dot)
open DotWitness (query cut)
open Crossing (record alphabet)

theorem query_separated (M : Machine) (n : ℕ) : Separated M (cut n) (query (n:=n)) := by
  simpa only [Separated,DotWitness.query_split] using split M DotWitness.prefixBits DotWitness.suffix (cut n)
    (DotWitness.cut_pos n) DotWitness.prefix_length

def crossings (M : Machine) (time : Sign n→Sign n→ℕ) (a b : Sign n) :=
  (record M (cut n) (M.initial (query a b) []) (time a b)).length

def errors (out : Sign n→Sign n→Bool) : Finset (Sign n × Sign n) :=
  Finset.univ.filter (fun p => out p.1 p.2≠dot p.1 p.2)

theorem bias_sq (M : Machine) (time : Sign n→Sign n→ℕ) (out : Sign n→Sign n→Bool)
    (halts : ∀a b,(M.run (M.initial (query a b) []) (time a b)).control=.halt (out a b))
    (k : ℕ) (traffic : ∀a b,crossings M time a b≤k) :
    (((2:ℤ)^n)^2-2*(errors out).card)^2 ≤ 2*(alphabet M:ℤ)^k*((2:ℤ)^n)^3 := by
  let tag a b := pack k (trace M (cut n) query time out a b)
  have rect : DotDialogue.Rectangular tag :=
    fun h=>bounded_rectangle M (cut n) query (query_separated M n) time out halts k traffic h
  have bound := DotDialogue.signed_bound tag rect (fun _ z=>z.2)
  rw [DotDialogue.signed_count,label_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at bound
  exact bound

/-- A uniformly correct answer needs at least one label per independent
data bit in log-cardinality units. -/
theorem exact_capacity (M : Machine) (time : Sign n→Sign n→ℕ)
    (halts : ∀a b,(M.run (M.initial (query a b) []) (time a b)).control=.halt (dot a b))
    (k : ℕ) (traffic : ∀a b,crossings M time a b≤k) : 2^n ≤ 2*(alphabet M)^k := by
  have bound := bias_sq M time dot halts k traffic
  have empty : errors (dot (n:=n))=∅ := by simp [errors]
  rw [empty,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero] at bound
  have scaled : (2:ℤ)^n*((2:ℤ)^n)^3 ≤ (2*(alphabet M:ℤ)^k)*((2:ℤ)^n)^3 := by
    calc
      _ = (((2:ℤ)^n)^2)^2 := by ring
      _ ≤ _ := bound
  exact_mod_cast le_of_mul_le_mul_right scaled (by positivity)

def guestReply (i u : ℕ) (a b : Sign n) := Program.answer (catalog i) u (query a b)

def guestCrossings (i u : ℕ) (a b : Sign n) :=
  crossings (TimedGuest.machine i u) (fun _ _=>u+1) a b

theorem guest_alphabet (i u : ℕ) : alphabet (TimedGuest.machine i u)=(u+1)*(i+5)+4 :=
  (Crossing.alphabet_eq _).trans (congrArg (·+4) (TimedGuest.dimensions i u).1)

theorem guest_bias (n i u k : ℕ) (traffic : ∀a b : Sign n,guestCrossings i u a b≤k) :
    (((2:ℤ)^n)^2-2*(errors (guestReply (n:=n) i u)).card)^2 ≤
      2*((((u+1)*(i+5)+4:ℕ):ℤ))^k*((2:ℤ)^n)^3 := by
  have bound := bias_sq (TimedGuest.machine i u) (fun _ _=>u+1) (guestReply i u)
    (fun a b=>TimedGuest.native i u (query a b)) k traffic
  rwa [guest_alphabet] at bound

end PhysicalPnp.FixedSearch.DotCrossing
