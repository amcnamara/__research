import PhysicalPnp.ClauseFrontierCubes
import PhysicalPnp.LocalReferenceSpin

/-! A violation cube is the set of signed literal occurrences that must all
be false. Its volume is computed by counting free coordinates. -/
namespace PhysicalPnp.ClauseCubeMass

open Std.Sat
abbrev Key (n : ℕ) := Finset (Fin n×Bool)
abbrev Bits (n : ℕ) := Fin n→Bool
abbrev Formula := LocalReferenceSpin.Formula

def Allows (s : Key n) (x : Bits n) : Prop := ∀l∈s,x l.1≠l.2

instance (s : Key n) (x : Bits n) : Decidable (Allows s x) :=
  inferInstanceAs (Decidable (∀l∈s,x l.1≠l.2))

def Consistent (s : Key n) : Prop := ∀i : Fin n,(i,false)∈s→(i,true)∉s

instance (s : Key n) : Decidable (Consistent s) :=
  inferInstanceAs (Decidable (∀i : Fin n,(i,false)∈s→(i,true)∉s))

theorem allows_consistent (s : Key n) {x : Bits n} (h : Allows s x) : Consistent s := by
  intro i off on_
  have a:=h (i,false) off
  have b:=h (i,true) on_
  cases eq:x i <;> simp [eq] at *

theorem clause_false (c : CNF.Clause (Fin n)) (x : Bits n) : Allows c.toFinset x ↔ c.eval x=false := by
  simp [Allows,CNF.Clause.eval]

theorem allows_union (s t : Key n) (x : Bits n) : Allows (s∪t) x ↔ Allows s x ∧ Allows t x := by
  simp only [Allows,Finset.forall_mem_union]

def mark (s : Key n) (x : Bits n) : ℤ := if Allows s x then 1 else 0

theorem mark_union (s t : Key n) (x : Bits n) : mark (s∪t) x=mark s x*mark t x := by
  by_cases a:Allows s x <;> by_cases b:Allows t x <;> simp [mark,allows_union,a,b]

theorem mark_impossible (s : Key n) (bad : ¬Consistent s) (x : Bits n) : mark s x=0 :=
  if_neg (fun h=>bad (allows_consistent s h))

def free (s : Key n) := Finset.univ.filter (fun i : Fin n=>(i,false)∉s ∧ (i,true)∉s)
def base (s : Key n) (i : Fin n) := decide ((i,false)∈s)

/-- Volume in the counting measure on all n declared Boolean variables. -/
def volume (s : Key n) : ℕ := if Consistent s then 2^(free s).card else 0

private theorem off_iff (s : Key n) (ok : Consistent s) (x : Bits n) :
    Allows s x ↔ ClauseFrontier.off (free s) x (base s) := by
  constructor
  · intro h i fixed
    by_cases z:(i,false)∈s
    · have a : x i≠false:=h (i,false) z
      simpa [base,z] using Bool.eq_true_of_not_eq_false a
    · have o : (i,true)∈s:=by simpa [free,z] using fixed
      have a : x i≠true:=h (i,true) o
      simpa [base,z] using Bool.eq_false_of_not_eq_true a
  · rintro h ⟨i,b⟩ hl
    cases b with
    | false=>
      have same:=h i (by simp [free,hl])
      simpa [base,hl] using same
    | true=>
      have z : (i,false)∉s:=fun mem=>ok i mem hl
      have same:=h i (by simp [free,hl])
      simpa [base,z] using same

theorem volume_sum (s : Key n) : ∑x : Bits n,mark s x=(volume s:ℤ) := by
  by_cases ok:Consistent s
  · have same : (Finset.univ.filter (Allows s))=ClauseFrontier.cube (free s) (base s) := by
      ext x;simp [off_iff s ok]
    calc
      _ = ((Finset.univ.filter (Allows s)).card:ℤ) := by simp [mark]
      _ = _ := by rw [same,ClauseFrontier.cube_card];simp [volume,ok]
  · simp [volume,ok,mark_impossible s ok]

end PhysicalPnp.ClauseCubeMass
