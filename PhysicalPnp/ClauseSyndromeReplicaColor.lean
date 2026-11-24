import PhysicalPnp.ClauseSyndromeReplicaResidue
import PhysicalPnp.ClauseTwoTerminalBoundary

/-! A direct geometry of the three-valued residue. Two independent copies
remove the sign of each surviving local factor. On path switches the surviving
junction cuts are precisely proper two-colorings of a three-uniform hypergraph. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Color

open ClauseWalsh (character parity)
open scoped BigOperators symmDiff

def crosses (c : Cell r) (x : Fin r→Bool) := parity c.left x || parity c.right x

def cuts (cs : List (Cell r)) := Finset.univ.filter fun x : Fin r→Bool=>cs.all (crosses · x)

theorem squared (cs : List (Cell r)) (x : Fin r→Bool) :
    (spin cs x:ZMod 3)^2=if cs.all (crosses · x) then 1 else 0 := by
  induction cs with
  | nil=>simp [spin]
  | cons c cs ih=>
    have point : (factor c x:ZMod 3)^2=if crosses c x then 1 else 0 := by
      rw [←Int.cast_pow,factor_square]
      cases h : parity c.left x <;> cases k : parity c.right x <;> simp [crosses,h,k]
      decide
    change (((factor c x*spin cs x:ℤ):ZMod 3))^2=_
    rw [Int.cast_mul,mul_pow,point,ih,List.all_cons]
    cases crosses c x <;> cases cs.all (crosses · x) <;> simp

open private field_spectrum from PhysicalPnp.ClauseSyndromeReplicaResidue

/-- At any target the cut contribution is a single parity sign, evaluated
only on assignments which separate a rail of every switch. -/
theorem two_copy (cs : List (Cell r)) (t : Signal r) :
    (2:ZMod 3)^r*(count (copies cs 2) t:ZMod 3)=∑x∈cuts cs,(character t x:ZMod 3) := by
  rw [field_spectrum,cuts,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rw [copies_spin,Int.cast_pow,squared]
  cases cs.all (crosses · x) <;> simp

theorem all_even (cs : List (Cell r)) :
    (2:ZMod 3)^r*(count (copies cs 2) ∅:ZMod 3)=((cuts cs).card:ZMod 3) := by
  rw [two_copy]
  simp

def path (e : Fin r × Fin r × Fin r) : Cell r :=
  ⟨ClauseTwoTerminal.edge e.1 e.2.1,ClauseTwoTerminal.edge e.2.1 e.2.2⟩

def triples (es : List (Fin r × Fin r × Fin r)) := es.map path

def mixed (e : Fin r × Fin r × Fin r) (x : Fin r→Bool) :=
  (x e.1 != x e.2.1) || (x e.2.1 != x e.2.2)

def properColors (es : List (Fin r × Fin r × Fin r)) :=
  Finset.univ.filter fun x : Fin r→Bool=>es.all (mixed · x)

theorem path_crosses (e : Fin r × Fin r × Fin r) (x : Fin r→Bool) :
    crosses (path e) x=mixed e x := by
  simp only [crosses,path,ClauseTwoTerminal.edge,ClauseWalsh.parity_symmDiff,ClauseWalsh.parity_singleton,mixed]

theorem color_count (es : List (Fin r × Fin r × Fin r)) :
    (2:ZMod 3)^r*(count (copies (triples es) 2) ∅:ZMod 3)=((properColors es).card:ZMod 3) := by
  simpa [cuts,triples,properColors,List.all_map,Function.comp_def,path_crosses] using all_even (triples es)

end PhysicalPnp.ClauseSyndrome.Replica.Color
