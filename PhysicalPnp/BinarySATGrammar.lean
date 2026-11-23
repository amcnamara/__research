import PhysicalPnp.HistoryCNF
import Mathlib.Tactic.DeriveFintype

/-! A synchronized input and certificate scanner for the existing binary
SAT encoding. Certificate bits mark literal signs in the source string. -/
namespace PhysicalPnp.BinarySATGrammar

inductive State where
  | top | clause (hit : Bool) | sign (hit : Bool) | tag (hit : Bool) | digit (hit : Bool) | done | bad
  deriving DecidableEq, Fintype

def step : State→Bool→Bool→State
  | .sign h, _, f => .tag (h || f)
  | _, _, true => .bad
  | .top, false, false => .done
  | .top, true, false => .clause false
  | .clause h, false, false => if h then .top else .bad
  | .clause h, true, false => .sign h
  | .tag h, false, false => .clause h
  | .tag h, true, false => .digit h
  | .digit h, _, false => .tag h
  | .done, _, false | .bad, _, false => .bad

def valid (x w : Word) := decide ((x.zip w).foldl (fun q p => step q p.1 p.2) .top = .done)

def digits : Word→Word
  | true::b::rest => b::digits rest
  | _ => []

def address (x : Word) := (digits x).foldr Nat.bit 0

def selected : Word→Word→List (ℕ × Bool)
  | a::xs,f::fs => (if f then [(address xs,a)] else []) ++ selected xs fs
  | _,_ => []

def Consistent (l : List (ℕ × Bool)) := ∀ a∈l,∀ b∈l,a.1=b.1 → a.2=b.2

end PhysicalPnp.BinarySATGrammar
