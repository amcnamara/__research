/-! Scan numbered key fields after an occurrence and wrap to the first matching
key when its last occurrence is reached. The ordinal starts at the supplied base. -/
namespace PhysicalPnp.RingTapeOrbitMath

def seek : List Nat → Nat → (Nat→Nat→Bool) → Option Nat
  | [],_,_ => none
  | k::ks,j,accept => if accept j k then some j else seek ks (j+1) accept

def nextKey (xs : List Nat) (o k : Nat) : Nat :=
  ((seek xs 0 (fun j a=>decide (o<j ∧ a=k))).orElse
    (fun _=>seek xs 0 (fun _ a=>decide (a=k)))).getD 0

end PhysicalPnp.RingTapeOrbitMath
