import PhysicalPnp.GroundReadoutTernary
import PhysicalPnp.ParityBasis

/-! Bounded truth tables whose distinct addresses refer to variables of one
shared input. A Boolean relation is affine-closed when it contains the
pointwise XOR of any three of its rows. -/
namespace PhysicalPnp.ClauseLocalAffine

abbrev Bits (n : ℕ) := Fin n→Bool
abbrev Equation (n : ℕ) := Finset (Fin n) × Bool

def xor3 (x y z : Bits n) : Bits n := fun i=>(x i ^^ y i) ^^ z i

def Closed (f : Bits n→Bool) := ∀x y z,f x=true → f y=true → f z=true → f (xor3 x y z)=true

structure Block (n : ℕ) where
  address : List (Fin n)
  distinct : address.Nodup
  small : address.length≤3
  table : GroundReadoutTernary.Table address.length

def Block.localWord (B : Block n) (x : Bits n) : Bits B.address.length := fun i=>x (B.address.get i)
def Block.read (B : Block n) (x : Bits n) := B.table.get (B.localWord x)
def Block.Affine (B : Block n) := Closed B.table.get

def Pass (bs : List (Block n)) (x : Bits n) := ∀B∈bs,B.read x=true

def holds (e : Equation n) (x : Bits n) := ClauseWalsh.parity e.1 x=e.2

end PhysicalPnp.ClauseLocalAffine
