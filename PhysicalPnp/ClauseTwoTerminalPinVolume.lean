import PhysicalPnp.ClauseTwoTerminalSharedBoundary
import PhysicalPnp.ClauseTwoTerminalRankDemand

/-! Count all pin words accepted by the parity fragment, including words
that violate switch exclusion. Every addressed junction removes exactly one
bit of freedom. Untouched junctions must have target zero. -/
namespace PhysicalPnp.ClauseTwoTerminal.Pins

open ClauseSyndrome
open PhysicalPnp.ClauseSyndrome.Independent (head tail mix)
open Fiber (prependBit)
open private atom_span from PhysicalPnp.ClauseTwoTerminalRankDemand
open private pulse from PhysicalPnp.ClauseTwoTerminalBoundaryPins
open scoped symmDiff

def addresses : List (Contact r)→List (Fin r)
  | []=>[]
  | c::cs=>c.left.src::c.left.dst::c.right.src::c.right.dst::addresses cs

def atoms (cs : List (Contact r)) := (addresses cs).map (fun i=>({i}:Signal r))

theorem addresses_length (cs : List (Contact r)) : (addresses cs).length=4*cs.length := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [addresses,ih,Nat.mul_succ]

def unpack : (cs : List (Contact r))→Signal (atoms cs).length→List Row
  | [],_=>[]
  | _::cs,u=>⟨head u,head (tail u),head (tail (tail u)),head (tail (tail (tail u)))⟩::
    unpack cs (tail (tail (tail (tail u))))

def pack : (cs : List (Contact r))→List Row→Signal (atoms cs).length
  | [],_=>∅
  | _::_,[]=>∅
  | _::cs,z::zs=>prependBit z.first (prependBit z.second (prependBit z.third (prependBit z.fourth (pack cs zs))))

theorem pack_unpack (cs : List (Contact r)) (u : Signal (atoms cs).length) : pack cs (unpack cs u)=u := by
  induction cs with
  | nil=>ext i; exact Fin.elim0 i
  | cons c cs ih=>simp only [pack,unpack,ih,Fiber.rebuild]

theorem unpack_pack (cs : List (Contact r)) (zs : List Row) (sh : zs.length=cs.length) :
    unpack cs (pack cs zs)=zs := by
  induction cs generalizing zs with
  | nil=>cases zs <;> simp_all [unpack]
  | cons c cs ih=>cases zs <;> simp_all [unpack,pack]

theorem mixed (cs : List (Contact r)) (u : Signal (atoms cs).length) :
    (flux cs (unpack cs u)).value=some (mix (atoms cs) u) := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>
    let v:=tail (tail (tail (tail u)))
    rw [unpack,flux,ih]
    change some (rowParity c ⟨_,_,_,_⟩ ∆ mix (atoms cs) v)=
      some (mix ({c.left.src}::{c.left.dst}::{c.right.src}::{c.right.dst}::atoms cs) u)
    cases a : head u <;> cases b : head (tail u) <;> cases d : head (tail (tail u)) <;>
      cases e : head (tail (tail (tail u))) <;> simp [rowParity,pulse,mix,a,b,d,e,v,symmDiff_assoc]

private theorem equal_width (cs : List (Contact r)) (zs : List Row) (t : Signal r)
    (ok : (flux cs zs).value=some t) : zs.length=cs.length := by
  induction cs generalizing zs t with
  | nil=>cases zs <;> simp_all [flux]
  | cons c cs ih=>
    cases zs with
    | nil=>simp [flux] at ok
    | cons z zs=>
      obtain ⟨p,yes,_⟩:=Option.map_eq_some_iff.mp ok
      simp [ih zs p yes]

def ParityWords (cs : List (Contact r)) (t : Signal r) := {zs : List Row // (flux cs zs).value=some t}

def coefficients (cs : List (Contact r)) (t : Signal r) :
    {u : Signal (atoms cs).length // mix (atoms cs) u=t} ≃ ParityWords cs t where
  toFun u:=⟨unpack cs u.val,by rw [mixed,u.property]⟩
  invFun zs:=⟨pack cs zs.val,by
    have eq:=mixed cs (pack cs zs.val)
    rw [unpack_pack _ _ (equal_width _ _ _ zs.property),zs.property] at eq
    exact Option.some.inj eq.symm⟩
  left_inv u:=Subtype.ext (pack_unpack ..)
  right_inv zs:=Subtype.ext (unpack_pack _ _ (equal_width _ _ _ zs.property))

private theorem fiber_card (xs : List (Signal r)) (t : Signal r) :
    Nat.card {u : Signal xs.length // mix xs u=t}=(Fiber.scan xs t).value.length := by
  let words:=(Fiber.scan xs t).value.toFinset
  have eq : (fun u : Signal xs.length=>mix xs u=t)=(fun u=>u∈words) := by
    funext u; apply propext; simp [words,Fiber.mem_scan]
  rw [eq,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup (Fiber.distinct ..)

theorem volume (cs : List (Contact r)) (t : Signal r) : Nat.card (ParityWords cs t)=
    if t⊆(addresses cs).toFinset then 2^(4*cs.length-(addresses cs).toFinset.card) else 0 := by
  let sites:=(addresses cs).toFinset
  have range : span (atoms cs)=sites.powerset := by
    ext s
    rw [Finset.mem_powerset]
    exact (atom_span (addresses cs) s).trans ⟨fun h _ hi=>List.mem_toFinset.mpr (h _ hi),
      fun h _ hi=>List.mem_toFinset.mp (h hi)⟩
  have dim:=Fiber.span_size (atoms cs)
  rw [range,Finset.card_powerset] at dim
  have rank:=(pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective dim
  have nullity:=Fiber.rank_excess (atoms cs)
  have size : (atoms cs).length=4*cs.length := by simp [atoms,addresses_length]
  have ex : Fiber.excess (atoms cs)=4*cs.length-sites.card := by omega
  have fits : gauss (atoms cs) t=true ↔ t⊆sites := by rw [gauss_iff,range,Finset.mem_powerset]
  rw [←Nat.card_congr (coefficients cs t),fiber_card,Fiber.count,ex]
  simp only [fits,sites]

end PhysicalPnp.ClauseTwoTerminal.Pins
