import PhysicalPnp.RingTapeOrbit
import PhysicalPnp.RingTapeTriplesBurst
import PhysicalPnp.WiringTripleRouting

/-! The finite table for the three columns of an occurrence gadget. Every
address has a fixed offset from the current occurrence, its cyclic successor,
or the start of the anchor block. Each instruction appends one unary field. -/
namespace PhysicalPnp.RingTapeColumns
open HistoryWriter HistoryWriter.Stream RingTape
open RingTapeOrbit (Reg)
open WiringTripleRouting (Color)

inductive Address
  | here (offset : ℕ)
  | there (offset : ℕ)
  | anchor
  deriving DecidableEq, Repr

def Address.value (h o q : ℕ) : Address → ℕ
  | .here off => 9*o+off
  | .there off => 9*q+off
  | .anchor => 9*h+o

def linkAddress (a k c : Color) : Address :=
  let t := c-(a+k)
  if t=0 then
    if k=0 then .anchor else if k=1 then .here (3*a.val) else .there (3*a.val)
  else .here (3*a.val+t.val)

def originalAddress (r c : Color) : Address := .here (9*(c-r).val+3*c.val)

def colors : List Color := [0,1,2]
def linkFields := colors.flatMap (fun a=>colors.flatMap (fun k=>colors.map (linkAddress a k)))
def originalFields := colors.flatMap (fun r=>colors.map (originalAddress r))

def emitAddress : Address → Program Reg
  | .here tag => unaryField .outerIndex .scratch (by decide) 9 tag
  | .there tag => unaryField .answer .scratch (by decide) 9 tag
  | .anchor => seq (burst .count .scratch (by decide) 9) (unaryField .outerIndex .scratch (by decide) 1 0)

@[simp] theorem emitAddress_changed (u : Address) (r : Reg) (h : r≠.scratch) :
    r∉(emitAddress u).changed := by
  cases u <;> simp [emitAddress,seq,h]

def clipped (w : Word) (b : Bank Reg) (r : Reg) := min w.length (b.reg r)

theorem emitAddress_out (u : Address) (w : Word) (b : Bank Reg) :
    ((emitAddress u).run w b).out=b.out++unary (u.value (clipped w b .count)
      (clipped w b .outerIndex) (clipped w b .answer)) := by
  cases u with
  | here off => simp [emitAddress,unaryField_run,Address.value,clipped]
  | there off => simp [emitAddress,unaryField_run,Address.value,clipped]
  | anchor =>
    change ((unaryField Reg.outerIndex .scratch (by decide) 1 0).run w
      ((burst Reg.count .scratch (by decide) 9).run w b)).out=_
    rw [burst_run,unaryField_run]
    simp only [Function.update_of_ne (show Reg.outerIndex≠.scratch by decide),one_mul,Nat.add_zero,
      Address.value,clipped,unary,RingTapeSource.unary,List.replicate_add,List.append_assoc]

def emitFields : List Address → Program Reg
  | [] => skip
  | u::us => seq (emitAddress u) (emitFields us)

theorem emitFields_safe (us : List Address) {r : Reg} (h : r≠.scratch) : r∉(emitFields us).changed := by
  induction us with
  | nil => simp [emitFields,skip]
  | cons u us ih => simp [emitFields,seq,emitAddress_changed _ _ h,ih]

def rendering (us : List Address) (h o q : ℕ) := keys (us.map (Address.value h o q))

theorem emitFields_out (us : List Address) (w : Word) (b : Bank Reg) :
    ((emitFields us).run w b).out=b.out++rendering us (clipped w b .count)
      (clipped w b .outerIndex) (clipped w b .answer) := by
  induction us generalizing b with
  | nil => simp [emitFields,skip,rendering,keys]
  | cons u us ih =>
    have keep (r : Reg) (h : r≠.scratch) :
        clipped w ((emitAddress u).run w b) r=clipped w b r := by
      rw [clipped,(emitAddress u).keeps w b r (emitAddress_changed u r h)];rfl
    change ((emitFields us).run w ((emitAddress u).run w b)).out=_
    rw [ih,keep .count (by decide),keep .outerIndex (by decide),keep .answer (by decide),emitAddress_out]
    simp only [rendering,List.map_cons,keys,List.flatMap_cons,List.append_assoc]

end PhysicalPnp.RingTapeColumns
