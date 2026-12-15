import ExtractLoopSizes

/-! Explicit numeric offsets for all source names and all projected label bits. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


variable {N n K b : X → ℕ}

def Idx (r : X → Env) {n : X → ℕ} (i : ∀ x, Fin (n x)) := Has r fun x => (i x).val

namespace Idx
variable {i j : ∀ x, Fin (n x)}

theorem val (h : Idx r i) : Has r (fun x => (i x).val) := h
theorem arg : Idx (bind r n) (fun y => y.2) := Has.arg _ _
theorem const {u : ℕ} (i : Fin u) : Idx r (n := fun _ => u) (fun _ => i) :=
  Has.const i.val
theorem up (h : Idx r i) : Idx (bind r b) (n := fun y => n y.1) (fun y => i y.1) :=
  h.val.up
theorem sub (h : Idx r i) {P : X → Prop} :
    Idx (part r P) (n := fun y => n y.1) (fun y => i y.1) := h.val.sub
theorem eq (hi : Idx r i) (hj : Idx r j) : Knows r fun x => i x = j x :=
  (hi.val.eq hj.val).congr fun _ => Fin.val_injective.eq_iff
theorem lt (hi : Idx r i) (hj : Idx r j) : Knows r fun x => i x < j x :=
  hi.val.lt hj.val
theorem succ (h : Idx r i) : Idx (n := fun x => n x+1) r (fun x => (i x).succ) :=
  h.val.add (Has.const 1)
theorem cast (h : Idx r i) : Idx (n := fun x => n x+1) r (fun x => (i x).castSucc) := h
theorem last (h : Has r n) : Idx (n := fun x => n x+1) r (fun x => Fin.last (n x)) := h
theorem zero [∀ x, NeZero (n x)] : Idx (n := n) r (fun _ => 0) := Has.const 0

theorem slot {i : ∀ x, Fin (N x)} (h : Idx r i) :
    Idx (n := fun x => widthTag (N x)) r (fun x => PublicExtraction.slot (i x)) :=
  h.val.add (Has.const 1)

end Idx

structure Address (r : X → Env) {K : X → ℕ} (d : ∀ x, Slots (K x)) : Prop where
  a : Idx r (n := fun x => D (K x)) (fun x => (d x).1)
  b : Idx r (n := fun x => D (K x)) (fun x => (d x).2)

namespace Address
variable {d : ∀ x, Slots (K x)}

theorem up (h : Address r d) :
    Address (bind r b) (K := fun y => K y.1) (fun y => d y.1) := ⟨h.a.up,h.b.up⟩

theorem code (h : Address r d) (hk : Has r K) :
    Has r (fun x => (finProdFinEquiv (d x)).val) :=
  h.b.val.add (hk.D.mul h.a.val)

theorem modulus (h : Address r d) : Has r fun x => Source.modulus (d x) :=
  h.a.val.add (Has.const 1)

theorem next (h : Address r d) {c : ∀ x, Fin (D (K x))} {u : X → Bit}
    (hc : Idx r c) (hu : Reads r u) :
    Idx (n := fun x => D (K x)) r (fun x => Source.next (d x) (c x) (u x)) :=
  (((Has.const 2).mul hc.val).add hu.val).mod h.modulus
end Address

namespace Num
variable {i j : ∀ x, Fin (n x)} {k : ∀ x, Fin (n x+1)} {d : ∀ x, Slots (K x)}
  {c : ∀ x, Fin (D (K x))}

theorem pad (u : Fin 3) : Idx (n := fun x => count (n x) (K x)) r
    (fun x => number (n x) (K x) (Source.pad u)) := Has.const u.val

theorem original (h : Idx r i) : Idx (n := fun x => count (n x) (K x)) r
    (fun x => number _ _ (Source.original (i x))) :=
  (Has.const 3).add h.val

theorem cell (hn : Has r n) (hj : Idx r j) (hk : Idx r k) :
    Idx (n := fun x => count (n x) (K x)) r
    (fun x => number _ _ (Source.cell (j x) (k x))) :=
  (Has.const 3).add (hn.add (hk.val.add ((hn.add (Has.const 1)).mul hj.val)))

theorem stage (hn : Has r n) (hK : Has r K) (hd : Address r d) (hk : Idx r k) (hc : Idx r c) :
    Idx (n := fun x => count (n x) (K x)) r
    (fun x => number _ _ (Source.stage (d x) (k x) (c x))) :=
  have h := hn.add (Has.const 1)
  have v := (hc.val.add (hK.D.mul hk.val)).add ((h.mul hK.D).mul (hd.code hK))
  (Has.const 3).add (hn.add ((hn.mul h).add v))

theorem data (hn : Has r n) (hK : Has r K) (hd : Address r d) (hi : Idx r i) :
    Idx (n := fun x => count (n x) (K x)) r
    (fun x => number _ _ (Source.data (d x) (i x))) :=
  have h := hn.add (Has.const 1)
  have v := hi.val.add (hn.mul (hd.code hK))
  have z := (hK.D.mul hK.D).mul (h.mul hK.D)
  (Has.const 3).add (hn.add ((hn.mul h).add (z.add v)))

theorem location (hn : Has r n) (hK : Has r K) (hd : Address r d) (hi : Idx r i) :
    Idx (n := fun x => widthTag (count (n x) (K x))) r
    (fun x => Source.location (n x) (K x) (d x) (some (i x))) :=
  (data hn hK hd hi).slot

end Num

#print axioms Num.location
end Loop
end
end PublicExtraction
