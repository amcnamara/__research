import SafeFindUnmarked

/-! The physical promise talks only about satisfying assignments of
proper ternary CNFs before and after a single extra prohibition. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

open Trace

def HasWord (p : Source) (h : History) :=
  let a := grid p.1
  let l := releases p.1
  ∃ x, Good (file a l p h l) x

def PublicStep (S D : Schedule) (p : Source) (h : History) (r : Bank) (g : Graph) :=
  let a := grid p.1
  let l := releases p.1
  Ready (S p.1) (D p.1) p h r g ∧
    (∀ j, Clean (file a l p h j).1 (file a l p h j).2) ∧ CompleteIndex a l p h r

def Answered (c : Machine.Table) (clock : Bound)
    (p : Source) (h : History) (r : Bank) (g : Graph) :=
  let input := transmit (p,h,r,g)
  ∃ t b, t ≤ clock.eval input.length ∧ (Machine.run c input t).1=0 ∧
    (Machine.run c input t).2.2=serialize (b : Ban) ∧ b.1∈g ∧ HasWord p (h++[b])

def Guarantee (S D : Schedule) (c : Machine.Table) (clock : Bound) :=
  ∀ p, Padding.Shape p → ∀ h r g, PublicStep S D p h r g → HasWord p h →
    Answered c clock p h r g

def Calls (S D : Schedule) (c : Machine.Table) (clock : Bound) (p : Source) :=
  ∀ i h r g, Asked S D (reader transmit c clock) p i h r g →
    PublicStep S D p h r g → HasWord p h → Answered c clock p h r g

variable {S D : Schedule} {p : Source} {h : History} {r : Bank} {g : Graph}
  {c : Machine.Table} {clock : Bound}

theorem certified (shape : Padding.Shape p) (ready : Ready (S p.1) (D p.1) p h r g) :
    PublicStep S D p h r g :=
  ⟨ready,fun _ => file_clean (square_layout shape) ready.legal.1,
    certifies shape (square_layout shape) ready⟩

theorem has_iff (shape : Padding.Shape p) (ok : InRange p.1 h) :
    HasWord p h ↔ Remaining p h := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,_,_,_,valid⟩ := (dossier (square_layout shape) ok).mp hx
    exact ⟨w,valid⟩
  · rintro ⟨w,valid⟩
    exact ⟨_,placed (square_layout shape) ok valid⟩

theorem calls_iff (shape : Padding.Shape p) :
    Calls S D c clock p ↔ Required S D transmit c clock p := by
  constructor
  · intro good i h r g a ready _ live
    obtain ⟨t,b,budget,stop,pick,elig,safe⟩ := good i h r g a (certified shape ready)
      ((has_iff shape ready.legal.1).mpr live)
    exact ⟨_,_,budget,stop,pick,elig,
      (has_iff shape (next_range (p:=p) ready.legal.1 (ready.full elig).1)).mp safe⟩
  · intro good i h r g a step live
    have ready := step.1
    obtain ⟨t,b,budget,stop,pick,elig,safe⟩ := good i h r g a ready
      (valid_book shape (square_layout shape) ready) ((has_iff shape ready.legal.1).mp live)
    exact ⟨_,_,budget,stop,pick,elig,
      (has_iff shape (next_range (p:=p) ready.legal.1 (ready.full elig).1)).mpr safe⟩

open Stacks

def ReturnsGood (program : Cmd) (n : Bound) (p : Source) :=
  ∃ w, Good p w ∧ Returns program n p [w]

theorem output_iff {program : Cmd} {n : Bound}
    (safe : ∃ a, Returns program n p a ∧ Checked p a) :
    ReturnsGood program n p ↔ ∃ w, Returns program n p [w] := by
  obtain ⟨a,r,checked⟩ := safe
  refine ⟨fun ⟨w,_,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨w,h⟩
  have eq : a=[w] := serial_inj (congrArg (fun st => st.2.1) (r.symm.trans h))
  exact ⟨w,checked.2 w (by simp [eq]),h⟩

theorem fromClauses (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n)
    (c : Machine.Table) (clock : Bound) :
    ∃ program : Cmd, ∃ n : Bound,
      (∀ bits, (machine program n bits).1 ∈ control program) ∧
      (∀ p, ∃ a, Returns program n p a ∧ Checked p a) ∧
      (∀ p, (¬∃ w, Good p w) → Returns program n p []) ∧
      (∀ p, (∃ w, Good p w) → (ReturnsGood program n p ↔ Calls S D c clock (Padding.pack p))) ∧
      (Guarantee S D c clock → ∀ p, (∃ w, Good p w) → ReturnsGood program n p) := by
  obtain ⟨program,n,ctrl,safe,dead,yes⟩ := exactSearch S D cs cd hd pos transmit transmit_code c clock
  have right (p : Source) (hit : ∃ w, Good p w) :
      ReturnsGood program n p ↔ Calls S D c clock (Padding.pack p) := by
    obtain ⟨w,hw⟩ := hit
    rw [output_iff (safe p),yes p,calls_iff (Padding.packed_shape hw.2.1)]
    exact ⟨And.right,fun all => ⟨⟨w,hw⟩,all⟩⟩
  refine ⟨_,_,ctrl,safe,dead,right,?_⟩
  intro good p hit
  apply (right p hit).mpr
  obtain ⟨w,hw⟩ := hit
  exact fun _ h r g _ => good (Padding.pack p) (Padding.packed_shape hw.2.1) h r g

#print axioms calls_iff
#print axioms fromClauses
end SafeFind.Raw
