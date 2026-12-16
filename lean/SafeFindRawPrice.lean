import SafeFindDossier

/-! A certificate for generating all literal names and signs.
Triples use ordinary natural addresses with unary cost. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

theorem private3.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => private3 (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => private3 p) ?_ hx1
  unfold private3
  find_prog

theorem link3.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => link3 (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ => link3 p.1 p.2) := by
    unfold link3
    find_prog
  exact via2 link3 localCode hx1 hx2

theorem bundle.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => bundle (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => bundle p) ?_ hx1
  unfold bundle
  find_prog

theorem triple.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => triple (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => triple p) ?_ hx1
  unfold triple
  find_prog

theorem cap.program {X : Type} [Wire X]
    {x1 : X → Strands} {x2 : X → Strands} {x3 : X → Strands}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => cap (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : Strands × Strands × Strands => cap p.1 p.2.1 p.2.2) := by
    unfold cap
    find_prog
  exact via3 cap localCode hx1 hx2 hx3

theorem rot.program {X : Type} [Wire X]
    {x1 : X → Strands}
    (hx1 : Prog x1) :
    Prog (fun a => rot (x1 a)) := by
  refine Prog.seq (g:=fun p : Strands => rot p) ?_ hx1
  unfold rot
  find_prog

theorem odd.program {X : Type} [Wire X]
    {x1 : X → Bool} {x2 : X → Strands}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => odd (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : Bool × Strands => odd p.1 p.2) := by
    unfold odd
    find_prog
  exact via2 odd localCode hx1 hx2

theorem panel.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Strands} {x3 : X → Strands}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => panel (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × Strands × Strands => panel p.1 p.2.1 p.2.2) := by
    unfold panel
    find_prog
  exact via3 panel localCode hx1 hx2 hx3

theorem quartet.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => quartet (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Literal => quartet p.1 p.2) := by
    unfold quartet
    find_prog
  exact via2 quartet localCode hx1 hx2

theorem swap.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => swap (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => swap p) ?_ hx1
  unfold swap
  find_prog

theorem flip.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => flip (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => flip p) ?_ hx1
  unfold flip
  find_prog

theorem back.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => back (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ => back p.1 p.2.1 p.2.2) := by
    unfold back
    refine Prog.pointwise (f:=fun p : ℕ × ℕ × ℕ =>
      if decide (p.2.2<p.2.1) then p.1-p.2.1+p.2.2 else p.2.2-p.2.1) ?_ (by simp)
    find_prog
  exact via3 back localCode hx1 hx2 hx3


theorem entry.program {X T : Type} [Wire X] [Wire T] [Inhabited T]
    {l : X → List T} {i : X → ℕ} (p : Prog l) (q : Prog i) :
    Prog (fun x => entry (l x) (i x)) := Prog.get p q Prog.lit

theorem force.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → List Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => force (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × List Literal => force p.1 p.2) := by
    unfold force
    find_prog
  exact via2 force localCode hx1 hx2

theorem pin.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → List Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => pin (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : Source × List Literal => pin p.1 p.2) := by
    unfold pin
    find_prog
  exact via2 pin localCode hx1 hx2

theorem addBits.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → List Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => addBits (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : Word × List Literal => addBits p.1 p.2) := by
    unfold addBits
    find_prog
  exact via2 addBits localCode hx1 hx2

theorem needs.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → History} {x5 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => needs (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × History × ℕ => needs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    unfold needs
    have d (i j : ℕ) : decide (i≠j)=(!(i==j)) := by
      by_cases e : i=j <;> simp [e]
    conv => arg 1; simp only [d]
    find_prog
  exact via5 needs localCode hx1 hx2 hx3 hx4 hx5


#print axioms panel.program
#print axioms needs.program
end SafeFind.Raw
