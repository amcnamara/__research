import SafeFindPresented
import SafeFindEnumerationCost

namespace SafeFind

theorem observe.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Edge}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => observe (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Word × Edge => observe p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold observe
  find_prog

theorem sameEdge.program {X : Type} [Wire X]
    {x1 : X → Edge} {x2 : X → Edge}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => sameEdge (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Edge × Edge => sameEdge p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold sameEdge
  find_prog

theorem sameInk.program {X : Type} [Wire X]
    {x1 : X → Pattern} {x2 : X → Pattern}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => sameInk (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Pattern × Pattern => sameInk p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold sameInk
  find_prog

theorem localCell.program {X : Type} [Wire X]
    {x1 : X → History} {x2 : X → History} {x3 : X → Edge} {x4 : X → Pattern}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => localCell (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : History × History × Edge × Pattern => localCell p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold localCell
  find_prog

theorem instanceTable.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → History} {x3 : X → History}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => instanceTable (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × History × History => instanceTable p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold instanceTable tab cell
  find_prog

theorem words.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → History} {x4 : X → History}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => words (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × History × History => words p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold words
  find_prog

theorem edges.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => edges (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => edges p) ?_ hx1
  unfold edges
  find_prog

theorem shelf.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → History} {x4 : X → Edge}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => shelf (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × History × Edge => shelf p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold shelf
  find_prog

theorem filled.program {X : Type} [Wire X]
    {x1 : X → Shelf}
    (hx1 : Prog x1) :
    Prog (fun a => filled (x1 a)) := by
  refine Prog.seq (g:=fun p : Shelf => filled p) ?_ hx1
  unfold filled
  find_prog

theorem report.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → History}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => report (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × History => report p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold report
  find_prog

theorem columns.program {X : Type} [Wire X]
    {x1 : X → Bank}
    (hx1 : Prog x1) :
    Prog (fun a => columns (x1 a)) := by
  refine Prog.seq (g:=fun p : Bank => columns p) ?_ hx1
  unfold columns
  find_prog

theorem short.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Bank}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => short (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Bank => short p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold short
  find_prog

#print axioms report.program

end SafeFind
