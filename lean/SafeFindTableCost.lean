import SafeFindTable
import SafeFindCompile

namespace SafeFind

theorem bit.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => bit (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Word × ℕ => bit p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold bit
  find_prog

theorem entry.program {X : Type} [Wire X]
    {x1 : X → Table} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Bool} {x5 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => entry (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  refine Prog.seq (g:=fun p : Table × ℕ × ℕ × Bool × Bool => entry p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 hx5))))
  unfold entry
  find_prog

theorem attach.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Table} {x3 : X → Bool} {x4 : X → ℕ} {x5 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => attach (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Table × Bool × ℕ × Bool => attach p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 hx5))))
  unfold attach
  find_prog

theorem check.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Table} {x3 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => check (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Table × Word => check p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold check
  find_prog

theorem hide.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Table}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => hide (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Table => hide p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold hide tab cell
  find_prog

#print axioms hide.program

end SafeFind
