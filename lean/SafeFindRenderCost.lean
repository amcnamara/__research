import SafeFindRender

namespace SafeFind.Print
open Strip

theorem bulk (k : ℕ) (v : Word) (rs : Matrix) :
    concatenate k v false rs = rs.flatMap (fun r => rowBits k v r false) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [concatenate,ih,List.flatMap_cons,row_eq]

def stack (k : ℕ) (v : Word) (f : Bool) (rs : Matrix) :=
  if rs.isEmpty then [] else
    rowBits k v (rs.headD (false,[])) f ++ rs.tail.flatMap (fun r => rowBits k v r false)

theorem stack_eq (k : ℕ) (v : Word) (f : Bool) (rs : Matrix) :
    stack k v f rs = concatenate k v f rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    rw [stack,if_neg (by simp),List.headD_cons,List.tail_cons,row_eq,concatenate,bulk]

theorem stack.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Word} {x3 : X → Bool} {x4 : X → Matrix}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => stack (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × Word × Bool × Matrix => stack p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold stack
    find_prog
  exact via4 stack localCode hx1 hx2 hx3 hx4

theorem concatenate.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Word} {x3 : X → Bool} {x4 : X → Matrix}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => concatenate (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × Word × Bool × Matrix => concatenate p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    simp only [← stack_eq]
    find_prog
  exact via4 concatenate localCode hx1 hx2 hx3 hx4

theorem spacing.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => spacing (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ => spacing p.1 p.2) := by
    unfold spacing
    find_prog
  exact via2 spacing localCode hx1 hx2

theorem period.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => period (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => period p.1 p.2.1 p.2.2) := by
    unfold period
    find_prog
  exact via3 period localCode hx1 hx2 hx3

theorem helpers.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => helpers (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => helpers p.1 p.2.1 p.2.2) := by
    unfold helpers
    find_prog
  exact via3 helpers localCode hx1 hx2 hx3

theorem expand.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => expand (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × Word => expand p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold expand
    find_prog
  exact via4 expand localCode hx1 hx2 hx3 hx4

theorem earlier.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → ℕ} {x5 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => earlier (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × ℕ × Word => earlier p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    unfold earlier
    find_prog
  exact via5 earlier localCode hx1 hx2 hx3 hx4 hx5

theorem pitch.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => pitch (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => pitch p) ?_ hx1
  unfold pitch
  find_prog

theorem mark.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => mark (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ => mark p.1 p.2.1 p.2.2) := by
    unfold mark
    change Prog (fun p : ℕ × ℕ × ℕ => 108*(p.1+5+18*p.2.1+8)+9+3*rem (3-p.2.2) 3)
    find_prog
  exact via3 mark localCode hx1 hx2 hx3

theorem address.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Tap}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => address (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Tap => address p.1 p.2.1 p.2.2) := by
    unfold address
    find_prog
  exact via3 address localCode hx1 hx2 hx3

theorem location.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → Tap}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => location (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × Tap => location p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold location
    find_prog
  exact via4 location localCode hx1 hx2 hx3 hx4

theorem inspectTarget.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => inspectTarget (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × Word => inspectTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold inspectTarget
    find_prog
  exact via4 inspectTarget localCode hx1 hx2 hx3 hx4

#print axioms expand.program
#print axioms earlier.program
#print axioms inspectTarget.program
end SafeFind.Print
