import SafeFindSwatches

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def header (f : Bool) := hold (leading f)
def enter (s : Bool) := hold (pads 4 ++ [ProgrammedMatchingStrip.entry s])
def leave (s : Bool) := hold ([ProgrammedMatchingStrip.finish s] ++ resetter)

def planA (k b : ℕ) (r : Row) (f : Bool) :=
  header f ++ (List.range b).flatMap (fun i => trackA r.1 (enabled r i)) ++ quiet (k-(18*b+5))
def planB (k b : ℕ) (r : Row) :=
  enter r.1 ++ (List.range b).flatMap (fun _ => trackB r.1) ++
    (leave r.1 ++ quiet (k-(18*b+10)))
def planC (k b : ℕ) :=
  quiet 5 ++ (List.range b).flatMap (fun _ => trackC) ++ quiet (k-(18*b+5))

def lineA (k b : ℕ) (r : Row) (x : Crossings) :=
  zero 5 ++ (List.range b).flatMap (fun i => qA r.1 (enabled r i) (near (x i))) ++ zero (k-(18*b+5))
def lineB (k b : ℕ) (x : Crossings) :=
  zero 5 ++ (List.range b).flatMap (fun i => qB (far (x i))) ++ (zero 5 ++ zero (k-(18*b+10)))
def lineC (k b : ℕ) (u : Line) :=
  zero 5 ++ (List.range b).flatMap (fun i => qC (u i)) ++ zero (k-(18*b+5))

theorem fullHeader (f : Bool) : Linked (header f) (zero 5) (zero 5) (leading f) := by
  cases f <;> simp [header,hold,leading,resetter,pads,rule,O,empty,
    wire_iff,unpack,Fits,closed,zero,List.replicate_succ]
theorem fullEnter (s : Bool) :
    Linked (enter s) (zero 5) (zero 5) (pads 4 ++ [ProgrammedMatchingStrip.entry s]) := by
  cases s <;> simp [enter,hold,ProgrammedMatchingStrip.entry,pads,rule,empty,
    wire_iff,unpack,Fits,closed,zero,List.replicate_succ]
theorem fullLeave (s : Bool) :
    Linked (leave s) (zero 5) (zero 5) ([ProgrammedMatchingStrip.finish s] ++ resetter) := by
  cases s <;> simp [leave,hold,ProgrammedMatchingStrip.finish,resetter,rule,empty,O,
    wire_iff,unpack,Fits,closed,zero,List.replicate_succ]

theorem many {I : ℕ → Lineup} {p q : ℕ → Levels} {c : ℕ → List Column}
    (one : ∀ i, Linked (I i) (p i) (q i) (c i)) (l : List ℕ) :
    Linked (l.flatMap I) (l.flatMap p) (l.flatMap q) (l.flatMap c) := by
  induction l with
  | nil => exact .nil
  | cons i _ ih => exact (one i).append ih

variable {k b : ℕ} {r : Row} {f : Bool} {u v : Line} {x : Crossings}
theorem segmentA :
    Linked (planA k b r f) (lineC k b u) (lineA k b r x) (rowA k b r f u x) := by
  exact ((fullHeader f).append (many (I:=fun i => trackA r.1 (enabled r i))
    (p:=fun i => qC (u i)) (q:=fun i => qA r.1 (enabled r i) (near (x i)))
    (c:=fun i => firstBlock r.1 (enabled r i) (u i) (x i))
    (fun _ => wind_a ..) _)).append (quiet_link _)

theorem segmentB (sp : 18*b+10 ≤ k) :
    Linked (planB k b r) (lineA k b r x) (lineB k b x) (rowB k b r x) := by
  have eq : zero (k-(18*b+5)) = zero 5 ++ zero (k-(18*b+10)) := by
    rw [show k-(18*b+5) = 5+(k-(18*b+10)) by omega,zero,List.replicate_add]; rfl
  rw [lineA,eq,rowB,List.append_assoc (_ ++ _ ++ _) _ _,List.append_assoc (_ ++ _ ++ _) _ _,← List.append_assoc _ resetter _]
  exact ((fullEnter r.1).append (many (I:=fun _ => trackB r.1)
    (p:=fun i => qA r.1 (enabled r i) (near (x i))) (q:=fun i => qB (far (x i)))
    (c:=fun i => testBlock r.1 (enabled r i) (x i))
    (fun _ => wind_b ..) _)).append ((fullLeave r.1).append (quiet_link _))

theorem segmentC (sp : 18*b+10 ≤ k) :
    Linked (planC k b) (lineB k b x) (lineC k b v) (rowC k b v x) := by
  have eq : zero 5 ++ zero (k-(18*b+10)) = zero (k-(18*b+5)) := by
    rw [show k-(18*b+5) = 5+(k-(18*b+10)) by omega,zero,zero,zero,List.replicate_add]
  rw [lineB,eq]
  exact ((quiet_link 5).append (many (I:=fun _ => trackC)
    (p:=fun i => qB (far (x i))) (q:=fun i => qC (v i))
    (c:=fun i => lastBlock (v i) (x i))
    (fun _ => wind_c ..) _)).append (quiet_link _)

theorem widthC (sp : 18*b+10 ≤ k) (u : Line) : (lineC k b u).length=k := by
  have n := chunk_len b 18 (fun i => qC (u i)) (fun _ => rfl)
  simp only [lineC,List.length_append,n,zero,List.length_replicate]
  omega

#print axioms segmentB
end SafeFind.Raw
