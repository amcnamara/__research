import SafeFindRawCode
import SafeFindSharp

/-! No source formula, internal arithmetic circuit, hidden assignment
or test for live status occurs on this reader's input tape. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def file (a l : ℕ) (p : Source) (h : History) (j : ℕ) :=
  pin (base a l p) (needs a l p h j)

def complete (a l : ℕ) (p : Source) (h : History) (j : ℕ) (w : Word) :=
  addBits w (needs a l p h j)

def index (a l : ℕ) (p : Source) (h : History) (r : Bank) : List Example :=
  (book a l p r).map fun z => (z.1,z.2.1,z.2.2.1,complete a l p h z.2.2.1 z.2.2.2)

def inventory (q : Query) :=
  let p := q.1
  let a := grid p.1
  let l := releases p.1
  let h := q.2.1
  let r := q.2.2.1
  (p.1,h,r,q.2.2.2,base a l p,
   (List.range l).map (fun i => location a l p (releaseKey i)),
   (List.range p.1).map (fun i => location a l p (targetKey a i 1)),
   signs a l p h, signs a l p (candidates p.1), index a l p h r)

def transmit (q : Query) := serialize (inventory q)

theorem inventory_code : Prog inventory := by
  unfold inventory index complete
  find_prog

theorem transmit_code : Prog transmit := serialize.program inventory_code
theorem file_code : Prog (fun v : ℕ × ℕ × Source × History × ℕ =>
    file v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  unfold file
  find_prog

variable {a l s d j : ℕ} {p : Source} {h : History} {b : Ban} {x w : Word}
  {r : Bank} {g : Graph}

theorem file_clean (lay : Layout p.1 a l) (legal : InRange p.1 h) :
    Clean (file a l p h j).1 (file a l p h j).2 :=
  pin_clean (p:=base a l p) (base_clean a l p) (needs_safe (j:=j) lay legal)

theorem placed (lay : Layout p.1 a l) (legal : InRange p.1 h)
    (sat : Match a l p h j w) : Good (file a l p h j) (complete a l p h j w) :=
  (dossier lay legal).mpr ⟨w,_,rfl,by simp,sat⟩

theorem prev_bit {t : Tap} (sat : Signed a l p w) (ok : Interior (names a) t) :
    bit (complete a l p h j w) (location a l p t)=bit w (location a l p t) := by
  have len := (base_iff.mpr sat).1
  exact before (by rw [len]; exact inside ok)

theorem prev_read (sat : Signed a l p w) :
    inspectTarget a l p (complete a l p h j w)=inspectTarget a l p w := by
  apply List.map_congr_left
  intro i hi
  exact prev_bit sat (target_in (List.mem_range.mp hi) (by decide))

def Verified (a l : ℕ) (p : Source) (h : History) (b : Ban) (x : Word)
    (j : ℕ) (w : Word) :=
  j<l ∧ Trial p.1 h b.1 b.2 x ∧ Good (file a l p h j) w ∧
    bit w (location a l p (releaseKey j))=false ∧ inspectTarget a l p w=x

def CompleteIndex (a l : ℕ) (p : Source) (h : History) (r : Bank) :=
  ∀ z∈index a l p h r, Verified a l p h z.1 z.2.1 z.2.2.1 z.2.2.2

theorem certifies (shape : Padding.Shape p) (lay : Layout p.1 a l)
    (ready : Ready s d p h r g) : CompleteIndex a l p h r := by
  intro z mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  obtain ⟨lt,trial,sat,bad,pick⟩ := valid_book shape lay ready _ hy
  exact ⟨lt,trial,placed lay ready.legal.1 sat,
    (prev_bit sat.printed (release_in lay lt)).trans bad,(prev_read sat.printed).trans pick⟩

def presented (a l : ℕ) (p : Source) (h : History) (j : ℕ) (x : Word) :=
  complete a l p h j (earlier a l p j x)

theorem furnished (shape : Padding.Shape p) (lay : Layout p.1 a l)
    (go : Ready s d p h r g) {e : Edge} (pair : Full p.1 h e) (ink : Pattern)
    (hj : j<l) :
    ∃ xs : List Word, xs.length=s ∧ xs.Nodup ∧ (xs.map (presented a l p h j)).Nodup ∧
      ∀ x ∈ xs, ((e,ink),x,j,presented a l p h j x) ∈ index a l p h r ∧
        Verified a l p h (e,ink) x j (presented a l p h j x) := by
  obtain ⟨xs,sz,fresh,_,all⟩ := every_word shape lay go pair ink hj
  have mem x hx : ((e,ink),x,j,presented a l p h j x) ∈ index a l p h r :=
    List.mem_map.mpr ⟨_,(all x hx).1,rfl⟩
  have yes x hx := certifies shape lay go _ (mem x hx)
  refine ⟨_,sz,fresh,fresh.map_on ?_,fun x hx => ⟨mem x hx,yes x hx⟩⟩
  intro x hx y hy eq
  have read : inspectTarget a l p (presented a l p h j x)=x := (yes x hx).2.2.2.2
  rw [eq] at read
  exact read.symm.trans (yes y hy).2.2.2.2

#print axioms transmit_code
#print axioms furnished
end SafeFind.Raw
