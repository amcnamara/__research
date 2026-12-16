import SafeFindRawPrice

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

abbrev Token := ℕ × ℕ × ℕ × ℕ × ℕ
def token (s : Spec) : Token :=
  (s.1.val,s.2.1.val,s.2.2.1.val,s.2.2.2.1.val,(s.2.2.2.2.map Fin.val).getD 3)
def numSpin (x : ℕ) (e : Strands) :=
  if x==0 then e else if x==1 then rot e else rot (rot e)
def first (a j d : ℕ) := numSpin d (triple (108*j+a))
def second (a j : ℕ) (b : Bool) (d : ℕ) :=
  numSpin (rem (d+2) 3) (odd b (triple (108*j+a+9)))
def schema (n k i : ℕ) (t : Token) :=
  let u := back n 1 i
  let j := back n k i
  panel (108*i) (first 0 u t.1) (second 54 (swap j) (flip j) t.2.2.2.1) ++
  panel (108*i+54) (first 54 u t.2.1) (second 0 i false t.2.2.1)
def marks (i : ℕ) (t : Token) :=
  let z := t.2.2.2.2
  if z==3 then [] else [Strip.up (108*i+54+9+3*rem (z+2) 3)]

def packet (k : ℕ) (l : List Token) : Source :=
  let n := 108*l.length
  let a := (List.range l.length).flatMap (fun i => schema l.length k i (entry l i))
  let b := (List.range l.length).flatMap (fun i => marks i (entry l i))
  (n+2*b.length,a++force n b)

theorem numSpin_ok (x : F) (e : Strands) : numSpin x.val e=spin x e := by
  rcases (show ∀ i : F, i=0 ∨ i=1 ∨ i=2 by decide) x with rfl|rfl|rfl <;> rfl

theorem plus_two : ∀ x : F, rem (x.val+2) 3=(x+2).val := by decide

theorem schema_ok (n k i : ℕ) (s : Spec) : schema n k i (token s)=couple n k i s := by
  simp only [schema,token,couple,first,second,stem,twig,plus_two,numSpin_ok]

theorem marks_ok (i : ℕ) (s : Spec) : marks i (token s)=pins i s := by
  rcases s with ⟨p,q,r,t,u⟩
  cases u with
  | none => rfl
  | some b =>
    rcases (show ∀ j : F, j=0 ∨ j=1 ∨ j=2 by decide) b with rfl|rfl|rfl <;> rfl

theorem packet_ok (a l : ℕ) (p : Source) :
    packet (period a l p) ((plans a l p).map token)=base a l p := by
  let s := plans a l p
  have h (k) : (List.range s.length).flatMap (fun i =>
      schema s.length k i (entry (s.map token) i)) = shell k s := by
    apply List.flatMap_congr
    intro i hi
    rw [entry_map _ (List.mem_range.mp hi),schema_ok]
  have j : (List.range s.length).flatMap (fun i => marks i (entry (s.map token) i))=pegs s := by
    apply List.flatMap_congr
    intro i hi
    rw [entry_map _ (List.mem_range.mp hi),marks_ok]
  change packet _ (s.map token)=_
  simp only [packet,List.length_map,h,j]
  rfl

theorem numSpin.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Strands}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => numSpin (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Strands => numSpin p.1 p.2) := by
    unfold numSpin
    find_prog
  exact via2 numSpin localCode hx1 hx2

theorem first.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => first (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ => first p.1 p.2.1 p.2.2) := by
    unfold first
    find_prog
  exact via3 first localCode hx1 hx2 hx3

theorem second.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Bool} {x4 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => second (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Bool × ℕ => second p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold second
    find_prog
  exact via4 second localCode hx1 hx2 hx3 hx4

theorem schema.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Token}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => schema (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ × Token => schema p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold schema
    find_prog
  exact via4 schema localCode hx1 hx2 hx3 hx4

theorem marks.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Token}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => marks (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Token => marks p.1 p.2) := by
    unfold marks
    find_prog
  exact via2 marks localCode hx1 hx2

theorem packet.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → List Token}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => packet (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × List Token => packet p.1 p.2) := by
    unfold packet
    find_prog
  exact via2 packet localCode hx1 hx2


#print axioms packet_ok
#print axioms packet.program
end SafeFind.Raw
