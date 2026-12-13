import Std

namespace OneShorePrismCopy

-- On the four exact-one endpoints A,B,C,U the doubled BC pair
-- has flags c,d. The edge AU has flag u and singleton q.
theorem forcedBridge (a b c d u x y q : Nat) (hA : a+b+u=1) (hB : a+c+d=1)
    (hC : b+c+d=1) (hU : u+x+y=1) (hQ : u+q≤1) :
    u=1 ∧ a=0 ∧ b=0 ∧ x=0 ∧ y=0 ∧ q=0 ∧ c+d=1 := by omega

-- The same parity argument on an odd set with no singleton inputs,
-- using the sum of all internal pair occupancies.
theorem oddSide (k inside across : Nat)
    (degree : 2*inside + across = 2*k+1) (edge : across≤1) :
    across=1 ∧ inside=k := by omega

-- u,x,y are the pair flags incident at U. The last six fields
-- supply the two exact-one singleton sinks S,D.
structure Fill where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  u : Nat
  x : Nat
  y : Nat
  q : Nat
  sa : Nat
  sc : Nat
  sd : Nat
  db : Nat
  dx : Nat
  dy : Nat

def Valid (f : Fill) : Prop :=
  f.a+f.b+f.u=1 ∧ f.a+f.c+f.d=1 ∧ f.b+f.c+f.d=1 ∧ f.u+f.x+f.y=1 ∧
  f.u+f.q≤1 ∧ f.a+f.sa≤1 ∧ f.c+f.sc≤1 ∧ f.d+f.sd≤1 ∧
  f.b+f.db≤1 ∧ f.x+f.dx≤1 ∧ f.y+f.dy≤1 ∧
  f.sa+f.sc+f.sd=1 ∧ f.db+f.dx+f.dy=1

abbrev Code := Fin 2 × Fin 2 × Fin 3

def fill (k : Code) : Fill :=
  let c := k.1.val
  let sa := k.2.1.val
  let j := k.2.2.val
  ⟨0,0,c,1-c,1,0,0,0,sa,1-c-sa,c-sa,1-j,j%2,j/2⟩

theorem sound (k : Code) :
    Valid (fill k) ∧ (fill k).x=0 ∧ (fill k).y=0 ∧ (fill k).q=0 := by
  rcases k with ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩
  unfold Valid fill
  dsimp
  omega

def read (f : Fill) := (f.c,f.sa,f.dx + 2*f.dy)

theorem unique (p q : Code) (h : fill p = fill q) : p=q := by
  rcases p with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  rcases q with ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩
  have eq := congrArg read h
  simp [read,fill] at eq
  simp only [Prod.mk.injEq,Fin.mk.injEq]
  omega

theorem complete (f : Fill) (h : Valid f) : ∃ k : Code, fill k = f := by
  rcases f with ⟨a,b,c,d,u,x,y,q,sa,sc,sd,db,dx,dy⟩
  simp only [Valid] at h
  obtain ⟨ha,hb,hc,hu,hq,hsa,hsc,hsd,hdb,hdx,hdy,hs,ht⟩ := h
  have fix := forcedBridge a b c d u x y q ha hb hc hu hq
  refine ⟨(⟨c, by omega⟩,⟨sa, by omega⟩,⟨dx+2*dy, by omega⟩), ?_⟩
  simp only [fill,Fill.mk.injEq,true_and]
  omega

#print axioms forcedBridge
#print axioms oddSide
#print axioms sound
#print axioms unique
#print axioms complete

end OneShorePrismCopy
