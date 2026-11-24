import PhysicalPnp.LocalReferenceSpin
import PhysicalPnp.SpectralRawFormula

/-! An occurrence-by-occurrence placement of binary nonlinear tests. A
prefix OR is enforced by two forbidden true/true pairs on four private
ports whose values are set by ordinary parity equations. Schaefer's
Theorem 2.1 classifies unrestricted finite Boolean constraint languages;
the placement and unique extension statements here specify the incidence
structure and multiplicity of this reduction.
[Thomas J. Schaefer, STOC 1978](https://doi.org/10.1145/800133.804350) -/
namespace PhysicalPnp.ClauseMatchedPairs

open Std.Sat
open LocalReferenceSpin (Formula ClauseId Occ Acc literal allOccurrences literalCount)

abbrev Equation (V : Type*) := List V × Bool

/-- The XOR of an empty support is false. Signs are stored as right-hand sides. -/
def parity (x : V→Bool) (xs : List V) := xs.foldr (fun i q=>x i ^^ q) false

def obey (e : Equation V) (x : V→Bool) := parity x e.1=e.2
def safe (a b : Bool) := (a && b)=false

structure Board (V : Type*) where
  equations : List (Equation V)
  sensors : List (V × V)

def Board.Accepts (B : Board V) (x : V→Bool) :=
  (∀e∈B.equations,obey e x) ∧ ∀p∈B.sensors,safe (x p.1) (x p.2)

def Board.check (B : Board V) (x : V→Bool) :=
  B.equations.all (fun e=>parity x e.1==e.2) && B.sensors.all (fun p=>!(x p.1 && x p.2))

theorem Board.check_iff (B : Board V) (x : V→Bool) : B.check x=true ↔ B.Accepts x := by
  simp only [Board.check,Board.Accepts,obey,safe,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']

abbrev Sensor (F : Formula n) := Occ F × Bool
abbrev Site (F : Formula n) := Fin n ⊕ (Acc F ⊕ (Sensor F × Bool))

def data (F : Formula n) (i : Fin n) : Site F := .inl i
def acc (F : Formula n) (c : ClauseId F) (j : Fin (F[c].length+1)) : Site F := .inr (.inl ⟨c,j⟩)
def port (F : Formula n) (s : Sensor F) (side : Bool) : Site F := .inr (.inr (s,side))
def pair (F : Formula n) (s : Sensor F) := (port F s false,port F s true)

/-- Equality of two physical sensor addresses determines the occurrence,
the selected pair, and its endpoint. -/
theorem disjoint (F : Formula n) : Function.Injective (fun u : Sensor F × Bool=>port F u.1 u.2) :=
  fun _ _ h=>Sum.inr.inj (Sum.inr.inj h)

def start (F : Formula n) (c : ClauseId F) : Site F := acc F c 0
def finish (F : Formula n) (c : ClauseId F) : Site F := acc F c (Fin.last _)
def prev (F : Formula n) (g : Occ F) : Site F := acc F g.1 g.2.castSucc
def next (F : Formula n) (g : Occ F) : Site F := acc F g.1 g.2.succ

def pins (F : Formula n) (c : ClauseId F) : List (Equation (Site F)) :=
  [([start F c],false),([finish F c],true)]

/-- Four sparse XOR rows. For literal truth l, the ports carry respectively
a, !z, !a, and z XOR l. In the last row a negative literal changes the RHS. -/
def links (F : Formula n) (g : Occ F) : List (Equation (Site F)) :=
  [([port F (g,false) false,prev F g],false),
   ([port F (g,false) true,next F g],true),
   ([port F (g,true) false,prev F g],true),
   ([port F (g,true) true,next F g,data F (literal F g).1],!(literal F g).2)]

def compile (F : Formula n) : Board (Site F) where
  equations := (List.finRange F.length).flatMap (pins F) ++ (allOccurrences F).flatMap (links F)
  sensors := (allOccurrences F).flatMap (fun g=>[pair F (g,false),pair F (g,true)])

def tapValue (a l z : Bool) : Bool→Bool→Bool
  | false,false => a
  | false,true => !z
  | true,false => !a
  | true,true => z ^^ l

def project (F : Formula n) (y : Site F→Bool) (i : Fin n) := y (data F i)
def litValue (F : Formula n) (x : Fin n→Bool) (g : Occ F) := x (literal F g).1==(literal F g).2

private theorem xor_copy (u v : Bool) : (u ^^ v)=false ↔ u=v := by
  cases u <;> cases v <;> decide
private theorem xor_flip (u v : Bool) : (u ^^ v)=true ↔ u=(!v) := by
  cases u <;> cases v <;> decide

private theorem xor_literal (u z x s : Bool) : (u ^^ (z ^^ x))=(!s) ↔ u=(z ^^ (x==s)) := by
  cases u <;> cases z <;> cases x <;> cases s <;> decide

private theorem bool_forall {P : Bool→Prop} : (∀b,P b) ↔ P false ∧ P true :=
  ⟨fun h=>⟨h false,h true⟩,fun h b=>by cases b; exact h.1; exact h.2⟩

theorem links_iff (F : Formula n) (g : Occ F) (y : Site F→Bool) :
    (∀e∈links F g,obey e y) ↔ ∀k d,y (port F (g,k) d)=
      tapValue (y (prev F g)) (litValue F (project F y) g) (y (next F g)) k d := by
  simp only [links,obey,parity,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    and_true,List.foldr_cons,List.foldr_nil,Bool.xor_false,xor_copy,xor_flip,xor_literal,
    litValue,project,bool_forall,tapValue,and_assoc]

theorem gate (a l z : Bool) : (∀k,safe (tapValue a l z k false) (tapValue a l z k true)) ↔ z=(a||l) := by
  rw [bool_forall]; unfold safe
  cases a <;> cases l <;> cases z <;> decide

structure Signals (F : Formula n) (y : Site F→Bool) : Prop where
  beginRow : ∀c,y (start F c)=false
  endRow : ∀c,y (finish F c)=true
  wired : ∀g k d,y (port F (g,k) d)=
    tapValue (y (prev F g)) (litValue F (project F y) g) (y (next F g)) k d
  step : ∀g,y (next F g)=(y (prev F g) || litValue F (project F y) g)

theorem mem_occurrence (F : Formula n) (g : Occ F) : g∈allOccurrences F := by
  obtain ⟨c,j⟩:=g; simp [allOccurrences]

theorem signals_iff (F : Formula n) (y : Site F→Bool) : (compile F).Accepts y ↔ Signals F y := by
  have pinsSpec (c : ClauseId F) :
      (∀e∈pins F c,obey e y) ↔ y (start F c)=false ∧ y (finish F c)=true := by
    simp [pins,obey,parity,List.forall_mem_cons]
  unfold Board.Accepts compile
  simp only [List.forall_mem_append,List.forall_mem_flatMap,List.mem_finRange,true_implies,mem_occurrence,
    true_implies,pinsSpec,links_iff,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true,pair]
  constructor
  · rintro ⟨⟨ends,wired⟩,checks⟩
    refine ⟨fun c=>(ends c).1,fun c=>(ends c).2,wired,?_⟩
    intro g
    apply (gate ..).mp; intro k
    rw [←wired g k false,←wired g k true]
    cases k; exact (checks g).1; exact (checks g).2.1
  · intro h
    refine ⟨⟨fun c=>⟨h.beginRow c,h.endRow c⟩,h.wired⟩,?_⟩
    intro g
    have ok:=(gate ..).mpr (h.step g)
    refine ⟨?_,?_,fun _=>trivial⟩ <;> simp only [h.wired] <;> apply ok

end PhysicalPnp.ClauseMatchedPairs
