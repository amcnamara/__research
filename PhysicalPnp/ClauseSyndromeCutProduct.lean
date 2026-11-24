import PhysicalPnp.ClauseSyndromeCutOrder

/-! A query to a product of disjoint switch scopes can be answered directly
from the public records. This includes the original midpoint of the
two-round layout whose explicit table has exactly three-to-the-m rows. -/
namespace PhysicalPnp.ClauseSyndrome.Cut.Product

open scoped symmDiff

def Separate (cs : List (Cell r)) := cs.Pairwise fun a b=>Disjoint (scope a) (scope b)

def target (bits : Fin r→Bool) : Signal r := Finset.univ.filter (fun i=>bits i=true)
def localBits (c : Cell r) (bits : Fin r→Bool) := (scope c).filter (fun i=>bits i=true)

theorem local_eq (c : Cell r) (bits : Fin r→Bool) : localBits c bits=scope c∩target bits := by
  ext i; simp [localBits,target]

def offer (c : Cell r) (s : Signal r) : Option Choice :=
  if s=∅ then some .off else if s=c.left then some .left else if s=c.right then some .right else none

private theorem from_offer (c : Cell r) (s : Signal r) (a : Choice) (h : offer c s=some a) :
    c.read a=s := by
  unfold offer at h
  split at h
  · cases h; exact Eq.symm ‹_›
  · split at h
    · cases h; exact Eq.symm ‹_›
    · split at h
      · cases h; exact Eq.symm ‹_›
      · cases h

private theorem offered (c : Cell r) (a : Choice) : (offer c (c.read a)).isSome=true := by
  cases a <;> unfold offer <;> split_ifs <;> first | rfl | simp_all [Cell.read]

structure Answer where
  tape : Option (List Choice)
  tests : ℕ
  probes : ℕ

/-- Each local test filters exactly the junctions addressed by the switch.
The callback can read an indexed Boolean array. -/
def visit (bits : Fin r→Bool) : List (Cell r)→Answer
  | []=>⟨some [],0,0⟩
  | c::cs=>
    match offer c (localBits c bits) with
    | none=>⟨none,1,(scope c).card⟩
    | some a=>
      let tail:=visit bits cs
      ⟨tail.tape.map (a::·),tail.tests+1,tail.probes+(scope c).card⟩

private theorem disjoint_tail (c : Cell r) (cs : List (Cell r))
    (sep : ∀d∈cs,Disjoint (scope c) (scope d)) : Disjoint (scope c) (support cs) := by
  induction cs with
  | nil=>simp [support]
  | cons d ds ih=>
    exact Finset.disjoint_union_right.mpr ⟨sep d List.mem_cons_self,ih (fun e m=>sep e (List.mem_cons_of_mem _ m))⟩

private theorem join_parts (a b s : Signal r) (sep : Disjoint a b) :
    (a∩s) ∆ (b∩s)=(a∪b)∩s := by
  ext i
  have dis : i∈a → i∉b := fun h=>Finset.disjoint_left.mp sep h
  simp only [Finset.mem_symmDiff,Finset.mem_inter,Finset.mem_union]
  tauto

private theorem forced (c : Cell r) (cs : List (Cell r)) (t : Signal r) (k : Choice)
    (sep : Disjoint (scope c) (support cs)) (hit : c.read k ∆ ((scope c∪support cs)∩t)∈outputs cs) :
    c.read k=scope c∩t := by
  have tail:=output_subset cs _ hit
  have limited:=read_subset c k
  ext i
  have dis : i∈scope c → i∉support cs := fun h=>Finset.disjoint_left.mp sep h
  have hi:=@tail i
  have sub:=@limited i
  simp only [Finset.mem_symmDiff,Finset.mem_inter,Finset.mem_union] at hi ⊢
  tauto

theorem sound (bits : Fin r→Bool) (cs : List (Cell r)) (sep : Separate cs) (ks : List Choice)
    (yes : (visit bits cs).tape=some ks) : reading cs ks=some (support cs∩target bits) := by
  induction cs generalizing ks with
  | nil=>simpa [visit,support] using congrArg (reading ([] : List (Cell r))) (Option.some.inj yes).symm
  | cons c cs ih=>
    obtain ⟨away,rest⟩:=List.pairwise_cons.mp sep
    cases choice : offer c (localBits c bits) with
    | none=>simp [visit,choice] at yes
    | some a=>
      obtain ⟨as,next,rfl⟩:=Option.map_eq_some_iff.mp (by simpa only [visit,choice] using yes)
      have here: c.read a=scope c∩target bits := (from_offer _ _ _ choice).trans (local_eq ..)
      rw [reading,ih rest _ next]
      change some (c.read a ∆ (support cs∩target bits))=some ((scope c∪support cs)∩target bits)
      rw [here,join_parts _ _ _ (disjoint_tail _ _ away)]

theorem complete (bits : Fin r→Bool) (cs : List (Cell r)) (sep : Separate cs) :
    (visit bits cs).tape.isSome=true ↔ support cs∩target bits∈outputs cs := by
  constructor
  · intro yes
    obtain ⟨ks,ok⟩:=Option.isSome_iff_exists.mp yes
    exact (reachable ..).mpr ⟨ks,sound bits cs sep ks ok⟩
  · induction cs with
    | nil=>simp [visit]
    | cons c cs ih=>
      obtain ⟨away,rest⟩:=List.pairwise_cons.mp sep
      have dis:=disjoint_tail _ _ away
      let t:=target bits
      intro yes
      obtain ⟨a,hit⟩:=(mem_cons ..).mp yes
      have equal:=forced c cs t a dis hit
      have shape:=join_parts (scope c) (support cs) t dis
      change c.read a ∆ ((scope c∪support cs)∩t)∈outputs cs at hit
      rw [equal,←shape] at hit
      have next:=ih rest (by simpa using hit)
      have has:=(offered c a)
      rw [equal,←local_eq] at has
      obtain ⟨b,choice⟩:=Option.isSome_iff_exists.mp has
      obtain ⟨ks,ok⟩:=Option.isSome_iff_exists.mp next
      simp [visit,choice,ok]

theorem price (bits : Fin r→Bool) (cs : List (Cell r)) (s : ℕ) (small : ∀c∈cs,(scope c).card≤s) :
    (visit bits cs).tests≤cs.length ∧ (visit bits cs).probes≤s*cs.length := by
  induction cs with
  | nil=>simp [visit]
  | cons c cs ih=>
    have one:=small c List.mem_cons_self
    have tail:=ih (fun e m=>small e (List.mem_cons_of_mem _ m))
    cases h : offer c (localBits c bits) <;> simp only [visit,h,List.length_cons,Nat.mul_succ] <;> omega

end PhysicalPnp.ClauseSyndrome.Cut.Product
