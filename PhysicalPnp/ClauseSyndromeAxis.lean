import PhysicalPnp.ClauseSyndromeReader
import Mathlib.Combinatorics.Hall.Finite

/-! Exact recovery for syndrome cells whose legal nonzero signals each
toggle a single coordinate. Every active target coordinate needs its own cell. -/
namespace PhysicalPnp.ClauseSyndrome.Axis

open scoped symmDiff

def Aligned (cs : List (Cell r)) := ∀ c∈cs,c.left.card≤1 ∧ c.right.card≤1
def Offers (c : Cell r) (v : Fin r) := v∈c.left ∨ v∈c.right
instance (c : Cell r) (v : Fin r) : Decidable (Offers c v) := inferInstanceAs (Decidable (_ ∨ _))

def Represents (cs : List (Cell r)) (t : Signal r) :=
  ∃ f : ↥t→Fin cs.length, Function.Injective f ∧ ∀v,Offers (cs.get (f v)) v.val

private theorem atom (c : Cell r) (a : Choice) (small : c.left.card≤1 ∧ c.right.card≤1) :
    (c.read a).card≤1 := by cases a <;> simp [Cell.read,small.1,small.2]

private theorem offered (c : Cell r) (a : Choice) (v : Fin r) (h : v∈c.read a) : Offers c v := by
  cases a with
  | off=>simp [Cell.read] at h
  | left=>exact Or.inl h
  | right=>exact Or.inr h

private theorem singleton_of_mem {s : Signal r} {v : Fin r} (small:s.card≤1) (mem:v∈s) : s={v} := by
  ext u
  simp only [Finset.mem_singleton]
  exact ⟨fun h=>(Finset.card_le_one.mp small) _ h _ mem,fun eq=>eq ▸ mem⟩

private theorem place_atom (c : Cell r) (v : Fin r) (yes : Offers c v)
    (small : c.left.card≤1 ∧ c.right.card≤1) : ∃a,c.read a={v} := by
  rcases yes with h|h
  · exact ⟨.left,singleton_of_mem small.1 h⟩
  · exact ⟨.right,singleton_of_mem small.2 h⟩

/-- Odd parity requires an actual occurrence. Selecting one such cell for
each active coordinate is injective because that cell can emit at most one axis. -/
private theorem cover (cs : List (Cell r)) (t : Signal r) (hit : t∈outputs cs) :
    ∃a : Fin cs.length→Choice,∀v∈t,∃i,v∈(cs.get i).read (a i) := by
  induction cs generalizing t with
  | nil=>
    have eq : t=∅ := by simpa [outputs] using hit
    exact ⟨Fin.elim0,by simp [eq]⟩
  | cons c cs ih=>
    obtain ⟨k,rest⟩ := (mem_cons ..).mp hit
    obtain ⟨tail,good⟩ := ih _ rest
    refine ⟨Fin.cons k tail,?_⟩
    intro v hv
    by_cases head : v∈c.read k
    · exact ⟨(0 : Fin (cs.length+1)),by simpa using head⟩
    · obtain ⟨i,yes⟩ := good v (Finset.mem_symmDiff.mpr (Or.inr ⟨hv,head⟩))
      exact ⟨i.succ,by simpa using yes⟩

theorem match_of_output (cs : List (Cell r)) (axes : Aligned cs) (t : Signal r) (hit : t∈outputs cs) :
    Represents cs t := by
  classical
  obtain ⟨a,good⟩ := cover cs t hit
  choose pick has using (fun v : ↥t=>good v.val v.property)
  refine ⟨pick,?_,fun v=>offered _ _ _ (has v)⟩
  intro u v same
  apply Subtype.ext
  have h := atom (cs.get (pick v)) (a (pick v)) (axes _ (List.get_mem ..))
  exact (Finset.card_le_one.mp h) _ (same ▸ has u) _ (has v)

private theorem assemble (cs : List (Cell r)) (t : Signal r) (mark : Fin cs.length→Signal r)
    (legal : ∀i,∃a,(cs.get i).read a=mark i)
    (disjoint : ∀i j,i≠j → Disjoint (mark i) (mark j))
    (exact_ : ∀v,v∈t ↔ ∃i,v∈mark i) : t∈outputs cs := by
  induction cs generalizing t with
  | nil=>
    have none : t=∅ := Finset.eq_empty_of_forall_not_mem (fun v hit=>by
      obtain ⟨i,_⟩ := (exact_ v).mp hit
      exact Fin.elim0 i)
    simp [none,outputs]
  | cons c cs ih=>
    obtain ⟨a,ha⟩ := legal (0 : Fin (cs.length+1))
    apply (mem_cons ..).mpr ⟨a,?_⟩
    rw [show c.read a=mark (0 : Fin (cs.length+1)) from ha]
    apply ih _ (fun i=>mark i.succ) (fun i=>legal i.succ)
      (fun i j h=>disjoint _ _ (fun e=>h (Fin.succ_inj.mp e)))
    intro v
    constructor
    · intro h
      obtain ⟨yes,no⟩|⟨yes,no⟩ := Finset.mem_symmDiff.mp h
      · exact (no ((exact_ v).mpr ⟨(0 : Fin (cs.length+1)),yes⟩)).elim
      · obtain ⟨i,hi⟩ := (exact_ v).mp yes
        exact Fin.cases (fun h=>(no h).elim) (fun j h=>⟨j,h⟩) i hi
    · rintro ⟨i,yes⟩
      refine Finset.mem_symmDiff.mpr (Or.inr ⟨(exact_ v).mpr ⟨_,yes⟩,?_⟩)
      exact fun h=>Finset.disjoint_left.mp (disjoint (0 : Fin (cs.length+1)) i.succ (Fin.succ_ne_zero i).symm) h yes

theorem output_of_match (cs : List (Cell r)) (axes : Aligned cs) (t : Signal r)
    (matching : Represents cs t) : t∈outputs cs := by
  classical
  obtain ⟨pick,inj,allowed⟩ := matching
  let mark (i : Fin cs.length) := if h : ∃v,pick v=i then ({h.choose.val} : Signal r) else ∅
  have marked (i : Fin cs.length) (u : Fin r) : u∈mark i ↔ ∃v : ↥t,pick v=i ∧ v.val=u := by
    by_cases has : ∃v,pick v=i
    · simp only [mark,dif_pos has,Finset.mem_singleton]
      exact ⟨fun eq=>⟨has.choose,has.choose_spec,eq.symm⟩,fun ⟨v,h,e⟩=>
        e ▸ congrArg Subtype.val (inj (h.trans has.choose_spec.symm))⟩
    · simp only [mark,dif_neg has,Finset.not_mem_empty,false_iff]
      exact fun ⟨v,h,_⟩=>has ⟨v,h⟩
  apply assemble cs t mark
  · intro i
    by_cases has : ∃v,pick v=i
    · rw [show mark i={has.choose.val} from dif_pos has]
      have yes := allowed has.choose
      rw [has.choose_spec] at yes
      exact place_atom _ _ yes (axes _ (List.get_mem ..))
    · exact ⟨.off,by simp only [mark,dif_neg has,Cell.read]⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro v x y
    obtain ⟨p,hp,e⟩ := (marked i v).mp x
    obtain ⟨q,hq,d⟩ := (marked j v).mp y
    obtain rfl : p=q := Subtype.ext (e.trans d.symm)
    exact ne (hp.symm.trans hq)
  · intro v
    constructor
    · intro mem
      exact ⟨pick ⟨v,mem⟩,(marked _ _).mpr ⟨⟨v,mem⟩,rfl,rfl⟩⟩
    · rintro ⟨i,yes⟩
      obtain ⟨u,_,rfl⟩ := (marked i v).mp yes
      exact u.property

theorem matching_iff (cs : List (Cell r)) (axes : Aligned cs) (t : Signal r) :
    t∈outputs cs ↔ Represents cs t := ⟨match_of_output cs axes t,output_of_match cs axes t⟩

def neighbors (cs : List (Cell r)) (v : Fin r) := Finset.univ.filter (fun i=>Offers (cs.get i) v)

theorem hall (cs : List (Cell r)) (t : Signal r) :
    Represents cs t ↔ ∀s : Finset ↥t,s.card≤(s.biUnion (fun v=>neighbors cs v.val)).card := by
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  simp [Represents,neighbors]

end PhysicalPnp.ClauseSyndrome.Axis
