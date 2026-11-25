import PhysicalPnp.AnchoredWord
import PhysicalPnp.SpectralRawFormula

/-! A clause forbids a signed run between its first and last occurring
positions. A missing position inside the run admits both bits. Opposite
literals at one address make the forbidden set empty. -/
namespace PhysicalPnp.AnchoredWordCNF

open Std.Sat
open AnchoredWord (Ban Fits Valid)
abbrev Clause (n : ℕ) := CNF.Clause (Fin n)

def lower (c : Clause n) := c.foldr (fun l k=>min l.1.val k) n
def hi (c : Clause n) := c.foldr (fun l k=>max (l.1.val+1) k) 0
def lo (c : Clause n) := min (lower c) (hi c)
def span (c : Clause n) := hi c-lo c

theorem hi_le (c : Clause n) : hi c≤n := by
  induction c with | nil=>exact Nat.zero_le _ | cons l cs ih=>exact max_le l.1.isLt ih

theorem lo_le_hi (c : Clause n) : lo c≤hi c := min_le_right .. 

theorem extent (c : Clause n) (l : Fin n×Bool) (mem : l∈c) : lo c≤l.1.val ∧ l.1.val<hi c := by
  have hl (xs : Clause n) (present : l∈xs) : lower xs≤l.1.val := by
    induction xs with
    | nil=>simp at present
    | cons a xs ih=>
      rcases List.mem_cons.mp present with rfl|rest
      · exact min_le_left .. 
      · exact (min_le_right ..).trans (ih rest)
  have hh (xs : Clause n) (present : l∈xs) : l.1.val<hi xs := by
    induction xs with
    | nil=>simp at present
    | cons a xs ih=>
      rcases List.mem_cons.mp present with rfl|rest
      · exact (le_max_left (l.1.val+1) (hi xs)) 
      · exact Nat.lt_of_lt_of_le (ih rest) (le_max_right ..)
  exact ⟨(min_le_left (lower c) (hi c)).trans (hl c mem),hh c mem⟩

def atPos (c : Clause n) (j : Fin (span c)) : Fin n :=
  ⟨lo c+j.val,by have v:=j.isLt;have h:=lo_le_hi c;have e:=hi_le c;unfold span at v;omega⟩

def positions (c : Clause n) := List.ofFn (atPos c)

theorem mem_positions (c : Clause n) (i : Fin n) :
    i∈positions c ↔ lo c≤ i.val ∧ i.val<hi c := by
  simp only [positions,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    change lo c≤ lo c+j.val ∧ lo c+j.val<hi c
    have h:=lo_le_hi c;have k:=j.isLt;unfold span at k;omega
  · rintro ⟨l,r⟩
    refine ⟨⟨i.val-lo c,by unfold span;omega⟩,Fin.ext ?_⟩
    change lo c+(i.val-lo c)=i.val;omega

inductive Cell where
  | free | fixed (b : Bool) | clash
  deriving DecidableEq, Repr

def Cell.Allows : Cell→Bool→Prop
  | .free,_=>True
  | .fixed b,x=>x=b
  | .clash,_=>False

def cell (c : Clause n) (i : Fin n) : Cell :=
  match c.contains (i,false),c.contains (i,true) with
  | true,true=>.clash | true,false=>.fixed true | false,true=>.fixed false | false,false=>.free

theorem cell_allows (c : Clause n) (i : Fin n) (b : Bool) : (cell c i).Allows b ↔ (i,b)∉c := by
  by_cases h:(i,false)∈c <;> by_cases g:(i,true)∈c <;> cases b <;>
    simp [cell,Cell.Allows,h,g]

theorem cell_free (c : Clause n) (i : Fin n) : cell c i=.free ↔ ¬∃b,(i,b)∈c := by
  by_cases h:(i,false)∈c <;> by_cases g:(i,true)∈c <;> simp [cell,h,g,Bool.exists_bool]

def slots (c : Clause n) := (positions c).map (cell c)

def expand : List Cell→List (List Bool)
  | []=>[[]]
  | .clash::_=>[]
  | .fixed b::cs=>(expand cs).map (b::·)
  | .free::cs=>
    let tail:=expand cs
    tail.map (false::·) ++ tail.map (true::·)

theorem expand_length (cs : List Cell) :
    (expand cs).length=if .clash∈cs then 0 else 2^(cs.count .free) := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>
    cases c <;> by_cases dead:Cell.clash∈cs <;>
      simp [expand,ih,dead,List.count_cons,Nat.pow_succ,Nat.mul_two]

theorem pattern_length (cs : List Cell) (x : List Bool) (h : x∈expand cs) : x.length=cs.length := by
  induction cs generalizing x with
  | nil=>simpa [expand] using congrArg List.length (show x=[] by simpa [expand] using h)
  | cons c cs ih=>
    cases c <;> simp only [expand,List.mem_append,List.mem_map,List.not_mem_nil] at h
    · rcases h with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩ <;> simp [ih _ hr]
    · obtain ⟨r,hr,rfl⟩:=h;simp [ih _ hr]

theorem expand_mem (is : List α) (f : α→Cell) (a : α→Bool) :
    is.map a ∈ expand (is.map f) ↔ ∀i∈is,(f i).Allows (a i) := by
  induction is with
  | nil=>simp [expand]
  | cons i is ih=>
    cases h:f i <;> cases w:a i <;> simp [h,w,expand,Cell.Allows,ih,List.mem_cons,forall_and,and_comm]

theorem segment (c : Clause n) (a : Fin n→Bool) :
    ((List.ofFn a).take (hi c)).drop (lo c)=(positions c).map a := by
  apply List.ext_getElem
  · simp [positions,span,Nat.min_eq_left (hi_le c)]
  · intro i _ _
    simp [positions,atPos]

theorem anchored (c : Clause n) (a : Fin n→Bool) (p : List Bool) (size : p.length=span c) :
    Fits ⟨hi c,p⟩ (List.ofFn a) ↔ p=(positions c).map a := by
  have inside : hi c≤(List.ofFn a).length := by simpa using hi_le c
  have diff : ((List.ofFn a).take (hi c)).length-p.length=lo c := by
    rw [List.length_take,Nat.min_eq_left inside,size,span];have h:=lo_le_hi c;omega
  simp only [Fits,inside,true_and,List.suffix_iff_eq_drop,diff,segment]

def bans (c : Clause n) := (expand (slots c)).map (fun p=>Ban.mk (hi c) p)

theorem bans_hit (c : Clause n) (a : Fin n→Bool) :
    (∃p∈bans c,Fits p (List.ofFn a)) ↔ c.eval a=false := by
  have common (p : List Bool) (h : p∈expand (slots c)) : p.length=span c:=by
    simpa [slots,positions] using pattern_length _ _ h
  have iff_ : (∃p∈bans c,Fits p (List.ofFn a)) ↔ (positions c).map a∈expand (slots c) := by
    constructor
    · rintro ⟨p,hm,fit⟩
      obtain ⟨word,hw,rfl⟩:=List.mem_map.mp hm
      rwa [←(anchored _ _ _ (common _ hw)).mp fit]
    · intro h
      refine ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,(anchored _ _ _ (common _ h)).mpr rfl⟩
  rw [iff_,slots,expand_mem]
  have neg : c.eval a=false ↔ ∀l∈c,a l.1≠l.2:=by simp [CNF.Clause.eval,List.any_eq_false]
  rw [neg]
  simp only [cell_allows]
  constructor
  · intro h l mem eq
    apply h l.1 ((mem_positions ..).mpr (extent c l mem))
    simpa [eq] using mem
  · intro h i _ bad;exact h _ bad rfl

end PhysicalPnp.AnchoredWordCNF
