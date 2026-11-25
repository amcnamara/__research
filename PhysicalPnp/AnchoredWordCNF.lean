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

/-- A tautology costs no rules, independently of the number of holes. -/
def ScopeCovered (h : ℕ) (c : Clause n) : Prop := .clash∈slots c ∨ (slots c).count .free≤h

def clause (h : ℕ) (c : Clause n) : Option (List Ban) :=
  let ds:=slots c
  if .clash∈ds then some []
  else if ds.count .free≤h then some ((expand ds).map (Ban.mk (hi c))) else none

theorem clause_complete (h : ℕ) (c : Clause n) : (clause h c).isSome=true ↔ ScopeCovered h c := by
  by_cases dead:Cell.clash∈slots c <;> by_cases few:(slots c).count .free≤h <;> simp [clause,ScopeCovered,dead,few]

theorem clause_eq (h : ℕ) (c : Clause n) (rs : List Ban) (ok : clause h c=some rs) : rs=bans c := by
  by_cases dead:Cell.clash∈slots c
  · have non : expand (slots c)=[]:=List.eq_nil_of_length_eq_zero (by simp [expand_length,dead])
    simpa [clause,dead,bans,non] using ok.symm
  · by_cases few:(slots c).count .free≤h <;> simp [clause,dead,few,bans] at ok ⊢
    exact ok.symm

theorem clause_count (h : ℕ) (c : Clause n) (rs : List Ban) (ok : clause h c=some rs) : rs.length≤2^h := by
  have cov:=(clause_complete h c).mp (by simp [ok])
  rw [clause_eq _ _ _ ok,bans,List.length_map,expand_length]
  rcases cov with dead|few
  · simp [dead]
  · split <;> first | exact Nat.zero_le _ | exact Nat.pow_le_pow_right (by decide) few

/-- A permutation maps each position in the word to its original variable. -/
def word (order : Equiv.Perm (Fin n)) (a : Fin n→Bool) := List.ofFn (a ∘ order)

def collect (h : ℕ) : CNF (Fin n)→Option (List Ban)
  | []=>some []
  | c::cs=>do return (←clause h c)++(←collect h cs)

def compile (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) := collect h (F.relabel order.symm)

def Covered (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) :=
  ∀c∈F,ScopeCovered h (c.relabel order.symm)

theorem collect_complete (h : ℕ) (F : CNF (Fin n)) : (collect h F).isSome=true ↔ ∀c∈F,ScopeCovered h c := by
  induction F with
  | nil=>simp [collect]
  | cons c cs ih=>
    cases p:clause h c <;> cases q:collect h cs <;>
      simp [collect,p,q,List.mem_cons,forall_and,←clause_complete] at ih ⊢ <;> simp_all

theorem compile_isSome_iff (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) :
    (compile h order F).isSome=true ↔ Covered h order F := by
  simp [compile,collect_complete,Covered,CNF.relabel]

theorem collect_exact (h : ℕ) (F : CNF (Fin n)) (rs : List Ban) (hit : collect h F=some rs) (a : Fin n→Bool) :
    Valid rs (List.ofFn a) ↔ F.eval a=true := by
  induction F generalizing rs with
  | nil=>obtain rfl:=Option.some.inj hit;simp [Valid,CNF.eval]
  | cons c cs ih=>
    cases p:clause h c with
    | none=>simp [collect,p] at hit
    | some first=>
      cases q:collect h cs with
      | none=>simp [collect,p,q] at hit
      | some rest=>
        obtain rfl : first++rest=rs:=by simpa [collect,p,q] using hit
        rw [clause_eq _ _ _ p]
        have single : Valid (bans c) (List.ofFn a) ↔ c.eval a=true:=by
          simpa [Valid] using not_congr (bans_hit c a)
        change (∀r∈_++_,¬Fits r (List.ofFn a)) ↔ (c.eval a && CNF.eval a cs)=true
        simp only [List.mem_append,or_imp,forall_and,Bool.and_eq_true]
        change (Valid (bans c) (List.ofFn a) ∧ Valid rest (List.ofFn a)) ↔ _
        rw [single,ih _ q]

theorem compile_exact (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) (rules : List Ban)
    (compiled : compile h order F=some rules) (a : Fin n→Bool) :
    Valid rules (word order a) ↔ F.eval a=true := by
  rw [word,collect_exact h _ _ compiled,CNF.eval_relabel]
  simp [Function.comp_assoc,Function.comp_def]

theorem collect_count (h : ℕ) (F : CNF (Fin n)) (rs : List Ban) (ok : collect h F=some rs) :
    rs.length≤F.length*2^h := by
  induction F generalizing rs with
  | nil=>obtain rfl:=Option.some.inj ok;simp
  | cons c cs ih=>
    cases p:clause h c with
    | none=>simp [collect,p] at ok
    | some first=>
      cases q:collect h cs with
      | none=>simp [collect,p,q] at ok
      | some rest=>
        obtain rfl : first++rest=rs:=by simpa [collect,p,q] using ok
        have cap:=clause_count _ _ _ p
        have tail:=ih _ q
        simp only [List.length_append,List.length_cons,Nat.succ_mul];omega

theorem compile_count (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) (rs : List Ban)
    (ok : compile h order F=some rs) : rs.length≤F.length*2^h := by
  simpa [CNF.relabel] using collect_count h (F.relabel order.symm) rs ok

theorem interval_cover (c : Clause n) (start stop : ℕ) (bound : stop≤n)
    (scope : ∀i : Fin n,(∃b,(i,b)∈c) ↔ start≤ i.val ∧ i.val<stop) : ScopeCovered 0 c := by
  right
  by_cases empty:c=[]
  · subst c;simp [slots,positions,span,lo,lower,hi]
  obtain ⟨l,mem⟩:=List.exists_mem_of_ne_nil _ empty
  have s:=((scope l.1).mp ⟨l.2,mem⟩).1
  have size:=s.trans (((scope l.1).mp ⟨l.2,mem⟩).2.le.trans bound)
  have minimum (xs : Clause n) (sub : ∀l∈xs,l∈c) : start≤lower xs:=by
    induction xs with
    | nil=>change start≤n;omega
    | cons v vs ih=>exact le_min ((scope v.1).mp ⟨v.2,sub _ (by simp)⟩).1 (ih (fun u hu=>sub u (by simp [hu])))
  have maximum (xs : Clause n) (sub : ∀l∈xs,l∈c) : hi xs≤stop:=by
    induction xs with
    | nil=>exact Nat.zero_le _
    | cons v vs ih=>exact max_le ((scope v.1).mp ⟨v.2,sub _ (by simp)⟩).2 (ih (fun u hu=>sub u (by simp [hu])))
  have front : start≤ lo c:=le_min (minimum c (fun _ h=>h)) (s.trans (extent c l mem).2.le)
  have back:=maximum c (fun _ h=>h)
  have no : Cell.free∉slots c := by
    intro bad;obtain ⟨i,hm,hf⟩:=List.mem_map.mp bad
    obtain ⟨a,b⟩:=(mem_positions _ _).mp hm
    exact (cell_free c i).mp hf ((scope i).mpr ⟨front.trans a,b.trans_le back⟩)
  exact (List.count_eq_zero.mpr no).le

end PhysicalPnp.AnchoredWordCNF
