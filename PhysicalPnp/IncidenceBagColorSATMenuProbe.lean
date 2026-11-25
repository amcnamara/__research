import PhysicalPnp.IncidenceBagColorSATWriter
import PhysicalPnp.IncidenceBagColorSATWitness
import PhysicalPnp.IncidenceBagColorLists

/-! The signed unit on a variable fixes its literal colors. The immediately
following two-literal tautology also exposes that variable in the neutral
color class, at the left helper of its final triangle. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu

open Std.Sat

def unit (i : α) (b : Bool) : CNF.Clause α := [(i,b)]
def taut (i : α) : CNF.Clause α := [(i,true),(i,false)]

def groups (is_ : List α) (s : α→Bool) : CNF α :=
  is_.flatMap (fun i=>[unit i (s i),taut i])

def source (s : Bits k) : CNF (Fin k) := groups (List.finRange k) s

theorem eval_iff (s a : Bits k) : (source s).eval a=true ↔ a=s := by
  constructor
  · intro yes
    funext i
    have h : unit i (s i)∈source s:=List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩
    simpa [unit,CNF.Clause.eval] using List.all_eq_true.mp yes _ h
  · intro equal
    subst a
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,_,hin⟩:=List.mem_flatMap.mp hc
    rcases (show c=unit i (s i) ∨ c=taut i from by simpa using hin) with rfl|rfl
    · simp [unit,CNF.Clause.eval]
    · cases eq:s i <;> simp [taut,CNF.Clause.eval,eq]

theorem two_sites (s : Bits k) : ∀c∈source s,c.length≤2 := by
  intro c hc
  obtain ⟨i,_,hin⟩:=List.mem_flatMap.mp hc
  rcases (show c=unit i (s i) ∨ c=taut i from by simpa using hin) with rfl|rfl <;> simp [unit,taut]

private theorem truth : ∀(b : Bool) (mid u v l r : Palette),mid≠2→
    Fits 0 (bitColor b) mid u v→Fits mid (bitColor (!b)) 1 l r→l=(if b then 0 else 2) := by
  unfold Fits
  decide +kernel

theorem neutral_probe (i : Fin k) (a : Bits k) (h : Local 2→Palette)
    (ok : Proper (rowLinks (taut i)) (Sum.elim (commonColor a) h)) :
    h (.inr (1,0))=(if a i then 0 else 2) := by
  obtain ⟨start,finish,wall,steps⟩:=(row_spec (taut i) _).mp ok
  have onlyFalse : ∀x : Palette,x≠1→x≠2→x=0:=by decide
  have onlyTrue : ∀x : Palette,x≠0→x≠2→x=1:=by decide
  have origin : h (.inl 0)=0:=onlyFalse _ start (wall 0)
  have end_ : h (.inl 2)=1:=onlyTrue _ finish (wall 2)
  have first : Fits (h (.inl 0)) (bitColor (a i)) (h (.inl 1))
      (h (.inr (0,0))) (h (.inr (0,1))) := by
    simpa [taut,carry,aux,commonColor,literal,bitSlot] using steps (0 : Fin 2)
  have last : Fits (h (.inl 1)) (bitColor (!(a i))) (h (.inl 2))
      (h (.inr (1,0))) (h (.inr (1,1))) := by
    simpa [taut,carry,aux,commonColor,literal,bitSlot] using steps (1 : Fin 2)
  rw [origin] at first
  rw [end_] at last
  exact truth _ _ _ _ _ _ (wall 1) first last

theorem group_sizes (is_ : List α) (s : α→Bool) :
    (groups is_ s).length=2*is_.length ∧ occurrences (groups is_ s)=3*is_.length := by
  induction is_ with
  | nil=>exact ⟨rfl,rfl⟩
  | cons i is_ ih=>
    change (groups is_ s).length+1+1=2*(is_.length+1) ∧
      1+(2+occurrences (groups is_ s))=3*(is_.length+1)
    omega

theorem source_sizes (s : Bits k) :
    (compile (source s)).sites=3+13*k ∧ (compile (source s)).edges.length=3+27*k := by
  obtain ⟨m,l⟩:=group_sizes (List.finRange k) s
  simp only [List.length_finRange] at m l
  obtain ⟨v,e⟩:=sizes (source s)
  change (source s).length=_ at m
  change occurrences (source s)=_ at l
  omega

/-- A membership rule for a numerically labeled graph can be a finite
set, an array or an arbitrary Boolean function on labels. -/
def sites (H : ℕ→Bool) (n : ℕ) : Third.Sites n := Finset.univ.filter (fun i=>H i.val)

@[simp] theorem mem_sites (H : ℕ→Bool) (i : Fin n) : i∈sites H n ↔ H i.val=true := by simp [sites]

/-- Any proposed third class which passes the actual test on all vertices
is exactly the neutral class of an ordinary proper coloring before palette
normalization. -/
theorem color_of_valid (B : Board) (H : ℕ→Bool)
    (ok : Third.Valid B.edges Finset.univ (sites H B.sites)) :
    ∃g : Fin B.sites→Palette,Proper B.edges g ∧ ∀i,(g i=2 ↔ H i.val=true) := by
  let S:=sites H B.sites
  obtain ⟨_,free,paint,rest⟩:=ok
  let c (i : Fin B.sites) : Palette := if i∈S then 2 else bitColor (paint i)
  have little (b : Bool) : bitColor b≠2:=by cases b <;> decide
  have inj : Function.Injective bitColor:=by intro a b; cases a <;> cases b <;> decide
  refine ⟨c,?_,?_⟩
  · intro e he
    by_cases l:e.1∈S <;> by_cases r:e.2∈S
    · exact (free e he l r).elim
    · simpa only [c,if_pos l,if_neg r] using (little (paint e.2)).symm
    · simpa only [c,if_neg l,if_pos r] using little (paint e.1)
    · have diff:=rest e he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,l⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,r⟩)
      exact fun equal=>diff (inj (by simpa only [c,if_neg l,if_neg r] using equal))
  · intro i
    by_cases y:i∈S
    · simp [c,y,(mem_sites ..).mp y]
    · simp [c,y,little,show H i.val≠true from fun h=>y ((mem_sites ..).mpr h)]

end PhysicalPnp.IncidenceBag.Color.SAT.Menu
