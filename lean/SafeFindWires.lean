import SafeFindOutputs

/-! The second contact at the upper site either has a specified colour
or is left free. A line of upper outputs comes back as lower inputs
one band later, with the two programmed shifts at the splitter. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

abbrev Spec := F × F × F × F × Option F
abbrev Lineup := List Spec
abbrev Levels := List F

def Fits (a : Spec) (v : F) := ∀ b, a.2.2.2.2=some b → v=b
def unpack (s : Spec) (p q : F) : Column :=
  (s.1,s.2.1,s.2.2.1,p+s.2.2.2.1,q)

inductive Linked : Lineup → Levels → Levels → List Column → Prop where
  | nil : Linked [] [] [] []
  | cons {s : Spec} {p q : F} {ss : Lineup} {u v : Levels} {l : List Column} :
      Fits s q → Linked ss u v l → Linked (s::ss) (p::u) (q::v) (unpack s p q::l)

abbrev Palette (s : Lineup) (q : Levels) := List.Forall₂ Fits s q

variable {s r : Lineup} {p q u v : Levels} {c d : List Column}

theorem Linked.length (h : Linked s p q c) :
    p.length=s.length ∧ q.length=s.length ∧ c.length=s.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem Linked.palette (h : Linked s p q c) : Palette s q := by
  induction h with
  | nil => exact .nil
  | cons ok _ ih => exact .cons ok ih

theorem Linked.append (h : Linked s p q c) (g : Linked r u v d) :
    Linked (s++r) (p++u) (q++v) (c++d) := by
  induction h with
  | nil => exact g
  | cons ok _ ih => exact .cons ok ih

theorem Linked.unique (h : Linked s p q c) (g : Linked s p q d) : c=d := by
  induction h generalizing d with
  | nil => cases g; rfl
  | cons ok _ ih => cases g with | cons _ g => rw [ih g]

theorem Linked.split (h : Linked (s++r) p q c) :
    ∃ p₁ p₂ q₁ q₂ c₁ c₂,
    p=p₁++p₂ ∧ q=q₁++q₂ ∧ c=c₁++c₂ ∧ Linked s p₁ q₁ c₁ ∧ Linked r p₂ q₂ c₂ := by
  induction s generalizing p q c with
  | nil => exact ⟨[],_,[],_,[],_,rfl,rfl,rfl,.nil,h⟩
  | cons a s ih =>
    cases h with
    | cons fits h =>
      obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl,one,two⟩ := ih h
      exact ⟨_::_,_,_::_,_,_::_,_,rfl,rfl,rfl,.cons fits one,two⟩

theorem Palette.split (h : Palette (s++r) q) :
    ∃ u v, q=u++v ∧ Palette s u ∧ Palette r v := by
  induction s generalizing q with
  | nil => exact ⟨[],q,rfl,.nil,h⟩
  | cons x s ih =>
    cases h with
    | cons ok h =>
      obtain ⟨u,v,rfl,hu,hv⟩ := ih h
      exact ⟨_::u,v,rfl,.cons ok hu,hv⟩

def rule (x : Column) : Spec := (x.1,x.2.1,x.2.2.1,0,some x.2.2.2.2)
def hold (l : List Column) : Lineup := l.map rule
def zero (n : ℕ) : Levels := List.replicate n 0
def quiet (n : ℕ) : Lineup := List.replicate n (rule (empty 1 1 1))

theorem quiet_link (n : ℕ) : Linked (quiet n) (zero n) (zero n) (pads n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    simp only [pads,zero,quiet,List.replicate_succ]
    exact .cons (p:=0) (s:=rule (empty 1 1 1)) (by intro b e; exact Option.some.inj e) ih

theorem Palette.rigid {l : List Column} (a : Palette (hold l) p)
    (b : Palette (hold l) q) : p=q := by
  induction l generalizing p q with
  | nil => cases a; cases b; rfl
  | cons x l ih =>
    cases a with | cons h h' =>
    cases b with | cons k k' =>
    rw [h _ rfl,k _ rfl,ih h' k']

theorem quiet_exact (h : Palette (quiet n) p) : p=zero n := by
  have eq : quiet n=hold (pads n) := by simp [quiet,hold,pads]
  have ok := (quiet_link n).palette
  rw [eq] at h ok
  exact Palette.rigid h ok

end SafeFind.Raw
