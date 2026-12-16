import SafeFindFreeTrits

/-! Use a FIFO of the band width for upper-to-lower connections.
Closing it requires exactly the same list of trits on return. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def Queue (s : Lineup) (u v : Levels) (c : List Column) :=
  ∃ p q, Linked s p q c ∧ p++v=u++q

variable {s r : Lineup} {p q u v m : Levels} {c d : List Column}

theorem Queue.empty : Queue [] u u [] := ⟨_,_,.nil,by simp⟩

theorem Queue.trivial (h : Queue [] u v c) : u=v ∧ c=[] := by
  obtain ⟨p,q,h,e⟩ := h
  cases h
  exact ⟨by simpa using e.symm,rfl⟩

theorem Queue.width (h : Queue s u v c) : v.length=u.length ∧ c.length=s.length := by
  obtain ⟨p,q,h,e⟩ := h
  have sz := congrArg List.length e
  simp only [List.length_append,h.length] at sz
  exact ⟨by omega,h.length.2.2⟩

theorem Queue.across (h : Linked s u v c) : Queue s u v c := ⟨_,_,h,rfl⟩

theorem Queue.band (h : Queue s u v c) (len : u.length=s.length) : Linked s u v c := by
  obtain ⟨p,q,h,e⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_inj e (h.length.1.trans len.symm)
  exact h

theorem Queue.append (h : Queue s u m c) (b : Queue r m v d) :
    Queue (s++r) u v (c++d) := by
  obtain ⟨_,_,a,x⟩ := h
  obtain ⟨_,_,l,y⟩ := b
  exact ⟨_,_,a.append l,by rw [List.append_assoc,y,←List.append_assoc,x,List.append_assoc]⟩

theorem crossing {T : Type} {a b c d : List T} (h : a++b=c++d) (le : a.length≤c.length) :
    ∃ z, c=a++z ∧ b=z++d := by
  rcases List.append_eq_append_iff.mp h with y|⟨x,eq,j⟩
  · exact y
  subst a
  rw [List.length_append] at le
  have hx := List.length_eq_zero_iff.mp (show x.length=0 by omega)
  subst x
  exact ⟨[],by simp,by simpa using j.symm⟩

theorem Queue.split (h : Queue (s++r) u v c) :
    ∃ c₁ c₂ m, c=c₁++c₂ ∧ Queue s u m c₁ ∧ Queue r m v c₂ := by
  obtain ⟨_,_,a,e⟩ := h
  obtain ⟨p₁,p₂,q₁,q₂,c₁,c₂,rfl,rfl,rfl,x,y⟩ := a.split
  rw [List.append_assoc,←List.append_assoc u] at e
  obtain ⟨b,hb,eb⟩ := crossing e (by rw [List.length_append,x.length.1,x.length.2.1]; omega)
  exact ⟨_,_,b,rfl,⟨_,_,x,hb.symm⟩,⟨_,_,y,eb⟩⟩

variable {k b : ℕ} {r₀ : Row} {f : Bool} {rs : Matrix} {x : Crossings}

theorem three (sp : 18*b+10 ≤ k) (r₀ : Row) (f : Bool)
    (i j : Line) (x : Crossings) :
    Queue (one k b r₀ f) (lineC k b i) (lineC k b j) (pattern k b r₀ f i j x) :=
  ((Queue.across segmentA).append (.across (segmentB sp))).append (.across (segmentC sp))

theorem bands_back (sp : 18*b+10 ≤ k) (len : u.length=k)
    (ok : Queue (one k b r₀ f) u v c) :
    ∃ a t z p q, c=a++t++z ∧ Linked (planA k b r₀ f) u p a ∧
      Linked (planB k b r₀) p q t ∧ Linked (planC k b) q v z := by
  obtain ⟨_,_,_,rfl,t,x⟩ := Queue.split ok
  obtain ⟨_,_,_,rfl,y,z⟩ := t.split
  obtain ⟨a,b,c⟩ := widths sp r₀ f
  exact ⟨_,_,_,_,_,rfl,y.band (len.trans a.symm),
    z.band (y.width.1.trans (len.trans b.symm)),x.band (t.width.1.trans (len.trans c.symm))⟩

theorem links_back (sp : 18*b+10 ≤ k) {i : Line}
    (h : Queue (one k b r₀ f) (lineC k b i) v c) :
    ∃ j x, v=lineC k b j ∧ c=pattern k b r₀ f i j x := by
  obtain ⟨_,_,_,_,_,rfl,a,t,z⟩ := bands_back sp (widthC sp i) h
  obtain ⟨x,rfl,rfl⟩ := pickCross a.palette t.palette
  obtain ⟨j,rfl⟩ := pickLine z.palette
  exact ⟨j,x,rfl,by rw [a.unique segmentA,t.unique (segmentB sp),z.unique (segmentC sp)]; rfl⟩

theorem last_line (sp : 18*b+10 ≤ k) (len : u.length=k)
    (h : Queue (rows k b f rs) u v c) (some : rs≠[]) : ∃ t, v=lineC k b t := by
  induction rs generalizing u f c with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨_,_,_,rfl,y,z⟩ := Queue.split h
    by_cases fin : rs=[]
    · subst rs
      obtain ⟨rfl,rfl⟩ := Queue.trivial z
      obtain ⟨_,_,_,_,_,_,_,_,tail⟩ := bands_back sp len y
      exact pickLine tail.palette
    · exact ih (y.width.1.trans len) z fin

#print axioms links_back
#print axioms last_line
end SafeFind.Raw
