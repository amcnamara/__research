import SafeFindExchange

namespace SafeFind.Print
open TwoIndependentStripReadings Strip
open ProgrammedMatchingStrip (boundary flag)
variable {k b i : ℕ} {r : Row} {l : Trail} {t s : PairState}
    {x : Crossings} {v w : Line} {f : Bool}

theorem middle_cut (ok : Walk A t l) (shape : l.map col = rowB k b r x) :
    t=A ∧ ∃ p g q, l=p++g++q ∧ p.length=5 ∧
    Walk (flag r.1 false) (flag r.1 true) g ∧ g.map col=blockList b r x := by
  obtain ⟨m,h,r1,rfl,a,a',e,e'⟩ := ok.splitAt (u:=_ ++ resetter) (by rw [shape]; rfl)
  obtain ⟨n,h',r2,rfl,b',b'',e2,e3⟩ := a.splitAt e
  obtain ⟨rfl,rfl⟩ := isolate (b''.reads e3)
  refine ⟨extend _ (a'.reads e'),?_⟩
  obtain ⟨u,hl,r3,rfl,c,c',e4,e5⟩ := b'.splitAt e2
  obtain ⟨j,p,g,rfl,d,d',e6,e7⟩ := c.splitAt e4
  obtain ⟨z,h6,h7⟩ := (splice ..).mp (d.reads e6)
  rw [extend _ h6] at h7
  obtain eq := (boundary.2.2 r.1 _ _).1.mp h7
  obtain endEq := (boundary.2.2 r.1 _ _).2.mp (c'.reads e5)
  have len : p.length=5 := (List.length_map ..).symm.trans
    ((congrArg List.length e6).trans rfl)
  refine ⟨p,g,r3++r2++r1,?_,len,?_,e7⟩
  · simp only [List.append_assoc]
  · rwa [←eq,←endEq]

def binary (b : ℕ) (u : Line) : Word := (List.range b).map (fun j => decode (u j))

@[simp] theorem bin_size (b : ℕ) (u : Line) : (binary b u).length=b := by simp [binary]
theorem bin_bit (hi : i<b) (u : Line) : bit (binary b u) i = decode (u i) := by
  simp [bit,binary,List.getD_eq_getElem?_getD,List.getElem?_range,hi]

theorem bin_rails (v : Word) : binary v.length (railsAt v)=v := by
  refine List.ext_getElem (bin_size ..) ?_
  intro i a c
  have rule (b : Bool) : decode (ProgrammedMatchingStrip.rail b) = b := by cases b <;> rfl
  simp [binary,railsAt,rule,bit,List.getD_eq_getElem?_getD,c,decode,ProgrammedMatchingStrip.rail]
  cases v[i] <;> rfl

structure Block (k b : ℕ) (v : Word) (r : Row) (l : Trail) (z : ℕ → Bool) : Prop where
  policy : Runs v r z
  pieces : ∀ i, i<b →
    Segment l (k+5+18*i) (flag r.1 (z i)) (flag r.1 (z (i+1)))
      (ProgrammedMatchingStrip.test r.1 (enabled r i) (bit v i) (bit v i))

theorem Segment.surround {t s : PairState} {u : List Column}
    (h : Segment l i t s u) (p q : Trail) :
    Segment (p++l++q) (p.length+i) t s u := by
  obtain ⟨a,g,b,rfl,len,c,d⟩ := h
  refine ⟨p++a,g,b++q,by simp only [List.append_assoc],?_,c,d⟩
  rw [List.length_append,len]

theorem rowA_size (ok : 18*b+10 ≤ k) (r : Row) (f : Bool) (v : Line) (x : Crossings) :
    (rowA k b r f v x).length=k := by
  have h := chunk_len b 18 (fun i => firstBlock r.1 (enabled r i) (v i) (x i))
    (fun _ => by simp [firstBlock,pads,resetter,ProgrammedMatchingStrip.emit,U])
  have a : (leading f).length=5 := by cases f <;> rfl
  rw [rowA,List.length_append,List.length_append,a,h,pads,List.length_replicate]
  omega

theorem recover_row (space : 18*b+10 ≤ k) (ok : Walk s t l)
    (shape : l.map col = pattern k b r f v w x) (first : f=false → s=A) :
    s=A ∧ t=A ∧ (∀ j, j<b → v j=w j ∧ v j≠0) ∧
      ∃ z, Block k b (binary b v) r l z := by
  rw [pattern] at shape
  obtain ⟨m,left,right,rfl,p,q,e1,e2⟩ := ok.splitAt shape
  obtain ⟨i,u,h,rfl,p0,p1,e0,e⟩ := p.splitAt e1
  obtain ⟨rfl,rfl,en⟩ := forceA (p0.reads e0) first
  obtain ⟨rfl,pre,g,suf,rfl,sz,middlePass,mid⟩ := middle_cut p1 e
  obtain ⟨rfl,ex⟩ := forceC (q.reads e2)
  obtain ⟨z,z0,last,cs⟩ := consume en ex middlePass mid
  refine ⟨rfl,rfl,fun j hj => ⟨(cs j hj).1,(en j hj).1⟩,z,?_,?_⟩
  · rw [Runs,Transmits,bin_size]
    refine ⟨z0,?_,?_⟩
    · have eq : ∀ s y, flag s true = flag s y → y = true := by decide
      exact eq _ _ last
    · intro j hj ht
      rw [bin_bit hj]
      exact (cs j hj).2.1 ht
  · intro j hj
    rw [bin_bit hj]
    have len : u.length=k :=
      (List.length_map ..).symm.trans ((congrArg List.length e0).trans (rowA_size space ..))
    have seen := (((cs j hj).2.2.surround pre suf).surround u right)
    rw [len,sz,← Nat.add_assoc] at seen
    exact seen

#print axioms recover_row
end SafeFind.Print
