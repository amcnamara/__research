import SafeFindTile

/-! At a lower/upper pair the lower short colour is free until both
signed tests are applied. Compatibility with a column of the table
then follows, including the upper long output. -/
namespace SafeFind.Print
open TwoIndependentStripReadings

def ColumnWord (u : Hop) (w : Word) : Prop :=
  let ((x,y),(i,j,d,p,q),X,Y) := u
  ∃ b l r, w=l++r ∧ Site (x+i) p X b l ∧ Site (y+j) (b+d) Y q r

variable {w : Word} {u : Hop} {z : F}

theorem squeeze : ∀ x y z t, TwoIndependentStripReadings.cell x y z t=true →
    t=x+y-z ∧ z=x+y-t := by decide

theorem valid_column (good : ColumnWord u w) :
    next u ∈ transfer u.1 (col u) ∧ w.length=108 ∧
    ∀ i : F, bit w (9+3*i.val)=true ↔ middle u+2=i := by
  obtain ⟨⟨x,y⟩,⟨i,j,d,p,q⟩,X,Y⟩ := u
  obtain ⟨b,l,r,rfl,h,g⟩ := good
  have lo := site_valid h
  have hi := site_valid g
  have e := (squeeze _ _ _ _ lo).1
  have a := (squeeze _ _ _ _ hi).2
  subst Y b
  refine ⟨?_,by rw [List.length_append,site_size h,site_size g],?_⟩
  · simp only [next,col,transfer,List.mem_filterMap]
    refine ⟨X,?_,?_⟩
    · exact (show ∀ x, x ∈ trits by decide) X
    · have e : ∀ a b c:F, a+b+c=a+(b+c) := by decide
      simp [lo,hi,e (y+j) (x+i+p-X) d]
  · intro k
    rw [bit,List.getD_eq_getElem?_getD,List.getElem?_append_left
      (show 9+3*k.val<l.length by rw [site_size h]; omega)]
    exact digit h k

theorem make_column (h : next u ∈ transfer u.1 (col u)) : ColumnWord u (encoded u) := by
  obtain ⟨a,b⟩ := legal_hop u h
  obtain ⟨⟨x,y⟩,⟨i,j,d,p,q⟩,X,Y⟩ := u
  exact ⟨x+i+p-X,_,_,rfl,realize_site a,realize_site b⟩

inductive Original : Trail → Word → Prop where
  | nil : Original [] []
  | add {u : Hop} {l : Trail} {a b : Word} :
      ColumnWord u a → Original l b → Original (u::l) (a++b)

variable {l l' : Trail} {s t : PairState}

theorem original (h : Walk s t l) : Original l (toWord l) := by
  induction h with
  | stay => exact Original.nil
  | hop a _ ih => exact Original.add (make_column a) ih

theorem Original.length (h : Original l w) : w.length=108*l.length := by
  induction h with
  | nil => rfl
  | add a _ ih =>
    rw [List.length_append,ih,(valid_column a).2.1,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem Original.split (h : Original (l++l') w) :
    ∃ a b, w=a++b ∧ Original l a ∧ Original l' b := by
  induction l generalizing w with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons u l ih =>
    rw [List.cons_append] at h
    cases h with
    | @add _ _ a b c rest =>
      obtain ⟨p,q,rfl,f,g⟩ := ih rest
      exact ⟨a++p,q,(List.append_assoc ..).symm,.add c f,g⟩

/-- Merely glue the long contacts, without assuming transfer. -/
inductive Glued : PairState → PairState → Trail → Prop where
  | start (s : PairState) : Glued s s []
  | move {s t m : PairState} {c : Column} {l : Trail} :
      Glued m t l → Glued s t ((s,c,m)::l)

theorem Walk.glued (ok : Walk s t l) : Glued s t l := by
  induction ok with
  | stay => exact .start _
  | hop _ _ ih => exact .move ih

theorem Glued.walk (glue : Glued s t l) (ok : Original l w) : Walk s t l := by
  induction glue generalizing w with
  | start => exact .stay _
  | move _ ih =>
    cases ok with
    | add a b => exact .hop (valid_column a).1 (ih b)

#print axioms Glued.walk
#print axioms original
end SafeFind.Print
