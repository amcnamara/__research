import SafeFindExtract

/-! Semantics of the seventy-eight signed tests internal to a cell's
six option triples together with the twelve endpoint rows.
No normal form for the majority bits in the reverse direction. -/
namespace SafeFind.Print
open TwoIndependentStripReadings

def rotate (c : Code) : Code := (c.2.2,c.1,c.2.1)
theorem rotate_unit (a : F) : rotate (unit a) = unit (a+1) := by revert a; decide

def Nine (u : Word) := u.length=9 ∧ passes u=true

/-- Decompose a single site into its six consecutive groups. Incoming
and outgoing readings specify the two contact colours, the first being
the long contact. The four inner groups have arbitrary allowed bits. -/
def Site (x y z t : F) (w : Word) : Prop :=
  ∃ h k a b c d : Word, w=h++k++a++b++c++d ∧
    Nine h ∧ Nine k ∧ Nine a ∧ Nine b ∧ Nine c ∧ Nine d ∧
    rare h=unit z ∧ rare k=unit (t+2) ∧
    atLeast (rare h) (rare a) (rare b)=true ∧
    atLeast (rare k) (rare c) (rare d)=true ∧
    atLeast (unit x) (rotate (rare a)) (rare c)=true ∧
    atLeast (unit (y+1)) (rare b) (rare d)=true

variable {x y z t : F} {w : Word}

theorem nine_group (a : F) : Nine (group a) :=
  ⟨(each_group a).1,(each_group a).2.1⟩
theorem rare_unit (a : F) : rare (group a)=unit a := (each_group a).2.2

theorem realize_site (h : TwoIndependentStripReadings.cell x y z t=true) :
    Site x y z t (atSite (x,y,z,t)) := by
  let u := fitted (x,y,z,t)
  refine ⟨group z,group (t+2),group u.1,group u.2.1,group u.2.2.1,group u.2.2.2,?_,
    nine_group _,nine_group _,nine_group _,nine_group _,nine_group _,nine_group _,
    rare_unit _,rare_unit _,?_⟩
  · simp [atSite,colours,u]
  · have test := (site_ok (x,y,z,t) h).1
    simp only [goodSite,Bool.and_eq_true] at test
    simp only [rare_unit,rotate_unit]
    exact ⟨test.1.2,test.2,test.1.1.1,test.1.1.2⟩

theorem site_size (h : Site x y z t w) : w.length=54 := by
  obtain ⟨u,v,a,b,c,d,rfl,hu,hv,ha,hb,hc,hd,_⟩ := h
  simp only [List.length_append,hu.1,hv.1,ha.1,hb.1,hc.1,hd.1]

theorem unit_unique : ∀ a b, unit a=unit b → a=b := by decide

theorem site_valid (h : Site x y z t w) : TwoIndependentStripReadings.cell x y z t=true := by
  obtain ⟨u,v,a,b,c,d,_,hu,hv,ha,hb,hc,hd,hz,ht,p,q,j,k⟩ := h
  obtain ⟨i,r,s,hi,hr,hs,first⟩ :=
    exact_one _ _ _ (owner _ hu.2) (owner _ ha.2) (owner _ hb.2) p
  obtain ⟨l,m,n,hl,hm,hn,second⟩ :=
    exact_one _ _ _ (owner _ hv.2) (owner _ hc.2) (owner _ hd.2) q
  rw [unit_unique _ _ (hi.symm.trans hz)] at first
  rw [unit_unique _ _ (hl.symm.trans ht)] at second
  rw [hr,rotate_unit,hm,all_three] at j
  rw [hs,hn,all_three] at k
  apply tile_back x y z t (r,s,m,n)
  simp only [rainbow,Bool.and_eq_true]
  exact ⟨⟨⟨j,k⟩,first⟩,second⟩

theorem lit_test (w : Word) (h : rare w=unit z) (i : F) :
    signal w i = true ↔ z=i := by
  have tt : ∀ i, signal w i =
      (if i==0 then (rare w).1 else if i==1 then (rare w).2.1 else (rare w).2.2) := by
    intro v
    have hv : ∀ v : F, v=0 ∨ v=1 ∨ v=2 := by decide
    rcases hv v with rfl|rfl|rfl <;> rfl
  rw [tt,h]
  revert i
  clear h
  revert z
  decide

theorem digit (h : Site x y z t w) (i : F) :
    bit w (9+3*i.val)=true ↔ t+2=i := by
  obtain ⟨u,v,a,b,c,d,rfl,hu,hv,_,_,_,_,_,ht,_⟩ := h
  have e : 3*i.val<v.length := by rw [hv.1]; omega
  simp only [List.append_assoc]
  rw [bit,List.getD_eq_getElem?_getD,List.getElem?_append_right
    (show u.length ≤ 9+3*i.val by rw [hu.1]; omega),hu.1,Nat.add_sub_cancel_left,
    List.getElem?_append_left e]
  exact lit_test _ ht _

end SafeFind.Print
