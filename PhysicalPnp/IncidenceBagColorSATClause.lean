import PhysicalPnp.IncidenceBagColorSATPanel

/-! One Boolean carry and two private triangle vertices per literal extend
a false input carry to a required true output carry. Even an empty clause
has a distinct carry vertex with incompatible endpoint requirements. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT

open Std.Sat

abbrev Common (n : ℕ) := Fin 3 ⊕ (Fin n × Fin 2)
abbrev Local (k : ℕ) := Fin (k+1) ⊕ (Fin k × Fin 2)
abbrev Site (n k : ℕ) := Common n ⊕ Local k

def bitSlot (b : Bool) : Fin 2 := if b then 1 else 0
def literal (l : Fin n×Bool) : Common n := .inr (l.1,bitSlot l.2)
def commonColor (a : Bits n) : Common n→Palette :=
  Sum.elim id (fun (i,j)=>bitColor (a i == (j==1)))

@[simp] theorem literal_color (a : Bits n) (l : Fin n×Bool) :
    commonColor a (literal l)=bitColor (a l.1==l.2) := by
  obtain ⟨i,b⟩:=l
  cases b <;> rfl

def ref (j : Fin 3) : Site n k := .inl (.inl j)
def carry (j : Fin (k+1)) : Site n k := .inr (.inl j)
def aux (j : Fin k) (q : Fin 2) : Site n k := .inr (.inr (j,q))

def cell (c : CNF.Clause (Fin n)) (j : Fin c.length) : Links (Site n c.length) :=
  gadget (carry j.castSucc) (.inl (literal (c.get j))) (carry j.succ) (aux j 0) (aux j 1)

def rowLinks (c : CNF.Clause (Fin n)) : Links (Site n c.length) :=
  [(carry 0,ref 1),(carry (Fin.last c.length),ref 0)] ++
    (blocks (fun j=>[(carry j,ref 2)]) ++ blocks (cell c))

theorem row_spec (c : CNF.Clause (Fin n)) (h : Site n c.length→Palette) :
    Proper (rowLinks c) h ↔
      h (carry 0)≠h (ref 1) ∧ h (carry (Fin.last c.length))≠h (ref 0) ∧
      (∀j,h (carry j)≠h (ref 2)) ∧
      ∀j,Fits (h (carry j.castSucc)) (h (.inl (literal (c.get j)))) (h (carry j.succ))
        (h (aux j 0)) (h (aux j 1)) := by
  simp only [rowLinks,proper_append,proper_blocks,cell,proper_gadget]
  simp [Proper,and_assoc]

def localNumber (k : ℕ) : Local k ≃ Fin (k+1+k*2) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def row (c : CNF.Clause (Fin n)) : Panel (Common n) :=
  ⟨c.length+1+c.length*2,rename (Sum.map id (localNumber c.length)) (rowLinks c)⟩

theorem row_named (c : CNF.Clause (Fin n)) (p : Common n→Palette) :
    (row c).Admits p ↔ ∃u : Local c.length→Palette,Proper (rowLinks c) (Sum.elim p u) := by
  constructor
  · rintro ⟨h,valid⟩
    refine ⟨h ∘ localNumber _,?_⟩
    convert (proper_rename ..).mp valid using 1
    funext i
    cases i <;> rfl
  · rintro ⟨h,valid⟩
    refine ⟨h ∘ (localNumber _).symm,(proper_rename ..).mpr ?_⟩
    convert valid using 1
    funext i
    cases i <;> simp [Function.comp_def]

def seen (c : CNF.Clause (Fin n)) (a : Bits n) (j : ℕ) := CNF.Clause.eval a (c.take j)

theorem seen_step (c : CNF.Clause (Fin n)) (a : Bits n) (j : Fin c.length) :
    seen c a (j.val+1)=(seen c a j.val || (a (c.get j).1 == (c.get j).2)) := by
  unfold seen
  rw [List.take_succ_eq_append_getElem j.isLt]
  simp only [CNF.Clause.eval,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
  rfl


def extendRow (c : CNF.Clause (Fin n)) (a : Bits n) : Local c.length→Palette :=
  Sum.elim (fun j=>bitColor (seen c a j.val)) (fun (j,q)=>
    let uv:=helpers (seen c a j.val) (a (c.get j).1 == (c.get j).2)
    if q=0 then uv.1 else uv.2)

/-- The forward certificate uses the prefix disjunction for each carry. -/
theorem extendRow_proper (c : CNF.Clause (Fin n)) (a : Bits n) (yes : c.eval a=true) :
    Proper (rowLinks c) (Sum.elim (commonColor a) (extendRow c a)) := by
  refine (row_spec c _).mpr ⟨by change (0 : Fin 3)≠1; decide,?_,?_,?_⟩
  · change bitColor (seen c a c.length)≠0
    simp [seen,yes,bitColor]
  · intro j
    change bitColor _≠2
    cases seen c a j.val <;> decide
  · intro j
    change Fits (bitColor (seen c a j.val)) (commonColor a (literal _))
      (bitColor (seen c a (j.val+1))) _ _
    rw [literal_color,seen_step]
    exact gadget_or _ _

theorem row_iff (c : CNF.Clause (Fin n)) (a : Bits n) :
    (row c).Admits (commonColor a) ↔ c.eval a=true := by
  rw [row_named]
  constructor
  · rintro ⟨h,good⟩
    obtain ⟨start,finish,binary,step⟩:=(row_spec c _).mp good
    by_contra no
    have absent (j : Fin c.length) : (a (c.get j).1==(c.get j).2)=false := by
      apply Bool.eq_false_iff.mpr
      exact fun hit=>no (List.any_eq_true.mpr ⟨c.get j,List.get_mem ..,hit⟩)
    have zero (j : Fin (c.length+1)) : h (.inl j)=0 := by
      induction j using Fin.induction with
      | zero=>
        change h (.inl 0)≠1 at start
        have safe : h (.inl 0)≠2:=binary 0
        have only : ∀d : Fin 3,d≠1→d≠2→d=0:=by decide
        exact only _ start safe
      | succ j ih=>
        have fit : Fits (h (.inl j.castSucc)) (bitColor (a (c.get j).1==(c.get j).2))
          (h (.inl j.succ)) (h (.inr (j,0))) (h (.inr (j,1))) := by simpa only [Sum.elim_inl, literal_color] using step j
        rw [ih,absent] at fit
        exact equal_inputs _ _ _ _ fit
    exact finish (zero (Fin.last c.length))
  · exact fun yes=>⟨extendRow c a,extendRow_proper c a yes⟩

theorem row_sizes (c : CNF.Clause (Fin n)) :
    (row c).fresh=1+3*c.length ∧ (row c).wires.length=3+6*c.length := by
  constructor
  · change c.length+1+c.length*2=_; omega
  · simp only [row,rename,List.length_map,rowLinks,List.length_append,List.length_cons,List.length_nil]
    rw [blocks_length _ 1 (fun _=>rfl),blocks_length _ 5 (fun _=>rfl)]
    omega

end PhysicalPnp.IncidenceBag.Color.SAT
