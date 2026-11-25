import PhysicalPnp.IncidenceBagColor

/-! A clause panel has public terminals and privately numbered vertices.
Combining two panels identifies their terminals and allocates disjoint
private vertices. The five-edge color gadget forces its output to agree
with two equal inputs. For Boolean inputs it can emit their disjunction.

The classical graph 3-colorability complexity result is due to Garey,
Johnson and Stockmeyer, *Some simplified NP-complete graph problems*
(1976), https://doi.org/10.1016/0304-3975(76)90059-1 . -/

namespace PhysicalPnp.IncidenceBag.Color.SAT

abbrev Palette := Fin 3
abbrev Links (α : Type) := List (α×α)
def Proper (es : Links α) (c : α→Palette) : Prop := ∀ e∈es,c e.1 ≠ c e.2

def rename (f : α→β) (es : Links α) : Links β := es.map (Prod.map f f)

@[simp] theorem proper_rename (f : α→β) (es : Links α) (c : β→Palette) :
    Proper (rename f es) c ↔ Proper es (c ∘ f) := by
  constructor
  · intro h e mem
    exact h (Prod.map f f e) (List.mem_map.mpr ⟨e,mem,rfl⟩)
  · intro h e he
    obtain ⟨old,mem,rfl⟩:=List.mem_map.mp he
    exact h old mem

@[simp] theorem proper_append (es fs : Links α) (c : α→Palette) :
    Proper (es++fs) c ↔ Proper es c ∧ Proper fs c := by
  constructor
  · exact fun h=>⟨fun e yes=>h e (List.mem_append_left _ yes),fun e yes=>h e (List.mem_append_right _ yes)⟩
  · rintro ⟨h,k⟩ e he
    exact (List.mem_append.mp he).elim (h e) (k e)

def blocks (f : Fin n→List α) : List α := (List.ofFn f).flatten

theorem mem_blocks (f : Fin n→List α) (a : α) : a∈blocks f ↔ ∃i,a∈f i := by
  simp [blocks,List.mem_flatten]

@[simp] theorem proper_blocks (f : Fin n→Links α) (c : α→Palette) :
    Proper (blocks f) c ↔ ∀i,Proper (f i) c := by
  constructor
  · exact fun all i e he=>all e ((mem_blocks ..).mpr ⟨i,he⟩)
  · intro each e he
    obtain ⟨i,hi⟩:=(mem_blocks ..).mp he
    exact each i e hi

theorem blocks_length (f : Fin n→List α) (k : ℕ) (hk : ∀i,(f i).length=k) :
    (blocks f).length=n*k := by
  induction n with
  | zero=>simp [blocks]
  | succ n ih=>
    rw [blocks,List.ofFn_succ,List.flatten_cons,List.length_append,hk]
    change k+(blocks (fun i=>f i.succ)).length=_
    rw [ih _ (fun i=>hk i.succ),Nat.succ_mul,Nat.add_comm]

structure Panel (α : Type) where
  fresh : ℕ
  wires : Links (α ⊕ Fin fresh)

def Panel.Admits (P : Panel α) (c : α→Palette) : Prop :=
  ∃h : Fin P.fresh→Palette,Proper P.wires (Sum.elim c h)

def Panel.empty (α : Type) : Panel α := ⟨0,[]⟩

@[simp] theorem empty_admits (c : α→Palette) : (Panel.empty α).Admits c :=
  ⟨Fin.elim0,by simp [Panel.empty,Proper]⟩

def Panel.join (P Q : Panel α) : Panel α :=
  ⟨P.fresh+Q.fresh,
    rename (Sum.map id (fun i=>finSumFinEquiv (.inl i))) P.wires ++
    rename (Sum.map id (fun i=>finSumFinEquiv (.inr i))) Q.wires⟩

theorem join_admits (P Q : Panel α) (c : α→Palette) :
    (P.join Q).Admits c ↔ P.Admits c ∧ Q.Admits c := by
  constructor
  · rintro ⟨h,valid⟩
    obtain ⟨l,r⟩:=(proper_append ..).mp valid
    refine ⟨⟨h ∘ fun i=>finSumFinEquiv (.inl i),?_⟩,⟨h ∘ fun i=>finSumFinEquiv (.inr i),?_⟩⟩
    · convert (proper_rename ..).mp l using 1
      funext i
      cases i <;> rfl
    · convert (proper_rename ..).mp r using 1
      funext i
      cases i <;> rfl
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let h : Fin (P.fresh+Q.fresh)→Palette:=Sum.elim a b ∘ finSumFinEquiv.symm
    refine ⟨h,(proper_append ..).mpr ⟨(proper_rename ..).mpr ?_,(proper_rename ..).mpr ?_⟩⟩
    · convert ha using 1
      funext i
      cases i <;> simp [h,Function.comp_def]
    · convert hb using 1
      funext i
      cases i <;> simp [h,Function.comp_def]

/-- The last three edges form a triangle on the private vertices and output. -/
def gadget (x y z u v : α) : Links α := [(x,u),(y,v),(u,v),(u,z),(v,z)]

def Fits (x y z u v : Palette) : Prop := x≠u ∧ y≠v ∧ u≠v ∧ u≠z ∧ v≠z

theorem proper_gadget (x y z u v : α) (c : α→Palette) :
    Proper (gadget x y z u v) c ↔ Fits (c x) (c y) (c z) (c u) (c v) := by
  simp [Proper,gadget,Fits]

theorem equal_inputs : ∀ x z u v : Palette,Fits x x z u v → z=x := by
  unfold Fits
  decide +kernel

def bitColor (b : Bool) : Palette := if b then 1 else 0

/-- A constructive extension for the OR truth table. -/
def helpers (x y : Bool) : Palette×Palette :=
  if x then (0,2) else if y then (2,0) else (1,2)

theorem gadget_or (x y : Bool) :
    Fits (bitColor x) (bitColor y) (bitColor (x || y)) (helpers x y).1 (helpers x y).2 := by
  unfold Fits
  cases x <;> cases y <;> decide

end PhysicalPnp.IncidenceBag.Color.SAT
