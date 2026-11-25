import PhysicalPnp.IncidenceBagColorTwinsCNF
import PhysicalPnp.IncidenceBagExamplesFiles

/-! Ordered row polarities of the actual chart compiler. This spelling
certificate retains every row and occurrence while forgetting just the name. -/
namespace PhysicalPnp.IncidenceBag.Color.FileRead

open Std.Sat
open private pins empty from PhysicalPnp.IncidenceBagColor
open private no_private from PhysicalPnp.IncidenceBagFormulaWide

def signs (c : CNF.Clause α) := c.map Prod.snd
def signedRows (F : CNF α) := F.map signs

structure Shape (c : ℕ) where
  closed : List (List Bool)
  active : Fin c→List Bool

def shape : Tree v c→Shape c
  | .leaf=>⟨[],Fin.elim0⟩
  | .newVar s | .forgetVar s=>shape s
  | .newClause s=>let a:=shape s; ⟨a.closed,Fin.cons [] a.active⟩
  | .literal _ j b s=>let a:=shape s; ⟨a.closed,Function.update a.active j (b::a.active j)⟩
  | .forgetClause s=>let a:=shape s; ⟨a.active 0::a.closed,Fin.tail a.active⟩
  | .join l r=>let a:=shape l; let b:=shape r; ⟨a.closed++b.closed,fun j=>a.active j++b.active j⟩
  | .permute _ τ s=>let a:=shape s; ⟨a.closed,a.active∘τ⟩

theorem compiler_shape (t : Tree v c) (names : Fin v→α) (fresh : Formula.Hidden t→α) :
    let src:=Formula.fragment t names fresh
    signedRows src.closed=(shape t).closed ∧ ∀j,signs (src.active j)=(shape t).active j := by
  induction t with
  | leaf=>exact ⟨rfl,fun j=>j.elim0⟩
  | newVar t ih | forgetVar t ih=>exact ih _ _
  | newClause t ih=>
    refine ⟨(ih names fresh).1,?_⟩
    intro j; cases j using Fin.cases with
    | zero=>rfl
    | succ i=>exact (ih names fresh).2 i
  | literal i j b t ih=>
    refine ⟨(ih names fresh).1,?_⟩
    intro k
    by_cases e:k=j
    · subst k; simpa only [shape,Formula.fragment,Function.update_self,signs,List.map_cons,List.cons.injEq,
        true_and] using (ih names fresh).2 j
    · simpa only [shape,Formula.fragment,Function.update_of_ne e] using (ih names fresh).2 k
  | forgetClause t ih=>
    exact ⟨by simp only [Formula.fragment,shape,signedRows,List.map_cons,
      (ih names fresh).2,List.cons.injEq,true_and]; exact (ih names fresh).1,fun j=>(ih names fresh).2 j.succ⟩
  | join l r il ir=>
    obtain ⟨al,bl⟩:=il names (fresh∘Sum.inl)
    obtain ⟨ar,br⟩:=ir names (fresh∘Sum.inr)
    change signedRows (_++_)=_++_ ∧ _
    exact ⟨(List.map_append ..).trans (congrArg₂ List.append al ar),
      fun j=>(List.map_append ..).trans (congrArg₂ List.append (bl j) (br j))⟩
  | permute σ τ t ih=>
    obtain ⟨a,b⟩:=ih (names∘σ.symm) fresh
    exact ⟨a,fun j=>b (τ j)⟩

theorem compile_signs (t : Tree 0 0) : signedRows (Formula.compile t)=(shape t).closed :=
  (compiler_shape t Fin.elim0 (Formula.index t)).1

theorem signs_relabel (F : CNF α) (names : α→β) : signedRows (F.relabel names)=signedRows F := by
  simp [signedRows,signs,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem base_rows (F : CNF (Fin n)) : (shape (Formula.rows n F)).closed=signedRows F := by
  have h:=(compiler_shape (Formula.rows n F) id (fun j=>(no_private F j).elim)).1
  rw [Formula.rows_exact,signs_relabel] at h; exact h.symm

private theorem close_vars (n : ℕ) (t : Tree n c) : shape (Formula.closeVars n t)=shape t := by
  induction n with | zero=>rfl | succ n ih=>exact ih (.forgetVar t)

private theorem pin_parts (t : Tree n 0) (q : ℕ) (p : Fin q→Fin n) :
    (shape (pins t q p)).closed=(shape t).closed ∧ ∀j,(shape (pins t q p)).active j=[true] := by
  induction q with
  | zero=>exact ⟨rfl,fun j=>j.elim0⟩
  | succ q ih=>
    obtain ⟨head,each⟩:=ih (Fin.tail p)
    refine ⟨head,?_⟩
    intro j; cases j using Fin.cases with
    | zero=>simp [pins,shape]
    | succ i=>simpa only [pins,shape,Function.update_of_ne (Fin.succ_ne_zero _),Fin.cons_succ] using each i

private theorem conflict_shapes (es : Edges n) :
    signedRows (constraints es)=List.replicate es.length [false,false] := by
  induction es with
  | nil=>rfl
  | cons e es ih=>rcases e with ⟨i,j⟩; exact congrArg ([false,false]::·) ih

private theorem component_parts (es : Edges n) :
    (shape (component es)).closed=List.replicate es.length [false,false] ∧
      ∀j,(shape (component es)).active j=[true] := by
  rw [component,close_vars]
  obtain ⟨a,b⟩:=pin_parts (Formula.rows n (constraints es)) n id
  exact ⟨a.trans ((base_rows _).trans (conflict_shapes es)),b⟩

private theorem empty_parts (n : ℕ) :
    (shape (empty n)).closed=[] ∧ ∀j,(shape (empty n)).active j=[] := by
  induction n with
  | zero=>exact ⟨rfl,fun j=>j.elim0⟩
  | succ n ih=>
    refine ⟨ih.1,?_⟩
    intro j; cases j using Fin.cases with | zero=>rfl | succ i=>exact ih.2 i

private theorem layer_parts (es : Edges n) (colors : ℕ) :
    (shape (layers es colors)).closed=List.replicate (colors*es.length) [false,false] ∧
      ∀j,(shape (layers es colors)).active j=List.replicate colors true := by
  induction colors with
  | zero=>simpa [layers] using empty_parts n
  | succ c ih=>
    obtain ⟨cl,ac⟩:=component_parts es
    refine ⟨?_,fun j=>?_⟩
    · simp only [layers,shape,cl,ih.1,Nat.succ_mul,←List.replicate_add,Nat.add_comm]
    · change _++_ = _
      rw [ac,ih.2]; rfl

private theorem taut_parts (t : Tree 0 c) :
    (shape (Examples.taut t)).closed=(shape t).closed ∧
      (shape (Examples.taut t)).active=Fin.cons [false,true] (shape t).active := by
  refine ⟨rfl,?_⟩
  funext j; cases j using Fin.cases with
  | zero=>simp [Examples.taut,shape]
  | succ i=>simp [Examples.taut,shape,Function.update_of_ne (Fin.succ_ne_zero _)]

private theorem external_parts (n : ℕ) (g : Bits n) :
    (shape (Examples.external n g)).closed=[] ∧
    ∀i,(shape (Examples.external n g)).active i=(if g i then [false,true] else []) := by
  induction n with
  | zero=>exact ⟨rfl,fun j=>j.elim0⟩
  | succ n ih=>
    obtain ⟨cl,ac⟩:=ih (tailBits g)
    cases bit:g 0 with
    | false=>
      simp only [Examples.external,Examples.cap,bit,Bool.false_eq_true,if_false,shape,cl,true_and]
      intro j; cases j using Fin.cases with | zero=>simp [bit] | succ i=>exact ac i
    | true=>
      simp only [Examples.external,Examples.cap,bit,if_true,(taut_parts _).1,(taut_parts _).2,cl,true_and]
      intro j; cases j using Fin.cases with | zero=>simp [bit] | succ i=>exact ac i

private theorem close_parts (n : ℕ) (t : Tree 0 n) :
    (shape (Examples.close n t)).closed=(List.ofFn (shape t).active).reverse++(shape t).closed := by
  induction n with
  | zero=>simp [Examples.close]
  | succ n ih=>
    rw [Examples.close,ih,List.ofFn_succ,List.reverse_cons]
    simp [shape,Fin.tail,List.append_assoc]
    rfl

/-- In actual file order the visible rows come first, highest position first.
The remaining rows are the two copies of the graph's negative edge tests. -/
theorem two_shapes (es : Edges n) (f : Bits n) :
    signedRows (Formula.compile (Examples.test (layers es 2) (Examples.complement f)))=
      (List.ofFn (fun j=>if f j then [true,true] else [true,true,false,true])).reverse ++
      List.replicate (2*es.length) [false,false] := by
  obtain ⟨layer,ports⟩:=layer_parts es 2
  obtain ⟨outside,bits⟩:=external_parts n (Examples.complement f)
  rw [compile_signs,Examples.test,close_parts]
  simp only [shape,layer,outside,List.append_nil,ports,bits,Examples.complement]
  congr 2
  apply congrArg List.ofFn
  have agree (b : Bool) : List.replicate 2 true++(if !b then [false,true] else []) =
      (if b then [true,true] else [true,true,false,true]) := by cases b <;> decide
  exact funext (fun j=>agree (f j))

end PhysicalPnp.IncidenceBag.Color.FileRead
