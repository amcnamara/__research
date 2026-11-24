import PhysicalPnp.IncidenceBagWorkRows

/-! Bottom-up incidence tables with explicit arrays for slot permutations.
Every child table is evaluated once and contains distinct pairs of bit vectors.
A join reads the Cartesian product of the two materialized child lists. -/
namespace PhysicalPnp.IncidenceBag.Work

structure Order (n : ℕ) where
  slots : Vector (Fin n) n
  valid : Function.Bijective slots.get

noncomputable def Order.equiv (o : Order n) : Fin n ≃ Fin n := Equiv.ofBijective o.slots.get o.valid

def Order.ofEquiv (σ : Fin n ≃ Fin n) : Order n :=
  ⟨Vector.ofFn σ,by
    have e : (Vector.ofFn σ).get=(σ : Fin n→Fin n) := by funext i; simp [Vector.get]
    rw [e]; exact σ.bijective⟩

@[simp] theorem Order.equiv_ofEquiv (σ : Fin n ≃ Fin n) : (Order.ofEquiv σ).equiv=σ := by
  apply Equiv.ext; intro i; change (Vector.ofFn σ).get i=σ i; simp [Vector.get]

/-- Supplied nice term with actual stored slot numbering. Distinctness and
coverage of each permutation are part of the typed input. -/
inductive Term : ℕ→ℕ→Type
  | leaf : Term 0 0
  | newVar : Term v c→Term (v+1) c
  | newClause : Term v c→Term v (c+1)
  | literal (i : Fin v) (j : Fin c) (sign : Bool) : Term v c→Term v c
  | forgetVar : Term (v+1) c→Term v c
  | forgetClause : Term v (c+1)→Term v c
  | join : Term v c→Term v c→Term v c
  | permute (vars : Order v) (clauses : Order c) : Term v c→Term v c

noncomputable def tree : Term v c → Tree v c
  | .leaf=>.leaf
  | .newVar t=>.newVar (tree t)
  | .newClause t=>.newClause (tree t)
  | .literal i j s t=>.literal i j s (tree t)
  | .forgetVar t=>.forgetVar (tree t)
  | .forgetClause t=>.forgetClause (tree t)
  | .join l r=>.join (tree l) (tree r)
  | .permute i j t=>.permute i.equiv j.equiv (tree t)

def store : Tree v c→Term v c
  | .leaf=>.leaf
  | .newVar t=>.newVar (store t)
  | .newClause t=>.newClause (store t)
  | .literal i j s t=>.literal i j s (store t)
  | .forgetVar t=>.forgetVar (store t)
  | .forgetClause t=>.forgetClause (store t)
  | .join l r=>.join (store l) (store r)
  | .permute i j t=>.permute (Order.ofEquiv i) (Order.ofEquiv j) (store t)

@[simp] theorem tree_store (t : Tree v c) : tree (store t)=t := by induction t <;> simp [tree,store, *]

def varOut (r : Row v c) : List (Row (v+1) c) :=
  [(consBit false r.1,r.2),(consBit true r.1,r.2)]
def clauseOut (r : Row v c) : List (Row v (c+1)) := [(r.1,consBit false r.2)]
def literalOut (i : Fin v) (j : Fin c) (s : Bool) (r : Row v c) : List (Row v c) :=
  [(r.1,mark r.2 j (r.1 i == s))]
def forgetV (r : Row (v+1) c) : List (Row v c) := [(tailBits r.1,r.2)]
def forgetC (r : Row v (c+1)) : List (Row v c) := if r.2 0 then [(r.1,tailBits r.2)] else []
def permOut (σ : Order v) (τ : Order c) (r : Row v c) : List (Row v c) :=
  [(r.1 ∘ σ.slots.get,r.2 ∘ τ.slots.get)]

def agree (a b : Bits v) := (List.finRange v).all (fun i=>a i==b i)
@[simp] theorem agree_eq (a b : Bits v) : agree a b=true ↔ a=b := by
  simp [agree,funext_iff]

def joined (p q : Row v c) : List (Row v c) :=
  if agree p.1 q.1 then [(p.1,mergeBits p.2 q.2)] else []

def unary (old : Job (List (Packed u g))) (f : Row u g → List (Row v c)) : Job (List (Packed v c)) :=
  let price:=rowCost (max (u+g) (v+c))
  let fresh:=compact price (one old.value f)
  ⟨fresh.value,old.work+(price+1)*(2*old.value.length+1)+fresh.work⟩

def binary (l r : Job (List (Packed v c))) : Job (List (Packed v c)) :=
  let price:=rowCost (v+c)
  let fresh:=compact price (two l.value r.value joined)
  ⟨fresh.value,l.work+r.work+(price+1)*((l.value.length+1)*(r.value.length+1))+fresh.work⟩

def report : Term v c → Job (List (Packed v c))
  | .leaf=>⟨[pack (nilBits,nilBits)],1⟩
  | .newVar t=>unary (report t) varOut
  | .newClause t=>unary (report t) clauseOut
  | .literal i j s t=>unary (report t) (literalOut i j s)
  | .forgetVar t=>unary (report t) forgetV
  | .forgetClause t=>unary (report t) forgetC
  | .join l r=>binary (report l) (report r)
  | .permute σ τ t=>unary (report t) (permOut σ τ)

theorem report_distinct (t : Term v c) : (report t).value.Nodup := by
  cases t with
  | leaf=>simp [report]
  | _=>exact compact_nodup .. 

private theorem unary_mem (old : Job (List (Packed u g))) (f : Row u g → List (Row v c)) (z : Row v c) :
    pack z ∈ (unary old f).value ↔ ∃a,pack a∈old.value ∧ z∈f a := by simp [unary,mem_one]
private theorem binary_mem (l r : Job (List (Packed v c))) (z : Row v c) :
    pack z∈(binary l r).value ↔ ∃a,pack a∈l.value ∧ ∃b,pack b∈r.value ∧ z∈joined a b := by
  simp [binary,mem_two]

private theorem forgetC_mem (a : Row v (c+1)) (z : Row v c) :
    z∈forgetC a ↔ a.2 0=true ∧ z=(a.1,tailBits a.2) := by cases h:a.2 0 <;> simp [forgetC,h]

private theorem joined_mem (a b z : Row v c) :
    z∈joined a b ↔ a.1=b.1 ∧ z=(a.1,mergeBits a.2 b.2) := by
  by_cases e:a.1=b.1 <;> simp [joined,e]

theorem table_eq (t : Term v c) (z : Row v c) : pack z∈(report t).value ↔ z∈(tree t).table := by
  classical
  induction t with
  | leaf=>simp [report,tree,Tree.table,pack_inj]
  | newVar t ih=>
    simp only [report,unary_mem,ih,tree,Tree.table,Finset.mem_image,Finset.mem_product,Finset.mem_univ,
      true_and,varOut,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨r,mem,h|h⟩
      · exact ⟨(false,r),mem,h.symm⟩
      · exact ⟨(true,r),mem,h.symm⟩
    · rintro ⟨⟨b,r⟩,mem,rfl⟩; exact ⟨r,mem,by cases b <;> simp⟩
  | newClause t ih=>simp [report,unary_mem,ih,tree,Tree.table,clauseOut,eq_comm (a:=z)]
  | literal i j s t ih=>simp [report,unary_mem,ih,tree,Tree.table,literalOut,eq_comm (a:=z)]
  | forgetVar t ih=>simp [report,unary_mem,ih,tree,Tree.table,forgetV,eq_comm (a:=z)]
  | permute σ τ t ih=>
    change (pack z∈(unary (report t) (permOut σ τ)).value) ↔ _
    simp [unary_mem,ih,tree,Tree.table,permOut,Order.equiv,eq_comm (a:=z)]; rfl
  | forgetClause t ih=>
    simp only [report,unary_mem,ih,forgetC_mem,tree,Tree.table,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨r,m,h,e⟩; exact ⟨r,⟨m,h⟩,e.symm⟩
    · rintro ⟨r,⟨m,h⟩,e⟩; exact ⟨r,m,h,e.symm⟩
  | join l r il ir=>
    simp only [report,binary_mem,il,ir,joined_mem,tree,Tree.table,Finset.mem_image,Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨a,ma,b,mb,h,e⟩; exact ⟨(a,b),⟨⟨ma,mb⟩,h⟩,e.symm⟩
    · rintro ⟨⟨a,b⟩,⟨⟨ma,mb⟩,h⟩,e⟩; exact ⟨a,ma,b,mb,h,e.symm⟩

theorem stored_row (t : Tree v c) (a : Bits v) (flags : Bits c) :
    pack (a,flags)∈(report (store t)).value ↔ ∃w:t.Witness,t.evaluate a w=(true,flags) := by
  rw [table_eq,tree_store,row_iff]

/-- The final read scans the boxed rows as well. -/
def read (t : Term 0 0) : Job Bool :=
  let out:=report t
  let accepted:=member (rowCost 0) (pack (nilBits,nilBits)) out.value
  ⟨accepted.value,out.work+accepted.work⟩

theorem read_value (t : Term 0 0) : (read t).value=verdict (tree t) := by
  apply Bool.eq_iff_iff.mpr
  simp [read,verdict,table_eq]

end PhysicalPnp.IncidenceBag.Work
