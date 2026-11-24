import PhysicalPnp.IncidenceBag

/-! Two growing incidence charts with no live variables at their displayed
boundary. In the first, a private bit hits one new clause or none. In the
second, its two polarities hit opposite members of a fresh clause pair.
All choices are implemented by the literal/forget operations of the reader. -/

namespace PhysicalPnp.IncidenceBag.Examples

def allHit (n : ℕ) : Bits n := fun _=>true

private theorem mark_front (f : Bits c) (b : Bool) :
    mark (consBit false f) 0 b=consBit b f := by
  funext j
  cases j using Fin.cases with
  | zero=>simp [mark]
  | succ i=>simp [mark,consBit,Function.update_of_ne (Fin.succ_ne_zero i)]

private theorem mark_in_tail (a hit : Bool) (f : Bits c) (i : Fin c) :
    mark (consBit a f) i.succ hit=consBit a (mark f i hit) := by
  funext j
  cases j using Fin.cases with
  | zero=>simp [mark,consBit,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  | succ j=>
    by_cases same : j=i
    · subst j; simp [mark,consBit]
    · simp [mark,consBit,same,Function.update_of_ne]

def single (t : Tree 0 c) : Tree 0 (c+1) :=
  .forgetVar (.literal 0 0 true (.newVar (.newClause t)))

def permissive : (k : ℕ)→Tree 0 k
  | 0=>.leaf
  | k+1=>single (permissive k)

private theorem single_eval (t : Tree 0 c) (a : Bits 0) (b : Bool) (w : t.Witness) :
    (single t).evaluate a (b,w)=((t.evaluate a w).1,consBit b (t.evaluate a w).2) := by
  simp [single,Tree.evaluate,mark_front]

def permitWitness : (k : ℕ)→Bits k→(permissive k).Witness
  | 0,_=>()
  | k+1,f=>(f 0,permitWitness k (tailBits f))

theorem every_pattern (k : ℕ) (f : Bits k) (a : Bits 0) :
    (permissive k).evaluate a (permitWitness k f)=(true,f) := by
  induction k with
  | zero=>exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ k ih=>simp [permissive,permitWitness,single_eval,ih (tailBits f)]

theorem permissive_table (k : ℕ) : (permissive k).table=Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨a,f⟩
  exact (row_iff ..).mpr ⟨_,every_pattern k f a⟩

theorem permissive_count (k : ℕ) : (permissive k).table.card=2^k := by
  simp [permissive_table,Row,Bits]

/-- Clause slots come in successive pairs; this recursive index gives
`(slots k)+2` definitionally when the two new clauses are introduced. -/
def slots : ℕ→ℕ
  | 0=>0
  | k+1=>slots k+2

theorem slots_eq (k : ℕ) : slots k=2*k := by induction k <;> simp_all [slots,Nat.mul_succ]

def double (t : Tree 0 c) : Tree 0 (c+2) :=
  .forgetVar (.literal 0 (Fin.succ 0) false (.literal 0 0 true (.newVar (.newClause (.newClause t)))))

def opposed : (k : ℕ)→Tree 0 (slots k)
  | 0=>.leaf
  | k+1=>double (opposed k)

private theorem double_eval (t : Tree 0 c) (a : Bits 0) (b : Bool) (w : t.Witness) :
    (double t).evaluate a (b,w)=((t.evaluate a w).1,consBit b (consBit (!b) (t.evaluate a w).2)) := by
  simp [double,Tree.evaluate,mark_front]
  change mark _ (Fin.succ (0 : Fin (c+1))) (!b)=_
  rw [mark_in_tail,mark_front]

def pattern : (k : ℕ)→Bits k→Bits (slots k)
  | 0,_=>nilBits
  | k+1,x=>consBit (x 0) (consBit (!(x 0)) (pattern k (tailBits x)))

def opposeWitness : (k : ℕ)→Bits k→(opposed k).Witness
  | 0,_=>()
  | k+1,x=>(x 0,opposeWitness k (tailBits x))

def privateChoice : (k : ℕ)→(opposed k).Witness→Bits k
  | 0,_=>nilBits
  | k+1,w=>consBit w.1 (privateChoice k w.2)

theorem read_choice (k : ℕ) (a : Bits 0) (w : (opposed k).Witness) :
    (opposed k).evaluate a w=(true,pattern k (privateChoice k w)) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    obtain ⟨b,w⟩:=w
    change (double (opposed k)).evaluate a (b,w)=_
    rw [double_eval,ih w]
    rfl

theorem chosen (k : ℕ) (x : Bits k) : privateChoice k (opposeWitness k x)=x := by
  induction k with
  | zero=>exact Subsingleton.elim _ _
  | succ k ih=>simp [privateChoice,opposeWitness,ih (tailBits x)]

theorem pattern_iff (k : ℕ) (a : Bits 0) (f : Bits (slots k)) :
    (a,f)∈(opposed k).table ↔ ∃x : Bits k,f=pattern k x := by
  rw [row_iff]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,congrArg Prod.snd (hw.symm.trans (read_choice k a w))⟩
  · rintro ⟨x,rfl⟩
    exact ⟨opposeWitness k x,by rw [read_choice,chosen]⟩

theorem pattern_rigid (k : ℕ) (x y : Bits k)
    (included : ∀i,pattern k x i=true→pattern k y i=true) : x=y := by
  induction k with
  | zero=>exact Subsingleton.elim _ _
  | succ k ih=>
    have pos : x 0=true→y 0=true := included (0 : Fin (slots k+2))
    have neg : (!(x 0))=true→(!(y 0))=true := included ((0 : Fin (slots k+1)).succ)
    have first : x 0=y 0 := by cases hx:x 0 <;> cases hy:y 0 <;> simp_all
    have rest:=ih (tailBits x) (tailBits y) (fun i=>included i.succ.succ)
    exact (cons_tail x).symm.trans ((congrArg₂ consBit first rest).trans (cons_tail y))

def rows (k : ℕ) := (Finset.univ : Finset (Bits k)).image (fun x=>(nilBits,pattern k x))

theorem opposed_table (k : ℕ) : (opposed k).table=rows k := by
  ext r
  rcases r with ⟨a,f⟩
  rw [pattern_iff]
  have trivialBits : a=nilBits := Subsingleton.elim _ _
  subst a
  simp [rows,eq_comm]

theorem opposed_count (k : ℕ) : (opposed k).table.card=2^k := by
  have injective : Function.Injective (fun x : Bits k=>(nilBits,pattern k x)) := by
    intro x y equal
    have e:=congrArg Prod.snd equal
    exact pattern_rigid k x y (fun i=>by rw [show pattern k x=pattern k y from e]; exact id)
  rw [opposed_table,rows,Finset.card_image_of_injective _ injective]
  simp [Bits]

end PhysicalPnp.IncidenceBag.Examples
