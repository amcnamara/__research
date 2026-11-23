import PhysicalPnp.ClauseWalshCharacters

/-! Elimination traces for parity measurements. Zero rows supply consistency
checks. Pivot rows supply free image coordinates. Every row transformation
is reversible on the target word. -/
namespace PhysicalPnp.ParityBasis

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Word (t : ℕ) := Fin t → Bool
abbrev parity (s : Row n) (x : Word n) := ClauseWalsh.parity s x

def zero (t : ℕ) : Word t := fun _=>false
def add (x y : Word t) : Word t := fun i=>x i ^^ y i
def unit (i : Fin t) : Word t := fun j=>decide (j=i)
def active (y : Word t) : Row t := Finset.univ.filter (fun i=>y i)

/-- Read one coordinate of the reversible row update. In particular,
reading a packed word follows one tail coordinate at each pivot. -/
def twist (mask : Vector Bool t) (b : Bool) (y : Word t) : Word t :=
  let v := Vector.ofFn (fun i : Fin t=>y i ^^ (mask[i.val] && b))
  fun i=>v[i.val]

@[simp] theorem twist_apply (mask : Vector Bool t) (b : Bool) (y : Word t) (i : Fin t) :
    twist mask b y i = (y i ^^ (mask[i.val] && b)) := by simp [twist]

private def twistAt (mask : Vector Bool t) (b : Bool) (y : Word t) (i : Fin t) :=
  y i ^^ (mask[i.val] && b)

@[csimp] private theorem twist_eq_pointwise : @twist=@twistAt := by
  funext t m b y i; exact twist_apply m b y i

private theorem undo (x m b : Bool) : ((x ^^ (m && b)) ^^ (m && b))=x := by
  cases x <;> cases m <;> cases b <;> rfl

@[simp] theorem twist_twice (mask : Vector Bool t) (b : Bool) (y : Word t) :
    twist mask b (twist mask b y)=y := by funext i; simp only [twist_apply,undo]

def residual (m : Vector Bool t) (y : Word (t+1)) := twist m (y 0) (Fin.tail y)

/-- Store the complete active right-hand side before the next pivot.
The head is read once, independently of later uses of the output. -/
def residualVector (m : Vector Bool t) (y : Word (t+1)) : Vector Bool t :=
  let head := y 0
  Vector.ofFn (fun i : Fin t=>y i.succ ^^ (m[i.val] && head))

@[simp] theorem read_residualVector (m : Vector Bool t) (y : Word (t+1)) :
    (fun i : Fin t=>(residualVector m y)[i.val])=residual m y := by
  funext i; simp [residualVector,residual,Fin.tail]

private theorem linbit (a b m x y : Bool) :
    ((x ^^ y) ^^ (m && (a ^^ b))) = ((x ^^ (m && a)) ^^ (y ^^ (m && b))) := by
  cases a <;> cases b <;> cases m <;> cases x <;> cases y <;> rfl

theorem residual_add (m : Vector Bool t) (x y : Word (t+1)) :
    residual m (add x y) = add (residual m x) (residual m y) := by
  funext i
  simpa [residual,add,Fin.tail] using linbit (x 0) (y 0) m[i.val] (x i.succ) (y i.succ)

inductive Plan (n : ℕ) : ℕ → Type
  | done : Plan n 0
  | check {t : ℕ} (rest : Plan n t) : Plan n (t+1)
  | pivot {t : ℕ} (site : Fin n) (others : Row n) (mask : Vector Bool t) (rest : Plan n t) : Plan n (t+1)

namespace Plan

def rank : Plan n t → ℕ
  | .done => 0
  | .check rest => rest.rank
  | .pivot _ _ _ rest => rest.rank+1

def checks : Plan n t → ℕ
  | .done => 0
  | .check rest => rest.checks+1
  | .pivot _ _ _ rest => rest.checks

theorem checks_add_rank (P : Plan n t) : P.checks+P.rank=t := by
  induction P <;> simp [checks,rank, *] <;> omega

def syndrome : (P : Plan n t) → Word t → Word P.checks
  | .done,_ => Fin.elim0
  | .check rest,y => Fin.cons (y 0) (rest.syndrome (Fin.tail y))
  | .pivot _ _ m rest,y => rest.syndrome (residual m y)

def parameters : (P : Plan n t) → Word t → Word P.rank
  | .done,_ => Fin.elim0
  | .check rest,y => rest.parameters (Fin.tail y)
  | .pivot _ _ m rest,y => Fin.cons (y 0) (rest.parameters (residual m y))

private def prependBit (b : Bool) (v : Vector Bool t) : Vector Bool (t+1) :=
  Vector.ofFn (Fin.cons b (fun i : Fin t=>v[i.val]))

@[simp] private theorem read_prependBit (b : Bool) (v : Vector Bool t) :
    (fun i : Fin (t+1)=>(prependBit b v)[i.val])=Fin.cons b (fun i : Fin t=>v[i.val]) := by
  funext i; simp [prependBit]

def syndromeVector : (P : Plan n t) → Word t → Vector Bool P.checks
  | .done,_ => #v[]
  | .check rest,y => prependBit (y 0) (rest.syndromeVector (Fin.tail y))
  | .pivot _ _ m rest,y =>
    let v := residualVector m y
    rest.syndromeVector (fun i=>v[i.val])

theorem read_syndromeVector (P : Plan n t) (y : Word t) :
    (fun i : Fin P.checks=>(P.syndromeVector y)[i.val])=P.syndrome y := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check P ih =>
    change (fun i : Fin (P.checks+1)=>(prependBit (y 0) (P.syndromeVector (Fin.tail y)))[i.val])=_
    rw [read_prependBit,ih]; rfl
  | pivot p s m P ih =>
    change (fun i : Fin P.checks=>(P.syndromeVector (fun j=>(residualVector m y)[j.val]))[i.val])=_
    rw [ih,read_residualVector]; rfl

private def eagerSyndrome (P : Plan n t) (y : Word t) : Word P.checks :=
  let v := P.syndromeVector y
  fun i=>v[i.val]

@[csimp] private theorem syndrome_eq_eager : @syndrome=@eagerSyndrome := by
  funext n t P y; exact (read_syndromeVector P y).symm

def parameterVector : (P : Plan n t) → Word t → Vector Bool P.rank
  | .done,_ => #v[]
  | .check rest,y => rest.parameterVector (Fin.tail y)
  | .pivot _ _ m rest,y =>
    let v := residualVector m y
    prependBit (y 0) (rest.parameterVector (fun i=>v[i.val]))

theorem read_parameterVector (P : Plan n t) (y : Word t) :
    (fun i : Fin P.rank=>(P.parameterVector y)[i.val])=P.parameters y := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check P ih => exact ih _
  | pivot p s m P ih =>
    change (fun i : Fin (P.rank+1)=>(prependBit (y 0) (P.parameterVector (fun j=>(residualVector m y)[j.val])))[i.val])=_
    rw [read_prependBit,ih,read_residualVector]; rfl

private def eagerParameters (P : Plan n t) (y : Word t) := (P.parameterVector y).get

@[csimp] private theorem parameters_eq_eager : @parameters=@eagerParameters := by
  funext n t P y; exact (P.read_parameterVector y).symm

/-- Invert all row operations on arbitrary independent parameter and syndrome bits. -/
def pack : (P : Plan n t) → Word P.rank → Word P.checks → Word t
  | .done,_,_ => Fin.elim0
  | .check rest,z,s => Fin.cons (s (0 : Fin (rest.checks+1))) (rest.pack z (Fin.tail s))
  | .pivot _ _ m rest,z,s => Fin.cons (z (0 : Fin (rest.rank+1)))
      (twist m (z (0 : Fin (rest.rank+1))) (rest.pack (Fin.tail z) s))

def packVector : (P : Plan n t) → Word P.rank → Word P.checks → Vector Bool t
  | .done,_,_ => #v[]
  | .check rest,z,s => prependBit (s (0 : Fin (rest.checks+1))) (rest.packVector z (Fin.tail s))
  | .pivot _ _ m rest,z,s =>
    let b := z (0 : Fin (rest.rank+1))
    let v := rest.packVector (Fin.tail z) s
    prependBit b (Vector.ofFn (fun i=>v[i.val] ^^ (m[i.val] && b)))

theorem read_packVector (P : Plan n t) (z : Word P.rank) (s : Word P.checks) :
    (fun i : Fin t=>(P.packVector z s)[i.val])=P.pack z s := by
  induction P with
  | done => funext i; exact Fin.elim0 i
  | check P ih =>
    simp only [packVector,read_prependBit,ih,pack]
  | pivot p r m P ih =>
    simp only [packVector,read_prependBit,pack]
    apply congrArg (Fin.cons _)
    funext i
    rw [←ih]
    simp

private def eagerPack (P : Plan n t) (z : Word P.rank) (s : Word P.checks) := (P.packVector z s).get

@[csimp] private theorem pack_eq_eager : @pack=@eagerPack := by
  funext n t P z s; exact (P.read_packVector z s).symm

@[simp] theorem residual_pack (m : Vector Bool t) (b : Bool) (x : Word t) :
    residual m (Fin.cons b (twist m b x))=x := by simp [residual]

@[simp] theorem parameters_pack (P : Plan n t) (z : Word P.rank) (s : Word P.checks) :
    P.parameters (P.pack z s)=z := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check rest ih => simp [parameters,pack,ih]
  | pivot i r m rest ih => simp [parameters,pack,ih,Fin.cons_self_tail]

@[simp] theorem syndrome_pack (P : Plan n t) (z : Word P.rank) (s : Word P.checks) :
    P.syndrome (P.pack z s)=s := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check rest ih => simp [syndrome,pack,ih,Fin.cons_self_tail]
  | pivot i r m rest ih => simp [syndrome,pack,ih]

@[simp] theorem pack_parts (P : Plan n t) (y : Word t) : P.pack (P.parameters y) (P.syndrome y)=y := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check rest ih => simp [pack,parameters,syndrome,ih,Fin.cons_self_tail]
  | pivot i r m rest ih => simp [pack,parameters,syndrome,ih,residual,Fin.cons_self_tail]

def split (P : Plan n t) : Word t ≃ Word P.rank × Word P.checks where
  toFun y := (P.parameters y,P.syndrome y)
  invFun zs := P.pack zs.1 zs.2
  left_inv := P.pack_parts
  right_inv zs := by simp

theorem independent_checks (P : Plan n t) : Function.Surjective P.syndrome :=
  fun s=>⟨P.pack (zero _) s,P.syndrome_pack _ _⟩

theorem syndrome_add (P : Plan n t) (x y : Word t) :
    P.syndrome (add x y) = add (P.syndrome x) (P.syndrome y) := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check rest ih =>
    funext j
    refine Fin.cases ?_ (fun k=>?_) j
    · rfl
    · exact congrFun (ih (Fin.tail x) (Fin.tail y)) k
  | pivot _ _ m rest ih => simp only [syndrome,residual_add,ih]

@[simp] theorem syndrome_zero (P : Plan n t) : P.syndrome (zero t)=zero P.checks := by
  have eq : add (zero t) (zero t)=zero t := by rfl
  have h := P.syndrome_add (zero t) (zero t)
  rw [eq] at h
  funext i
  have e := congrFun h i
  simpa [add,zero] using e

def columns (P : Plan n t) (i : Fin t) : Word P.checks := P.syndrome (unit i)

private def indicator (s : Row t) : Word t := fun i=>decide (i∈s)

private theorem sum_columns (P : Plan n t) (s : Row t) (j : Fin P.checks) :
    P.syndrome (indicator s) j = parity s (fun i=>P.columns i j) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : indicator (∅ : Row t)=zero t := by funext i; simp [indicator,zero]
    rw [e,P.syndrome_zero]
    simp [zero,parity]
  | @insert i s fresh ih =>
    have decompose : indicator (insert i s)=add (unit i) (indicator s) := by
      funext k
      by_cases h : k=i
      · subst k; simp [indicator,add,unit,fresh]
      · simp [indicator,add,unit,h]
    rw [decompose,P.syndrome_add]
    change (P.syndrome (unit i) j ^^ P.syndrome (indicator s) j) = ClauseWalsh.parity _ _
    rw [ClauseWalsh.parity_insert i s fresh,ih]
    rfl

theorem syndrome_columns (P : Plan n t) (y : Word t) :
    P.syndrome y = fun j => parity (active y) (fun i=>P.columns i j) := by
  have rep : indicator (active y)=y := by funext i; simp [indicator,active]
  funext j
  simpa only [rep] using sum_columns P (active y) j

end Plan
end PhysicalPnp.ParityBasis
