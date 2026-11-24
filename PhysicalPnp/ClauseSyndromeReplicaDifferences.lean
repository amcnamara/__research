import PhysicalPnp.ClauseSyndromeReplica

/-! An integer finite-difference table for geometric moments. Computing a
table reads each supplied moment once and shortens the row at every pass. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Differences

variable {R : Type*} [CommRing R]
abbrev Seq (R : Type*) := ℕ→R

def step (a : R) (f : Seq R) (j : ℕ) := a*f j-f (j+1)

def reduce : List R→Seq R→Seq R
  | [],f=>f
  | a::as,f=>reduce as (step a f)

theorem geometric (ns : List R) (b q : R) (i : ℕ) :
    reduce ns (fun j=>b*q^j) i=(ns.map (fun a=>a-q)).prod*b*q^i := by
  induction ns generalizing b with
  | nil=>simp [reduce]
  | cons a as ih=>
    have one : step a (fun j=>b*q^j)=fun j=>(a-q)*b*q^j := by
      funext j; simp only [step,pow_succ]; ring
    rw [reduce,one,ih]; simp only [List.map_cons,List.prod_cons]; ring

theorem scale (ns : List R) (b : R) (f : Seq R) (i : ℕ) :
    reduce ns (fun j=>b*f j) i=b*reduce ns f i := by
  induction ns generalizing f with
  | nil=>rfl
  | cons a as ih=>
    have one : step a (fun j=>b*f j)=fun j=>b*step a f j := by funext j; unfold step; ring
    simp only [reduce,one,ih]

theorem difference (ns : List R) (f g : Seq R) (i : ℕ) :
    reduce ns (fun j=>f j-g j) i=reduce ns f i-reduce ns g i := by
  induction ns generalizing f g with
  | nil=>rfl
  | cons a as ih=>
    have one : step a (fun j=>f j-g j)=fun j=>step a f j-step a g j := by
      funext j; unfold step; ring
    simp only [reduce,one,ih]

theorem sum (ns : List R) (s : Finset α) (f : α→Seq R) (i : ℕ) :
    reduce ns (fun j=>∑x∈s,f x j) i=∑x∈s,reduce ns (f x) i := by
  induction ns generalizing f with
  | nil=>rfl
  | cons a as ih=>
    have one : step a (fun j=>∑x∈s,f x j)=fun j=>∑x∈s,step a (f x) j := by
      funext j; simp [step,Finset.mul_sum,Finset.sum_sub_distrib]
    simp only [reduce,one,ih]

def spike (b : R) : Seq R | 0=>b | _+1=>0

theorem leading (ns : List R) (b : R) (i : ℕ) : reduce ns (spike b) i=spike (ns.prod*b) i := by
  induction ns generalizing b with
  | nil=>simp [reduce]
  | cons a as ih=>
    have one : step a (spike b)=spike (a*b) := by funext j; cases j <;> simp [step,spike]
    rw [reduce,one,ih,List.prod_cons]
    congr 1; ring

def window (f : Seq R) : ℕ→ℕ→List R
  | 0,_=>[]
  | n+1,i=>f i::window f n (i+1)

def narrow (a : R) : List R→List R
  | u::v::vs=>(a*u-v)::narrow a (v::vs)
  | _=>[]

def sweep : List R→List R→List R
  | [],row=>row
  | a::as,row=>sweep as (narrow a row)

theorem narrow_window (a : R) (f : Seq R) (n i : ℕ) :
    narrow a (window f (n+1) i)=window (step a f) n i := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>change _::narrow a (window f (n+1) (i+1))=_::_; rw [ih]; rfl

theorem sweep_window (ns : List R) (f : Seq R) (n i : ℕ) :
    sweep ns (window f (n+ns.length) i)=window (reduce ns f) n i := by
  induction ns generalizing f with
  | nil=>rfl
  | cons a as ih=>rw [sweep,List.length_cons,Nat.add_succ,narrow_window,ih,reduce]

omit [CommRing R] in
theorem window_length (f : Seq R) (n i : ℕ) : (window f n i).length=n := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>simp [window,ih]

theorem narrow_length (a : R) (row : List R) : (narrow a row).length=row.length-1 := by
  induction row with
  | nil=>rfl
  | cons u us ih=>cases us <;> simp_all [narrow]

/-- One multiplication and one subtraction for each new entry. -/
def updates : List R→List R→ℕ
  | [],_=>0
  | a::as,row=>
    let next:=narrow a row
    next.length+updates as next

theorem work (ns : List R) (row : List R) (size : row.length=ns.length+1) :
    2*updates ns row=ns.length*(ns.length+1) := by
  induction ns generalizing row with
  | nil=>simp [updates]
  | cons a as ih=>
    have size' : (narrow a row).length=as.length+1 := by simp [narrow_length,size]
    rw [updates,Nat.mul_add,ih _ size',size',List.length_cons]; ring

end PhysicalPnp.ClauseSyndrome.Replica.Differences
