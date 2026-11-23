import PhysicalPnp.Transmission
import Mathlib.Tactic.Ring

/-! Minimum-weight binary syndrome decoding. A row is an eager vector with
one option per syndrome. Its two predecessor cells have already been computed.
A candidate stores a natural cost and a persistent list of decisions. -/
namespace PhysicalPnp.ParityMinimum

abbrev Bits (n : ℕ) := Fin n→Bool

def zero (n : ℕ) : Bits n := fun _=>false
def add (x y : Bits n) : Bits n := fun i=>x i ^^ y i
def unit (i : Fin n) : Bits n := fun j=>decide (j=i)

def syndrome : {t : ℕ} → (Fin t→Bits k) → Bits t → Bits k
  | 0,_,_ => zero k
  | _+1,column,e =>
    let tail := syndrome (Fin.tail column) (Fin.tail e)
    if e 0 then add (column 0) tail else tail

def cost (weight : Fin t→ℕ) (e : Bits t) := ∑ i, if e i then weight i else 0

theorem cost_eq_sum (weight : Fin t→ℕ) (e : Bits t) :
    cost weight e=∑ i,if e i then weight i else 0 := rfl

structure Result (t : ℕ) where
  cost : ℕ
  bits : List Bool
  length_eq : bits.length=t
  deriving DecidableEq

def Result.read (r : Result t) (i : Fin t) := r.bits[i.val]'(by rw [r.length_eq]; exact i.isLt)

def Result.prefix (b : Bool) (w : ℕ) (r : Result t) : Result (t+1) :=
  ⟨(if b then w else 0)+r.cost,b::r.bits,by simp [r.length_eq]⟩

@[simp] theorem Result.read_prefix (b : Bool) (w : ℕ) (r : Result t) :
    (r.prefix b w).read=Fin.cons b r.read := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

def better (left right : Option (Result t)) : Option (Result t) :=
  match left,right with
  | none,r => r
  | l,none => l
  | some a,some b => if a.cost≤b.cost then some a else some b

abbrev Table (k t : ℕ) := Vector (Option (Result t)) (2^k)

def lookup (T : Table k t) (s : Bits k) : Option (Result t) :=
  T[(Transmission.wordIndex k s).val]

def base (k : ℕ) : Table k 0 :=
  let empty := Transmission.wordIndex k (zero k)
  Vector.ofFn (fun i=>if i=empty then some ⟨0,[],rfl⟩ else none)

/-- Cache all bits of the current column. Each successor cell reads exactly
the no-take and take predecessor addresses, with ties going to no-take. -/
def next (T : Table k t) (column : Bits k) (w : ℕ) : Table k (t+1) :=
  let stored := Vector.ofFn column
  Vector.ofFn fun address=>
    let s := (Transmission.wordIndex k).symm address
    let predecessor := add (fun i=>stored[i.val]) s
    better (T[address.val].map (Result.prefix false w))
      ((lookup T predecessor).map (Result.prefix true w))

theorem lookup_base (s : Bits k) :
    lookup (base k) s=if s=zero k then some ⟨0,[],rfl⟩ else none := by
  simp [lookup,base]

theorem lookup_next (T : Table k t) (c : Bits k) (w : ℕ) (s : Bits k) :
    lookup (next T c w) s=better ((lookup T s).map (Result.prefix false w))
      ((lookup T (add c s)).map (Result.prefix true w)) := by
  simp [next,lookup]

structure Bank (k t : ℕ) where
  table : Table k t
  entries : ℕ
  transitions : ℕ

/-- The bank retains the final row. Counters include every materialized row,
starting with the row for zero items. -/
def build (k : ℕ) : (t : ℕ) → (Fin t→Bits k) → (Fin t→ℕ) → Bank k t
  | 0,_,_ =>
    let row := base k
    ⟨row,row.toArray.size,0⟩
  | t+1,c,w =>
    let prev := build k t (Fin.tail c) (Fin.tail w)
    let row := next prev.table (c 0) (w 0)
    ⟨row,prev.entries+row.toArray.size,prev.transitions+2*row.toArray.size⟩

def decode (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) : Option (Result t) :=
  lookup (build k t column weight).table target

theorem counts (column : Fin t→Bits k) (weight : Fin t→ℕ) :
    let bank := build k t column weight
    bank.entries=(t+1)*2^k ∧ bank.transitions=2*t*2^k := by
  induction t with
  | zero => simp [build]
  | succ t ih =>
    obtain ⟨entries,transitions⟩ := ih (Fin.tail column) (Fin.tail weight)
    simp only [build,Vector.size_toArray,entries,transitions]
    constructor <;> ring

end PhysicalPnp.ParityMinimum
