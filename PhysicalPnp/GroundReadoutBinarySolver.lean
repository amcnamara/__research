import PhysicalPnp.GroundReadoutBinarySolverTable

/-! Produce an actual Boolean assignment by lifting the solution of each
eliminated table. At the final zero-variable table the live flag is the entire
feasibility condition. -/

namespace PhysicalPnp.GroundReadoutBinarySolver

open GroundReadoutBinary (Clause holds)

def read (v : Vector Bool n) (i : Fin n) := v[i.val]

def cons (b : Bool) (y : Vector Bool n) : Vector Bool (n+1) := Vector.ofFn (Fin.cons b (read y))

@[simp] theorem read_cons (b : Bool) (v : Vector Bool n) : read (cons b v) = Fin.cons b (read v) := by
  funext i
  simp [read,cons]

/-- The left pivot candidate is tried explicitly. Projection guarantees the other
candidate works whenever this one fails and the tail is feasible. -/
def fits (T : Table (n+1)) (b : Bool) (y : Vector Bool n) : Bool :=
  diagonal T b && (List.finRange n).all (fun i => permits T i (read y i) b)

def choose (T : Table (n+1)) (y : Vector Bool n) := if fits T false y then false else true

theorem fits_iff (T : Table (n+1)) (b : Bool) (y : Vector Bool n) :
    fits T b y=true ↔ diagonal T b=true ∧ ∀ i,permits T i (read y i) b=true := by simp [fits]

theorem recover (T : Table (n+1)) (v : Vector Bool n) (tail : Allowed (forget T) (read v)) :
    Allowed T (read (cons (choose T v) v)) := by
  obtain ⟨b,ok⟩ := (forget_iff T _).mp tail
  rw [read_cons]
  by_cases works : fits T false v=true
  · obtain ⟨live,_,_,rest⟩ := (extend_iff ..).mp ok
    obtain ⟨self,edges⟩ := (fits_iff ..).mp works
    rw [choose,if_pos works,extend_iff]
    exact ⟨live,self,edges,rest⟩
  · rw [choose,if_neg works]
    cases b
    · obtain ⟨_,self,edges,_⟩ := (extend_iff ..).mp ok
      exact (works ((fits_iff ..).mpr ⟨self,edges⟩)).elim
    · exact ok

def run : (n : ℕ) → Table n → Option (Vector Bool n)
  | 0,T => if T.live then some #v[] else none
  | n+1,T => (run n (forget T)).map fun v => cons (choose T v) v

theorem run_sound (n : ℕ) (T : Table n) (v : Vector Bool n) (hit : run n T=some v) :
    Allowed T (read v) := by
  induction n with
  | zero =>
    simp only [run] at hit
    split at hit
    next h => exact ⟨h,fun i => Fin.elim0 i⟩
    next => contradiction
  | succ n ih =>
    cases tail : run n (forget T) with
    | none => simp [run,tail] at hit
    | some y =>
      have hit : cons (choose T y) y=v := Option.some.inj (by simpa only [run,tail] using hit)
      subst v
      exact recover T y (ih (forget T) y tail)

theorem run_complete (n : ℕ) (T : Table n) (x : Spin n) (hx : Allowed T x) : ∃ v,run n T=some v := by
  induction n with
  | zero => exact ⟨#v[],by simp only [run,hx.1,if_true]⟩
  | succ n ih =>
    have tail : Allowed (forget T) (Fin.tail x) :=
      (forget_iff T _).mpr ⟨x 0,by simpa only [Fin.cons_self_tail] using hx⟩
    obtain ⟨v,hv⟩ := ih (forget T) (Fin.tail x) tail
    exact ⟨cons (choose T v) v,by simp [run,hv]⟩

def solve (cs : List (Clause n)) : Option (Vector Bool n) := run n (compile cs)

theorem sound (cs : List (Clause n)) (v : Vector Bool n) (hit : solve cs=some v) :
    holds cs (fun i => v[i.val]) := (compile_iff ..).mp (run_sound n _ v hit)

theorem complete (cs : List (Clause n)) :
    (∃ v,solve cs=some v) ↔ ∃ x,holds cs x := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨read v,sound cs v h⟩
  · rintro ⟨x,h⟩
    exact run_complete n (compile cs) x ((compile_iff ..).mpr h)

theorem none_iff (cs : List (Clause n)) : solve cs=none ↔ ¬∃ x,holds cs x := by
  rw [← complete]
  cases solve cs <;> simp

/-- Empty lists, one-site clauses and repeated contradictory pins exercise
the solver through the same entry point as larger residual graphs. -/
theorem empty_variables : solve ([] : List (Clause 0)) = some #v[] := by decide +kernel

theorem contradictory_pins : solve ([((0,false),(0,false)),((0,true),(0,true)),((0,true),(0,true))] :
    List (Clause 1))=none := by decide +kernel

end PhysicalPnp.GroundReadoutBinarySolver
