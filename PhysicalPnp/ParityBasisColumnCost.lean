import PhysicalPnp.ParityBasisCost

/-! Dense word probes, bit operations and output writes for applying a
compiled elimination plan. Each residual and intermediate syndrome is an
eager vector. Array indexing and finite-address arithmetic are outside the
bit-operation count. -/
namespace PhysicalPnp.ParityBasis.Dense

def read (x : Bits t) : Word t := fun i=>x[i.val]

@[simp] theorem read_ofFn (x : Word t) : read (Vector.ofFn x)=x := by funext i; simp [read]

def dropHead (x : Bits (t+1)) : Bits t :=
  Vector.ofFn (fun i : Fin t=>x[i.succ.val])

def moveHead (m : Bits t) (x : Bits (t+1)) : Bits t :=
  let b := x[0]
  Vector.ofFn (fun i : Fin t=> x[i.succ.val] ^^ (m[i.val] && b))

def prepend (b : Bool) (x : Bits t) : Bits (t+1) := Vector.ofFn (Fin.cons b (read x))

@[simp] theorem read_dropHead (x : Bits (t+1)) : read (dropHead x)=Fin.tail (read x) := by
  funext i; simp [read,dropHead,Fin.tail]

@[simp] theorem read_moveHead (m : Bits t) (x : Bits (t+1)) : read (moveHead m x)=residual m (read x) := by
  funext i; simp [read,moveHead,residual,Fin.tail]

@[simp] theorem read_prepend (b : Bool) (x : Bits t) : read (prepend b x)=Fin.cons b (read x) := by
  funext i; simp [read,prepend]

structure Run (r : ℕ) where
  value : Bits r
  work : ℕ

/-- A pivot reads the head once and uses two reads, two Boolean gates and a
write per tail site. A check copies both the input tail and the output. -/
def run : (P : Plan n t) → Bits t → Run P.checks
  | .done,_ => ⟨#v[],0⟩
  | .check (t:=t) P,x =>
    let next := run P (dropHead x)
    ⟨prepend x[0] next.value,next.work+2*t+2*(P.checks+1)⟩
  | .pivot (t:=t) _ _ m P,x =>
    let next := run P (moveHead m x)
    ⟨next.value,next.work+5*t+1⟩

theorem run_eq (P : Plan n t) (x : Bits t) : read (run P x).value=P.syndrome (read x) := by
  induction P with
  | done => funext i; exact Fin.elim0 (i : Fin 0)
  | check P ih =>
    change read (prepend x[0] (run P (dropHead x)).value)=Fin.cons _ _
    rw [read_prepend,ih,read_dropHead]
    rfl
  | pivot i s m P ih =>
    change read (run P (moveHead m x)).value=P.syndrome _
    rw [ih,read_moveHead]

theorem run_work (P : Plan n t) (x : Bits t) : (run P x).work≤5*t^2 := by
  induction P with
  | done => simp [run]
  | @check t P ih =>
    have bound := ih (dropHead x)
    have size := P.checks_add_rank
    change (run P (dropHead x)).work+2*t+2*(P.checks+1) ≤ _
    nlinarith
  | @pivot t i s m P ih =>
    have bound := ih (moveHead m x)
    change (run P (moveHead m x)).work+5*t+1 ≤ _
    nlinarith

structure Columns (k t : ℕ) where
  table : Vector (Bits k) t
  work : ℕ

/-- Build each unit input in t coordinate writes and comparisons. The
output vectors are reused directly in the array of columns. -/
def columns (P : Plan n t) : Columns P.checks t :=
  let jobs := Vector.ofFn (fun i : Fin t=>run P (Vector.ofFn (unit i)))
  ⟨jobs.map Run.value,(jobs.toList.map Run.work).sum + 2*t*t⟩

theorem columns_eq (P : Plan n t) : (columns P).table=P.columnTable := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let u : Fin t := ⟨i,hi⟩
  let q : Fin P.checks := ⟨j,hj⟩
  have h := congrFun (run_eq P (Vector.ofFn (unit u))) q
  rw [read_ofFn] at h
  simpa [columns,Plan.columnTable,Plan.columns,read,u,q] using h

theorem columns_work (P : Plan n t) : (columns P).work ≤ t*(5*t^2+2*t) := by
  let job := fun i : Fin t=>run P (Vector.ofFn (unit i))
  have each : ∀ i,(job i).work≤5*t^2 := fun i=>run_work P _
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  change ((Vector.ofFn job).toList.map Run.work).sum+2*t*t≤_
  simp only [Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  simpa [mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    Nat.add_le_add_right total (2*t*t)

/-- Back substitution charges the same residual construction. It also
charges one bit probe and one accumulator step per support entry, the head
read, the repairing XOR and the updated vector slot. -/
def back : (P : Plan n t) → Bits t → Run n
  | .done,_ => ⟨Vector.replicate n false,n⟩
  | .check (t:=t) P,x =>
    let next := back P (dropHead x)
    ⟨next.value,next.work+2*t⟩
  | .pivot (t:=t) i s m P,x =>
    let next := back P (moveHead m x)
    let b := x[0] ^^ parity s (read next.value)
    ⟨next.value.set i.val b,next.work+5*t+1+2*s.card+3⟩

theorem back_eq (P : Plan n t) (x : Bits t) : (back P x).value=P.recoverVector (read x) := by
  induction P with
  | done => rfl
  | check P ih => simp only [back,Plan.recoverVector,ih,read_dropHead]
  | pivot p s m P ih => simp only [back,Plan.recoverVector,ih,read_moveHead]; rfl

theorem back_work (P : Plan n t) (x : Bits t) :
    (back P x).work≤n+5*t^2+(2*n+4)*t := by
  induction P with
  | done => simp [back]
  | @check t P ih =>
    have bound := ih (dropHead x)
    change (back P (dropHead x)).work+2*t≤_
    nlinarith
  | @pivot t p s m P ih =>
    have bound := ih (moveHead m x)
    have size : s.card≤n := by simpa using Finset.card_le_univ s
    change (back P (moveHead m x)).work+5*t+1+2*s.card+3≤_
    nlinarith

end PhysicalPnp.ParityBasis.Dense
