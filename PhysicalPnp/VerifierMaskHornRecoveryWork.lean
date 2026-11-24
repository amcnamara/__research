import PhysicalPnp.VerifierMaskHornRecoveryDense

/-! End-to-end record operations for a densely numbered Horn deletion
certificate. The meter counts addressed Boolean reads/writes, sign tests
and traversed list records, and allows a full vector copy per update.
Supplying the orientation takes one lookup per dense name. -/
namespace PhysicalPnp.VerifierMaskHornRecovery

open Std.Sat
open ClauseEnergyPolynomial (Meter)
open ClauseRepairRawWork (check check_spec)
open private checked later get_fn from PhysicalPnp.VerifierMaskHornRecovery
open private bits from PhysicalPnp.HistoryHornSolver

private def makeRow (mask o p : Bits n) : CNF.Clause (Fin n)→Meter (Option (CNF.Clause (Fin n)))
  | []=>⟨some [],1⟩
  | (i,b)::c=>
    if mask i && (p i == b) then ⟨none,4⟩ else
      let tail:=makeRow mask o p c
      ⟨if mask i then tail.value else tail.value.map ((i,b == o i)::·),tail.work+5⟩

private theorem row_spec (mask o p : Bits n) (c : CNF.Clause (Fin n)) :
    (makeRow mask o p c).value=(if hit mask p c then none else some (renamed mask o c)) ∧
    (makeRow mask o p c).work≤5*c.length+1 := by
  induction c with
  | nil=>exact ⟨rfl,Nat.le_refl 1⟩
  | cons l c ih=>
    obtain ⟨i,b⟩:=l
    cases hm : mask i <;> cases hp : (p i == b) <;> cases hc : hit mask p c <;>
      simp_all [makeRow,hit,renamed,Nat.mul_succ] <;> try omega
    all_goals split <;> simp_all

private def make (mask o p : Bits n) : CNF (Fin n)→Meter (CNF (Fin n))
  | []=>⟨[],1⟩
  | c::cs=>
    let row:=makeRow mask o p c
    let tail:=make mask o p cs
    ⟨match row.value with | none=>tail.value | some r=>r::tail.value,row.work+tail.work+1⟩

private theorem make_spec (mask o p : Bits n) (F : CNF (Fin n)) :
    (make mask o p F).value=residual F mask o p ∧
    (make mask o p F).work≤5*LocalCNF.records F+1 := by
  induction F with
  | nil=>exact ⟨rfl,Nat.le_refl 1⟩
  | cons c cs ih=>
    have head:=row_spec mask o p c
    cases hc : hit mask p c <;> simp only [make,head.1,hc,Bool.false_eq_true,if_false,if_true,ih.1,
      residual,List.filter_cons,Bool.not_false,Bool.not_true,List.map_cons,true_and] <;>
      change _≤5*(1+c.length+LocalCNF.records cs)+1 <;> omega

/-- Charge for transforming the file, running at most n+1 propagation passes,
restoring the assignment and rechecking the unmodified public file. -/
def branchBudget (n R : ℕ) := (n+1)*(3*R+n+5)+7*R+6*n+8

def branchMeter (F : CNF (Fin n)) (mask o p : Bits n) : Meter (Option (Vector Bool n)) :=
  let file:=make mask o p F
  let run:=Dense.propagate file.value (n+1) (Vector.replicate n false)
  match run.value with
  | none=>⟨none,file.work+run.work+n+1⟩
  | some y=>
    let x:=Vector.ofFn (restore mask o p y.get)
    let verify:=check x.get F
    ⟨if verify.value then some x else none,file.work+run.work+verify.work+6*n+2⟩

theorem branchMeter_value (F : CNF (Fin n)) (mask o p : Bits n) :
    (branchMeter F mask o p).value=(branch F mask o p).answer := by
  let G:=residual F mask o p
  have run:=Dense.propagate_value G (n+1) ∅
  rw [Dense.vector_empty] at run
  simp only [branchMeter,(make_spec mask o p F).1,branch,←show G=residual F mask o p from rfl,run]
  cases found : (HistoryWriter.Horn.counted G (n+1) ∅).1 with
  | none=>rfl
  | some s=>simp [Dense.vector_get,bits,checked,(check_spec ..).1]; rfl

theorem branchMeter_work (F : CNF (Fin n)) (mask o p : Bits n) :
    (branchMeter F mask o p).work≤branchBudget n (LocalCNF.records F) := by
  let G:=residual F mask o p
  have file:=make_spec mask o p F
  have size : LocalCNF.records G≤LocalCNF.records F:=residual_records F mask o p
  have run:=(Dense.propagate_work G (n+1) (Vector.replicate n false)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (n+1)
      (show 3*LocalCNF.records G+n+5≤3*LocalCNF.records F+n+5 by omega)) 1)
  simp only [branchMeter,file.1,←show G=residual F mask o p from rfl,branchBudget]
  split
  · dsimp only; omega
  · rename_i y hy
    have verify:=(check_spec F (Vector.ofFn (restore mask o p y.get)).get).2
    dsimp only; omega

private def visit (leaf : Vector Bool n→Meter (Option (Vector Bool n))) :
    List (Fin n)→Vector Bool n→Meter (Option (Vector Bool n))
  | [],s=>leaf s
  | i::rs,s=>
    let left:=visit leaf rs (s.set i.val false)
    if left.value.isSome then ⟨left.value,left.work+(n+1)⟩ else
      let right:=visit leaf rs (s.set i.val true)
      ⟨right.value,left.work+right.work+2*(n+1)⟩

private theorem visit_value (f : Vector Bool n→Meter (Option (Vector Bool n))) (g : Vector Bool n→Result n)
    (eq : ∀v,(f v).value=(g v).answer) (rs : List (Fin n)) (v : Vector Bool n) :
    (visit f rs v).value=(walk g rs v).answer := by
  induction rs generalizing v with
  | nil=>exact eq v
  | cons i rs ih=>
    simp only [visit,walk,ih]
    split <;> simp [ih,later]

private theorem visit_work (f : Vector Bool n→Meter (Option (Vector Bool n))) (B : ℕ)
    (bound : ∀v,(f v).work≤B) (rs : List (Fin n)) (v : Vector Bool n) :
    (visit f rs v).work+2*(n+1)≤2^rs.length*(B+2*(n+1)) := by
  induction rs generalizing v with
  | nil=>simpa [visit] using bound v
  | cons i rs ih=>
    have l:=ih (v.set i.val false)
    have r:=ih (v.set i.val true)
    rw [visit,List.length_cons,pow_succ,mul_comm (2^rs.length),Nat.mul_assoc]
    split <;> dsimp only <;> omega

/-- The two indicator vectors and dense pin ordering are prepared once.
An input finite-set membership test allows n identifier comparisons. -/
def metered (F : CNF (Fin n)) (D : Finset (Fin n)) (o : Bits n) : Meter (Option (Vector Bool n)) :=
  let mask:=Vector.ofFn (locked D)
  let orientation:=Vector.ofFn o
  let sites:=(List.finRange n).filter mask.get
  let out:=visit (fun v=>branchMeter F mask.get orientation.get v.get) sites (Vector.replicate n false)
  ⟨out.value,out.work+(n+1)*(n+6)⟩

theorem metered_value (F : CNF (Fin n)) (D : Finset (Fin n)) (o : Bits n) :
    (metered F D o).value=solve F D o := by
  simp only [metered,solve,report,pins,get_fn]
  exact visit_value _ _ (fun v=>branchMeter_value F _ _ v.get) _ _

theorem metered_work (F : CNF (Fin n)) (D : Finset (Fin n)) (o : Bits n) :
    (metered F D o).work≤(n+1)*(n+6)+2^D.card*(branchBudget n (LocalCNF.records F)+2*(n+1)) := by
  have search:=visit_work (fun v : Vector Bool n=>branchMeter F (locked D) o v.get) _
    (fun _=>branchMeter_work ..) (pins D) (Vector.replicate n false)
  rw [pins_length] at search
  simp only [metered,get_fn]
  simp only [pins] at search
  omega

end PhysicalPnp.VerifierMaskHornRecovery
