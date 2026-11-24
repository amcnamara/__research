import PhysicalPnp.VerifierMaskParityWriter
import PhysicalPnp.ParityBasisCost

/-! Back substitution over affine expressions in raw input bits. The
elimination plan uses the unsigned parity matrix. No right-hand-side
value enters that plan or any of the emitted coefficient rows. -/
namespace PhysicalPnp.VerifierMaskParityAffine

open scoped symmDiff
open ParityBasis (Plan)

structure Form (L : ℕ) where
  offset : Bool
  sites : Finset (Fin L)

def constant (b : Bool) : Form L := ⟨b,∅⟩
def coordinate (j : Fin L) : Form L := ⟨false,{j}⟩
def plus (u v : Form L) : Form L := ⟨u.offset ^^ v.offset,u.sites ∆ v.sites⟩
def eval (u : Form L) (x : Fin L→Bool) := u.offset ^^ ClauseWalsh.parity u.sites x

@[simp] theorem constant_eval (b : Bool) (x : Fin L→Bool) : eval (constant b) x=b := by simp [eval,constant]
@[simp] theorem coordinate_eval (j : Fin L) (x : Fin L→Bool) : eval (coordinate j) x=x j := by
  simp [eval,coordinate,ClauseWalsh.parity_singleton]

@[simp] theorem plus_eval (u v : Form L) (x : Fin L→Bool) :
    eval (plus u v) x=(eval u x ^^ eval v x) := by
  simp only [eval,plus,ClauseWalsh.parity_symmDiff]
  cases u.offset <;> cases v.offset <;> cases ClauseWalsh.parity u.sites x <;>
    cases ClauseWalsh.parity v.sites x <;> rfl

private def linearSum (rows : List (Form L)) := rows.foldr plus (constant false)

private theorem xor_list (v : List (Form L)) (x : Fin L→Bool) :
    eval (linearSum v) x=VerifierMaskParityWriter.parity (v.map (fun u=>eval u x)) := by
  induction v with
  | nil=>simp [linearSum,VerifierMaskParityWriter.parity]
  | cons u v ih=>
    change eval (plus u (linearSum v)) x=(eval u x ^^ _)
    rw [plus_eval,ih]
    rfl

private theorem distinct_parity (v : List (Fin n)) (ok : v.Nodup) (x : Fin n→Bool) :
    VerifierMaskParityWriter.parity (v.map x)=ClauseWalsh.parity v.toFinset x := by
  induction v with
  | nil=>simp [VerifierMaskParityWriter.parity]
  | cons a v ih=>
    have h:=List.nodup_cons.mp ok
    rw [List.toFinset_cons,ClauseWalsh.parity_insert a _ (by simpa using h.1)]
    exact congrArg (fun b=>x a ^^ b) (ih h.2)

private def indices (row : Finset (Fin n)) := (List.finRange n).filter (fun i=>decide (i∈row))

def collect (row : Finset (Fin n)) (v : Fin n→Form L) := linearSum ((indices row).map v)

theorem collect_eval (row : Finset (Fin n)) (v : Fin n→Form L) (x : Fin L→Bool) :
    eval (collect row v) x=ClauseWalsh.parity row (fun i=>eval (v i) x) := by
  rw [collect,xor_list,List.map_map]
  have same : (indices row).toFinset=row := by ext j; simp [indices]
  simpa only [Function.comp_def,same] using
    distinct_parity (indices row) ((List.nodup_finRange n).filter _) (fun i=>eval (v i) x)

def back : (P : Plan n t)→Vector (Form L) t→Vector (Form L) n
  | .done,_=>Vector.replicate n (constant false)
  | .check r,y=>back r (Vector.ofFn (fun i=>y.get i.succ))
  | .pivot p s m r,y=>
    let tail:=Vector.ofFn (fun i=>if m.get i then plus (y.get i.succ) (y.get 0) else y.get i.succ)
    let z:=back r tail
    z.set p.val (plus (y.get 0) (collect s z.get))

private theorem get_fn (f : Fin n→α) (i : Fin n) : (Vector.ofFn f).get i=f i :=
  Vector.getElem_ofFn i.isLt

theorem back_eval (P : Plan n t) (y : Vector (Form L) t) (x : Fin L→Bool) :
    (fun i=>eval ((back P y).get i) x)=P.recover (fun i=>eval (y.get i) x) := by
  induction P with
  | done=>funext i; simp [back,ParityBasis.Plan.recover,ParityBasis.Plan.recoverVector,Vector.get]
  | check r ih=>
    rw [ParityBasis.Plan.recover_check]
    apply (ih (Vector.ofFn (fun i=>y.get i.succ))).trans
    apply congrArg r.recover
    funext j
    simp [Fin.tail,Vector.get]
  | @pivot t p s m r ih=>
    let tail:=Vector.ofFn (fun i=>if m.get i then plus (y.get i.succ) (y.get 0) else y.get i.succ)
    let z:=back r tail
    have residual : (fun i=>eval (tail.get i) x)=ParityBasis.residual m (fun i=>eval (y.get i) x) := by
      funext i
      rw [show tail.get i=(if m.get i then plus (y.get i.succ) (y.get 0) else y.get i.succ) from get_fn _ _]
      rw [ParityBasis.residual,ParityBasis.twist_apply]
      change _=(eval (y.get i.succ) x ^^ (m.get i && eval (y.get 0) x))
      cases m.get i <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,
        Bool.true_and,Bool.xor_false,plus_eval]
    have rest : (fun i=>eval (z.get i) x)=r.recover (ParityBasis.residual m (fun i=>eval (y.get i) x)) :=
      (ih tail).trans (congrArg r.recover residual)
    rw [ParityBasis.Plan.recover_pivot,←rest]
    funext j
    change eval ((z.set p.val (plus (y.get 0) (collect s z.get))).get j) x=_
    by_cases same : j=p
    · subst j; simp [Vector.get,collect_eval]
    · have apart : p.val≠j.val := fun h=>same (Fin.ext h.symm)
      simp [Vector.get,apart,same]

def matrix (v : Fin m→Form L) (i : Fin m) (j : Fin L) := decide (j∈(v i).sites)
def offsets (v : Fin m→Form L) (i : Fin m) := (v i).offset

theorem writer_value (v : Fin m→Form L) (x : Word) :
    VerifierMaskParityWriter.value (matrix v) (offsets v) x=
      List.ofFn (fun i=>eval (v i) (fun j=>VerifierMaskParityWriter.bitAt x j)) := by
  unfold VerifierMaskParityWriter.value
  apply congrArg List.ofFn
  funext i
  apply congrArg (fun b=>(v i).offset ^^ b)
  let f (j : Fin L):=matrix v i j && VerifierMaskParityWriter.bitAt x j
  have eq : VerifierMaskParityWriter.arguments x (matrix v i)=(List.finRange L).map f := by
    apply List.ext_getElem <;> simp [VerifierMaskParityWriter.arguments,f]
  rw [eq,distinct_parity _ (List.nodup_finRange L)]
  unfold ClauseWalsh.parity
  apply congrArg (fun s : Finset (Fin L)=>decide (s.card%2=1))
  ext j
  simp [f,matrix]

end PhysicalPnp.VerifierMaskParityAffine
