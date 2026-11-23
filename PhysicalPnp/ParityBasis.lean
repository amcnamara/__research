import PhysicalPnp.ParityBasisPlan

/-! Executable Gaussian elimination over GF(2), including repeated and empty
measurement supports. The target word is unconstrained until a zero row is
encountered. Back substitution reconstructs actual data bits. -/
namespace PhysicalPnp.ParityBasis

open scoped symmDiff

def rowWord (A : Fin t → Row n) (x : Word n) : Word t := fun i=>parity (A i) x

/-- Compute and store all pivot-incidence bits once. -/
def mask (A : Fin (t+1) → Row n) (p : Fin n) : Vector Bool t :=
  Vector.ofFn (fun i : Fin t=>decide (p∈A i.succ))

def reducedTable (A : Fin (t+1) → Row n) (m : Vector Bool t) : Vector (Row n) t :=
  let top := A 0
  Vector.ofFn (fun i : Fin t=>if m[i.val] then A i.succ ∆ top else A i.succ)

def reduced (A : Fin (t+1) → Row n) (m : Vector Bool t) : Fin t → Row n :=
  let rs := reducedTable A m
  fun i=>rs[i.val]

theorem reduced_apply (A : Fin (t+1) → Row n) (p : Fin n) (i : Fin t) :
    reduced A (mask A p) i = if p∈A i.succ then A i.succ ∆ A 0 else A i.succ := by
  simp [reduced,reducedTable,mask]

def build : (t : ℕ) → (Fin t → Row n) → Plan n t
  | 0,_ => .done
  | t+1,A =>
    if h : (A 0).Nonempty then
      let p := (A 0).min' h
      let m := mask A p
      let remaining := reducedTable A m
      .pivot p ((A 0).erase p) m (build t (fun i=>remaining[i.val]))
    else .check (build t (Fin.tail A))

theorem build_pivot (A : Fin (t+1) → Row n) (h : (A 0).Nonempty) :
    build (t+1) A = .pivot ((A 0).min' h) ((A 0).erase ((A 0).min' h)) (mask A ((A 0).min' h))
      (build t (reduced A (mask A ((A 0).min' h)))) := by rw [build,dif_pos h]; rfl

theorem build_check (A : Fin (t+1) → Row n) (h : ¬(A 0).Nonempty) :
    build (t+1) A = .check (build t (Fin.tail A)) := by rw [build,dif_neg h]

def inputTable (rows : List (Row n)) : Vector (Row n) rows.length := ⟨rows.toArray,by simp⟩

def numbered (rows : List (Row n)) : Fin rows.length → Row n :=
  let v := inputTable rows
  fun i=>v[i.val]

@[simp] theorem numbered_apply (rows : List (Row n)) (i : Fin rows.length) : numbered rows i=rows[i] := by
  simp [numbered,inputTable]

def compile (rows : List (Row n)) :=
  let source := inputTable rows
  build rows.length (fun i=>source[i.val])
def evalRows (rows : List (Row n)) := rowWord (numbered rows)

theorem evalRows_apply (rows : List (Row n)) (x : Word n) (i : Fin rows.length) :
    evalRows rows x i=ClauseWalsh.parity rows[i] x := by simp [evalRows,rowWord,parity]

namespace Plan

def recoverVector : Plan n t → Word t → Vector Bool n
  | .done,_ => Vector.replicate n false
  | .check rest,y => rest.recoverVector (Fin.tail y)
  | .pivot p s m rest,y =>
    let rhs := residualVector m y
    let x := rest.recoverVector (fun i=>rhs[i.val])
    x.set p.val (y 0 ^^ parity s (fun i=>x[i.val]))

def recover (P : Plan n t) (y : Word t) : Word n :=
  let v := P.recoverVector y
  fun i=>v[i.val]

@[simp] theorem recover_check (P : Plan n t) (y : Word (t+1)) :
    P.check.recover y=P.recover (Fin.tail y) := rfl

theorem recover_pivot (p : Fin n) (s : Row n) (m : Vector Bool t) (P : Plan n t) (y : Word (t+1)) :
    (Plan.pivot p s m P).recover y = Function.update (P.recover (residual m y)) p
      (y 0 ^^ parity s (P.recover (residual m y))) := by
  funext j
  by_cases eq : j=p
  · subst j; simp [recover,recoverVector]
  · have ne : p.val≠j.val := fun e => eq (Fin.ext e.symm)
    simp [recover,recoverVector,ne,eq]

end Plan

private theorem parity_set_other (s : Row n) (x : Word n) (p : Fin n) (b : Bool) (absent : p∉s) :
    parity s (Function.update x p b)=parity s x := by
  have filter : s.filter (fun j=> Function.update x p b j)=s.filter (fun j=>x j) := by
    ext j
    by_cases eq : j=p
    · subst j; simp [absent]
    · simp [eq]
  simp [parity,ClauseWalsh.parity,filter]

private theorem row_reduced (A : Fin (t+1) → Row n) (p : Fin n) (x : Word n) :
    rowWord (reduced A (mask A p)) x = residual (mask A p) (rowWord A x) := by
  funext j
  change parity (reduced A (mask A p) j) x = _
  rw [reduced_apply]
  by_cases h : p∈A j.succ <;> simp [rowWord,residual,mask,Fin.tail,h,
    parity,ClauseWalsh.parity_symmDiff]

private theorem eliminated (A : Fin (t+1) → Row n) (p : Fin n) (hp : p∈A 0) (j : Fin t) :
    p∉reduced A (mask A p) j := by
  by_cases h : p∈A j.succ <;> simp [reduced_apply,h,hp,Finset.mem_symmDiff]

private theorem repair (A : Fin (t+1) → Row n) (p : Fin n) (hp : p∈A 0) (x : Word n) (y : Word (t+1))
    (good : rowWord (reduced A (mask A p)) x = residual (mask A p) y) :
    rowWord A (Function.update x p (y 0 ^^ parity ((A 0).erase p) x))=y := by
  let piece := (A 0).erase p
  let b := y 0 ^^ parity piece x
  let x' := Function.update x p b
  have fresh : p∉piece := by simp [piece]
  have first : rowWord A x' 0=y 0 := by
    have eq : A 0=insert p piece := (Finset.insert_erase hp).symm
    change parity (A 0) x'=_
    rw [eq]
    change ClauseWalsh.parity (insert p piece) x'=_
    rw [ClauseWalsh.parity_insert p piece fresh]
    change (Function.update x p b p ^^ parity piece (Function.update x p b))=_
    rw [Function.update_self,parity_set_other _ _ _ _ fresh]
    simp [b]
  have rest : rowWord (reduced A (mask A p)) x'=rowWord (reduced A (mask A p)) x :=
    funext (fun j=>parity_set_other _ _ _ _ (eliminated A p hp j))
  have eq := ((row_reduced A p x').symm.trans rest).trans good
  change twist (mask A p) (rowWord A x' 0) (Fin.tail (rowWord A x')) =
    twist (mask A p) (y 0) (Fin.tail y) at eq
  rw [first] at eq
  have back := congrArg (twist (mask A p) (y 0)) eq
  simp only [twist_twice] at back
  exact funext (fun i=>Fin.cases first (fun j=>congrFun back j) i)

private theorem build_generated (t : ℕ) (A : Fin t → Row n) (x : Word n) :
    (build t A).syndrome (rowWord A x)=zero (build t A).checks := by
  induction t with
  | zero => funext i; exact Fin.elim0 (i : Fin 0)
  | succ t ih =>
    by_cases h : (A 0).Nonempty
    · rw [build_pivot A h]
      simp only [Plan.syndrome,Plan.checks]
      rw [← row_reduced]
      exact ih _
    · have empty : A 0=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [build_check A h]
      simp only [Plan.syndrome,Plan.checks]
      funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · simp [rowWord,empty,zero,parity]
      · exact congrFun (ih (Fin.tail A)) k

private theorem build_recover (t : ℕ) (A : Fin t → Row n) (y : Word t)
    (ok : (build t A).syndrome y=zero (build t A).checks) : rowWord A ((build t A).recover y)=y := by
  induction t with
  | zero => funext i; exact Fin.elim0 i
  | succ t ih =>
    by_cases h : (A 0).Nonempty
    · let p := (A 0).min' h
      have hp : p∈A 0 := Finset.min'_mem _ _
      rw [build_pivot A h] at ok ⊢
      simp only [Plan.syndrome,Plan.checks] at ok
      simp only [Plan.recover_pivot]
      exact repair A p hp _ y (ih (reduced A (mask A p)) _ ok)
    · have empty : A 0=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [build_check A h] at ok ⊢
      simp only [Plan.syndrome,Plan.checks] at ok
      have head : y 0=false := congrFun ok 0
      have tail := congrArg Fin.tail ok
      simp only [Fin.tail_cons] at tail
      have rest := ih (Fin.tail A) (Fin.tail y) tail
      simp only [Plan.recover_check]
      funext j
      refine Fin.cases ?_ (fun k=>congrFun rest k) j
      simp [rowWord,empty,parity,head]

theorem build_consistent_iff (A : Fin t → Row n) (y : Word t) :
    (build t A).syndrome y=zero (build t A).checks ↔ ∃x,rowWord A x=y := by
  constructor
  · intro h; exact ⟨_,build_recover t A y h⟩
  · rintro ⟨x,rfl⟩; exact build_generated t A x

theorem generated (rows : List (Row n)) (x : Word n) :
    (compile rows).syndrome (evalRows rows x)=zero (compile rows).checks := build_generated ..

theorem recover_correct (rows : List (Row n)) (y : Word rows.length)
    (ok : (compile rows).syndrome y=zero (compile rows).checks) :
    evalRows rows ((compile rows).recover y)=y := build_recover _ _ _ ok

theorem consistent_iff (rows : List (Row n)) (y : Word rows.length) :
    (compile rows).syndrome y=zero (compile rows).checks ↔ ∃ x, evalRows rows x=y :=
  build_consistent_iff _ _

/-- Materialized syndrome columns for a consumer making repeated lookups. -/
def Plan.columnTable (P : Plan n t) : Vector (Vector Bool P.checks) t :=
  Vector.ofFn (fun i=>let c := P.columns i; Vector.ofFn c)

@[simp] theorem Plan.columnTable_apply (P : Plan n t) (i : Fin t) (j : Fin P.checks) :
    P.columnTable[i.val][j.val]=P.columns i j := by simp [columnTable]

private def eagerColumnTable (P : Plan n t) : Vector (Vector Bool P.checks) t :=
  Vector.ofFn (fun i=>P.syndromeVector (unit i))

@[csimp] private theorem columnTable_eq_eager : @Plan.columnTable=@eagerColumnTable := by
  funext n t P
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let u : Fin t := ⟨i,hi⟩
  let v : Fin P.checks := ⟨j,hj⟩
  simpa [Plan.columnTable,eagerColumnTable,Plan.columns,u,v] using (congrFun (P.read_syndromeVector (unit u)) v).symm

/-- Materialize each input of a syndrome decoder once before repeatedly
looking up coordinates. The consumer may be any pure search strategy. -/
def Plan.withInputs (P : Plan n t) (want : Word t) (use : (Fin t→Word P.checks)→Word P.checks→α) : α :=
  let columns := P.columnTable
  let target := P.syndromeVector want
  use (fun i j=>columns[i.val][j.val]) (fun j=>target[j.val])

@[simp] theorem Plan.withInputs_eq (P : Plan n t) (want : Word t) (use : (Fin t→Word P.checks)→Word P.checks→α) :
    P.withInputs want use=use P.columns (P.syndrome want) := by simp [withInputs,read_syndromeVector]

def Plan.fiberEquiv (P : Plan n t) (s : Word P.checks) :
    {y : Word t // P.syndrome y=s} ≃ Word P.rank where
  toFun y := P.parameters y.val
  invFun z := ⟨P.pack z s,P.syndrome_pack z s⟩
  left_inv y := Subtype.ext (by simpa only [← y.property] using P.pack_parts y.val)
  right_inv z := P.parameters_pack z s

def build_imageEquiv (A : Fin t→Row n) : {y : Word t // ∃x,rowWord A x=y} ≃ Word (build t A).rank :=
  (Equiv.subtypeEquivRight (fun y=>(build_consistent_iff A y).symm)).trans ((build t A).fiberEquiv (zero _))

def imageEquiv (rows : List (Row n)) : {y : Word rows.length // ∃x,evalRows rows x=y} ≃ Word (compile rows).rank :=
  build_imageEquiv _

theorem image_card (rows : List (Row n)) :
    Fintype.card {y : Word rows.length // ∃x, evalRows rows x=y} = 2^(compile rows).rank := by
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_congr (imageEquiv rows)

theorem checks_eq (rows : List (Row n)) : (compile rows).checks = rows.length-(compile rows).rank := by
  have h := (compile rows).checks_add_rank
  omega

theorem rank_le (rows : List (Row n)) : (compile rows).rank ≤ n := by
  let P := compile rows
  have onto : Function.Surjective (fun x=>P.parameters (evalRows rows x)) := by
    intro z
    let y := P.pack z (zero _)
    have valid : P.syndrome y=zero _ := P.syndrome_pack _ _
    exact ⟨P.recover y,(congrArg P.parameters (recover_correct rows y valid)).trans (P.parameters_pack _ _)⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_le_of_surjective _ onto

theorem rank_eq_of_injective (rows : List (Row n)) (inj : Function.Injective (evalRows rows)) :
    (compile rows).rank=n := by
  let P := compile rows
  have detects : Function.Injective (fun x=>P.parameters (evalRows rows x)) := by
    intro x y h
    change P.parameters (evalRows rows x)=P.parameters (evalRows rows y) at h
    apply inj
    calc
      _ = P.pack (P.parameters (evalRows rows x)) (zero _) := by rw [← generated rows x]; exact (P.pack_parts _).symm
      _ = P.pack (P.parameters (evalRows rows y)) (zero _) := by rw [h]
      _ = _ := by rw [← generated rows y]; exact P.pack_parts _
  apply le_antisymm (rank_le rows) ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_le_of_injective _ detects

theorem rank_eq_of_singletons (rows : List (Row n)) (all : ∀ i : Fin n, {i}∈rows) :
    (compile rows).rank=n := by
  apply rank_eq_of_injective
  intro x y h
  funext i
  obtain ⟨j,hit⟩ := List.get_of_mem (all i)
  change rows[j]={i} at hit
  simpa only [evalRows_apply,hit,ClauseWalsh.parity_singleton] using congrFun h j

end PhysicalPnp.ParityBasis
