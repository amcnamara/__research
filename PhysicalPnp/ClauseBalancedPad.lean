import PhysicalPnp.ClauseRegularPadDegree

/-! Attach the neutral five-row block once per signed literal occurrence.
Each host port has the opposite polarity to its source occurrence. The
flat literal list is materialized as an indexed vector before the mounts
are emitted, so equal occurrences still receive distinct private names. -/
namespace PhysicalPnp.ClauseBalancedPad

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseEvenPad (block)

def space (n m : ℕ) := n+m*7
def width (F : Formula n) := F.flatten.length
def sites (F : Formula n) := space n (width F)
def index (n m : ℕ) : (Fin n ⊕ (Fin m × Fin 7)) ≃ Fin (space n m) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

def base (n m : ℕ) : Fin n ↪ Fin (space n m) :=
  ⟨fun i=>index n m (.inl i),fun _ _ eq=>Sum.inl.inj ((index n m).injective eq)⟩
def aux (n : ℕ) (k : Fin m) (j : Fin 7) := index n m (.inr (k,j))

theorem separate (i : Fin n) (k : Fin m) (j : Fin 7) : base n m i≠aux n k j := by
  intro eq
  have bad : (Sum.inl i : Fin n ⊕ (Fin m×Fin 7))=.inr (k,j) := (index n m).injective eq
  cases bad

theorem aux_eq (n : ℕ) (k l : Fin m) (i j : Fin 7) : aux n k i=aux n l j ↔ k=l ∧ i=j :=
  ⟨fun eq=>Prod.mk.inj (Sum.inr.inj ((index n m).injective eq)),by rintro ⟨rfl,rfl⟩; rfl⟩

def ports (F : Formula n) : Vector (Fin n×Bool) (width F) := ⟨F.flatten.toArray,by simp [width]⟩

theorem port_get (F : Formula n) (k : Fin (width F)) : (ports F).get k=F.flatten.get k := by
  simp [ports,Vector.get,List.get_eq_getElem]

def mount (p : Vector (Fin n×Bool) m) (k : Fin m) : Fin 8 ↪ Fin (space n m) where
  toFun:=Fin.cases (base n m (p.get k).1) (aux n k)
  inj':=by
    intro a b eq
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · exact (separate _ _ _ eq).elim
    · exact (separate _ _ _ eq.symm).elim
    · exact congrArg Fin.succ ((aux_eq ..).mp eq).2

@[simp] theorem mount_zero (p : Vector (Fin n×Bool) m) (k : Fin m) : mount p k 0=base n m (p.get k).1 := rfl

@[simp] theorem mount_aux (p : Vector (Fin n×Bool) m) (k : Fin m) (j : Fin 7) :
    mount p k j.succ=aux n k j := rfl

def mounted (p : Vector (Fin n×Bool) m) (k : Fin m) : Formula (space n m) :=
  (block (!(p.get k).2)).relabel (mount p k)

def build (F : Formula n) (p : Vector (Fin n×Bool) m) : Formula (space n m) :=
  F.relabel (base n m) ++ (List.finRange m).flatMap (mounted p)

def formula (F : Formula n) : Formula (sites F) := build F (ports F)
def data (F : Formula n) := base n (width F)
def privateSite (F : Formula n) (k : Fin (width F)) := aux n k

def liftAt (m : ℕ) (x : Fin n→Bool) : Fin (space n m)→Bool :=
  Sum.elim x (fun _=>true) ∘ (index n m).symm

@[simp] theorem base_bit (m : ℕ) (x : Fin n→Bool) (i : Fin n) : liftAt m x (base n m i)=x i := by
  simp [liftAt,base]

@[simp] theorem aux_bit (x : Fin n→Bool) (k : Fin m) (j : Fin 7) : liftAt m x (aux n k j)=true := by
  simp [liftAt,aux]

def lift (F : Formula n) (x : Fin n→Bool) := liftAt (width F) x
def project (F : Formula n) (y : Fin (sites F)→Bool) := y ∘ data F

theorem lift_data (F : Formula n) (x : Fin n→Bool) (i : Fin n) : lift F x (data F i)=x i := base_bit ..

theorem build_lift (F : Formula n) (p : Vector (Fin n×Bool) m) (x : Fin n→Bool) :
    (build F p).eval (liftAt m x)=F.eval x := by
  have pass (k : Fin m) : (mounted p k).eval (liftAt m x)=true := by
    have eq : liftAt m x ∘ mount p k=Fin.cases (x (p.get k).1) (fun _=>true) := by
      funext j
      induction j using Fin.cases <;> simp
    rw [mounted,CNF.eval_relabel,eq]
    exact ClauseEvenPad.neutral _ _
  have tail : CNF.eval (liftAt m x) ((List.finRange m).flatMap (mounted p))=true := by
    apply List.all_eq_true.mpr
    intro c mc
    obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp mc
    exact List.all_eq_true.mp (pass k) c mk
  have same : liftAt m x ∘ base n m=x := funext (base_bit m x)
  change ((F.relabel (base n m) ++ _).all _)=_
  rw [List.all_append]
  change ((F.relabel (base n m)).eval (liftAt m x) && CNF.eval (liftAt m x) ((List.finRange m).flatMap (mounted p)))=_
  rw [tail,CNF.eval_relabel,same,Bool.and_true]

theorem lift_eval (F : Formula n) (x : Fin n→Bool) : (formula F).eval (lift F x)=F.eval x := build_lift ..

theorem project_eval (F : Formula n) (y : Fin (sites F)→Bool) (h : (formula F).eval y=true) :
    F.eval (project F y)=true := by
  change ((F.relabel (data F) ++ _).all _)=true at h
  rw [List.all_append,Bool.and_eq_true] at h
  exact (CNF.eval_relabel ..) ▸ h.1

theorem model_iff (F : Formula n) : (∃y,(formula F).eval y=true) ↔ ∃x,F.eval x=true :=
  ⟨fun ⟨y,h⟩=>⟨_,project_eval F y h⟩,fun ⟨x,h⟩=>⟨_,(lift_eval F x).trans h⟩⟩

theorem resources (F : Formula n) : sites F=n+7*width F ∧
    (formula F).length=F.length+5*width F ∧ LocalCNF.records (formula F)=LocalCNF.records F+20*width F := by
  have len (k : Fin (width F)) : (mounted (ports F) k).length=5 := by simp [mounted,CNF.relabel,block]
  have span : ∀b,LocalCNF.records (block b)=20 := by decide +kernel
  have records (ks : List (Fin (width F))) :
      LocalCNF.records (ks.flatMap (mounted (ports F)))=20*ks.length := by
    induction ks with
    | nil=>rfl
    | cons k ks ih=>simp [mounted,span,ih,Nat.mul_succ,Nat.add_comm]; omega
  refine ⟨by simp [sites,space,Nat.mul_comm],?_,?_⟩
  · simp [formula,build,CNF.relabel,List.length_flatMap,len,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  · simp [formula,build,records]

theorem proper_width (F : Formula n) (proper : ClauseLinearProbe.Proper F) : width F=3*F.length := by
  have allThree : F.map List.length=F.map (fun _=>3) := List.map_congr_left (fun c hc=>(proper c hc).2)
  simp [width,List.length_flatten,allThree,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

end PhysicalPnp.ClauseBalancedPad
