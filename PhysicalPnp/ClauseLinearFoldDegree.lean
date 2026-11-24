import PhysicalPnp.ClauseLinearFoldPresentation

/-! Freeze literal occurrence counts on the original public file. Every
source occurrence contributes two rows and each private vertex meets exactly
three edges of its six-row block. The distinction survives arbitrary
renumbering and presentation order, including repeated external names. -/
namespace PhysicalPnp.ClauseLinearFold

open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source)
open ClauseLinearCover (data aux mount formula)
open ClauseLinearForcer (port first second)
open ClauseLocalBlocks (Presentation)
open Std.Sat (CNF)

def countRow (i : Fin n) (c : Clause n) := (c.map Prod.fst).count i
def degree (F : Formula n) (i : Fin n) := (F.map (countRow i)).sum

theorem degree_append (F G : Formula n) (i : Fin n) : degree (F++G) i=degree F i+degree G i := by simp [degree]

private theorem block_sum (A : Source n m) (i : Fin (n+m*4)) :
    degree (formula A) i=∑k : Fin m,∑j : Fin 6,countRow i (mount A k j) := by
  have combine (xs : List (Fin m)) : degree (xs.flatMap (fun k=>List.ofFn (mount A k))) i=
      (xs.map (fun k=>∑j : Fin 6,countRow i (mount A k j))).sum := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      rw [List.flatMap_cons,degree_append,ih,List.map_cons,List.sum_cons]
      congr 1
  rw [formula,combine,←List.ofFn_eq_map,List.sum_ofFn]

private theorem ports (f : Fin 3→ℕ) : (∑j : Fin 6,f (port j))=2*∑t : Fin 3,f t := by
  rw [←List.sum_ofFn,←List.sum_ofFn]
  change f 0+(f 1+(f 0+(f 1+(f 2+(f 2+0)))))=2*(f 0+(f 1+(f 2+0)))
  omega

private theorem local_private : ∀p : Fin 4,
    (∑j : Fin 6,((if (first j).1=p then 1 else 0)+(if (second j).1=p then 1 else 0) : ℕ))=3 := by decide +kernel

private theorem data_eq (i j : Fin n) : data m i=data m j ↔ i=j :=
  ⟨fun eq=>Sum.inl.inj ((ClauseLinearCover.index n m).injective eq),fun eq=>congrArg _ eq⟩

private theorem hidden_eq (k l : Fin m) (i j : Fin 4) : aux n k i=aux n l j ↔ k=l ∧ i=j :=
  ⟨fun eq=>Prod.mk.inj (Sum.inr.inj ((ClauseLinearCover.index n m).injective eq)),by rintro ⟨rfl,rfl⟩; rfl⟩

private theorem separate (i : Fin n) (k : Fin m) (j : Fin 4) : data m i≠aux n k j := by
  intro eq
  have bad : (Sum.inl i : Fin n ⊕ (Fin m × Fin 4))=.inr (k,j) := (ClauseLinearCover.index n m).injective eq
  cases bad

private theorem local_data (A : Source n m) (i : Fin n) (k : Fin m) (j : Fin 6) :
    countRow (data m i) (mount A k j)=if (A k (port j)).1=i then 1 else 0 := by
  change [data m (A k (port j)).1,aux n k (first j).1,aux n k (second j).1].count (data m i)=_
  simp [List.count_cons,beq_iff_eq,data_eq,Ne.symm (separate i k _)]

private theorem local_aux (A : Source n m) (k l : Fin m) (p : Fin 4) (j : Fin 6) :
    countRow (aux n k p) (mount A l j)=if l=k then
      (if (first j).1=p then 1 else 0)+(if (second j).1=p then 1 else 0) else 0 := by
  change [data m (A l (port j)).1,aux n l (first j).1,aux n l (second j).1].count (aux n k p)=_
  by_cases eq : l=k <;> simp [List.count_cons,beq_iff_eq,hidden_eq,separate,eq,Nat.add_comm]

theorem degree_data (A : Source n m) (i : Fin n) : degree (formula A) (data m i)=
    2*∑k : Fin m,∑t : Fin 3,(if (A k t).1=i then 1 else 0 : ℕ) := by
  rw [block_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [local_data] using ports (fun t=>if (A k t).1=i then 1 else 0)

theorem degree_aux (A : Source n m) (k : Fin m) (p : Fin 4) : degree (formula A) (aux n k p)=3 := by
  rw [block_sum]
  simp only [local_aux,Finset.sum_ite_irrel,Finset.sum_const_zero,local_private]
  simp

private theorem mapped_count (e : Fin n≃Fin d) (i : Fin n) (c : Clause n) : countRow (e i) (c.relabel e)=countRow i c := by
  have names : (c.relabel e).map Prod.fst=(c.map Prod.fst).map e := by
    simp [CNF.Clause.relabel,List.map_map,Function.comp_def]
  rw [countRow,names,List.count_map_of_injective _ _ e.injective]
  rfl

theorem degree_presented (e : Fin n≃Fin d) (F : Formula n) (G : Formula d) (p : Presentation e F G) (i : Fin n) :
    degree G (e i)=degree F i := by
  obtain ⟨H,outer,inner⟩ := p
  have sameRows : degree G (e i)=degree H (e i) := by
    clear outer
    induction inner with
    | nil => rfl
    | @cons c d F G perm _ ih =>
      have h : countRow (e i) c=countRow (e i) d := (perm.map Prod.fst).count_eq _
      change countRow _ _+degree _ _=countRow _ _+degree _ _
      rw [h,ih]
  rw [sameRows,degree,←(outer.map (countRow (e i))).sum_eq]
  change (((F.map (CNF.Clause.relabel e)).map (countRow (e i))).sum)=_
  simp only [List.map_map,Function.comp_def,mapped_count,degree]

def mask (F : Formula n) : Vector Bool n := Vector.ofFn (fun i=>degree F i==3)

theorem marked (A : Source n m) (e : Fin (n+m*4)≃Fin d) (G : Formula d) (p : Presentation e (formula A) G) :
    (∀i,(mask G).get (e (data m i))=false) ∧ ∀k j,(mask G).get (e (aux n k j))=true := by
  constructor
  · intro i
    have h := (degree_presented e _ G p (data m i)).trans (degree_data A i)
    have odd : degree G (e (data m i))≠3 := by omega
    simp [mask,Vector.get,odd]
  · intro k j
    have h := (degree_presented e _ G p (aux n k j)).trans (degree_aux A k j)
    simp [mask,Vector.get,h]

end PhysicalPnp.ClauseLinearFold
