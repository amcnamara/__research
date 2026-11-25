import PhysicalPnp.WiringResidue
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Fin

/-! Exact emitted sizes and occurrence degrees. Matched port multiplicities
preserve the total binary address length at every number of copies. -/
namespace PhysicalPnp.WiringResidue

open Std.Sat
open SharingCircle (Triple)

def ports (W : Wiring V) := W.flatMap Triple.sites

theorem moved_ports (f : V→T) (W : Wiring V) :
    ports (W.map (move f))=(ports W).map f := by
  induction W with
  | nil=>rfl
  | cons t W ih=>simp [ports,move,Triple.sites] at ih ⊢;exact ih

theorem hits_append [DecidableEq V] (U W : Wiring V) (x : V) :
    hits (U++W) x=hits U x+hits W x := by simp [hits]

theorem all_hits [DecidableEq V] (B : Fin k→Wiring V) (x : V) :
    hits ((List.finRange k).flatMap B) x=∑i : Fin k,hits (B i) x := by
  have add (ids : List (Fin k)) : hits (ids.flatMap B) x=(ids.map (fun i=>hits (B i) x)).sum := by
    induction ids with
    | nil=>rfl
    | cons i ids ih=>simp [hits_append,ih]
  rw [add,←List.ofFn_eq_map,List.sum_ofFn]

theorem lift_hits [DecidableEq V] [DecidableEq T] (f : V→T) (inj : Function.Injective f)
    (W : Wiring V) (u : V) : hits (W.map (move f)) (f u)=hits W u := by
  change (ports _).count _=(ports W).count _
  rw [moved_ports,List.count_map_of_injective _ _ inj]

theorem outside_hits [DecidableEq T] (f : V→T) (W : Wiring V) (x : T) (apart : ∀v,f v≠x) :
    hits (W.map (move f)) x=0 := by
  change (ports _).count _=_
  rw [moved_ports,List.count_eq_zero]
  intro h
  obtain ⟨v,_,hv⟩:=List.mem_map.mp h
  exact apart v hv

theorem copies_degree (k : ℕ) (b : Bool) (i : Fin k) (v : Fin 7) :
    hits (copies k b) (i,v)=if v.val<4 then 3 else 2 := by
  have each (j : Fin k) : hits ((base b).map (move (Prod.mk j))) (i,v)=
      if j=i then hits (base b) v else 0 := by
    by_cases same:j=i
    · subst j;simpa using lift_hits (Prod.mk i) (fun _ _ h=>congrArg Prod.snd h) (base b) v
    · rw [if_neg same]
      exact outside_hits _ _ _ (fun _ h=>same (congrArg Prod.fst h))
  simp [copies,all_hits,each,local_uses]

theorem all_length (B : Fin k→Wiring V) (N : ℕ) (rows : ∀i,(B i).length=N) :
    ((List.finRange k).flatMap B).length=k*N := by
  have h (ids : List (Fin k)) : (ids.flatMap B).length=ids.length*N := by
    induction ids with
    | nil=>simp
    | cons i ids ih=>simp [rows,ih,Nat.succ_mul,Nat.add_comm]
  simp [h]

theorem base_length (b : Bool) : (base b).length=6:=by cases b <;> rfl

theorem copies_length (k : ℕ) (b : Bool) : (copies k b).length=k*6 :=
  all_length _ 6 (fun _=>by simp [base_length])

def fee (u : Fin k×Fin d) : ℕ := 3+2*SerializedCNFSize.digits (finProdFinEquiv u).val

private def bytes (F : CNF (Fin k×Fin d)) :=
  ((F.relabel finProdFinEquiv).map (fun row=>2+SerializedCNFSize.body row)).sum

private theorem plus (F G : CNF (Fin k×Fin d)) : bytes (F++G)=bytes F+bytes G := by
  simp [bytes,CNF.relabel]

private theorem junction (t : Triple (Fin k×Fin d)) : bytes t.rows=8+3*(fee t.a+fee t.b+fee t.c) := by
  simp [bytes,fee,Triple.rows,CNF.relabel,CNF.Clause.relabel,SerializedCNFSize.body]
  ring

theorem file_length (W : Wiring (Fin k×Fin d)) :
    (emit W).length=1+8*W.length+3*((ports W).map fee).sum := by
  have h : bytes (formula W)=8*W.length+3*((ports W).map fee).sum := by
    induction W with
    | nil=>rfl
    | cons t W ih=>
      change bytes (t.rows++formula W)=_
      rw [plus,junction,ih]
      simp [ports,Triple.sites,Nat.mul_add]
      ring
  rw [emit,SerializedCNFSize.exact_size]
  change 1+bytes (formula W)=_
  rw [h]
  omega

theorem same_size (U W : Wiring (Fin k×Fin d)) (lengths : U.length=W.length)
    (deg : ∀x,hits U x=hits W x) : (emit U).length=(emit W).length := by
  have perm : (ports U).Perm (ports W):=List.perm_iff_count.mpr deg
  rw [file_length,file_length,lengths,(perm.map fee).sum_eq]

theorem matched (k : ℕ) : (word k true).length=(word k false).length :=
  same_size _ _ (by rw [copies_length,copies_length]) (fun ⟨i,j⟩=>by rw [copies_degree,copies_degree])

theorem records (W : Wiring (Fin k×Fin d)) : LocalCNF.records (numbered W)=13*W.length := by
  have both (F G : CNF (Fin k×Fin d)) : LocalCNF.records ((F++G).relabel finProdFinEquiv)=
      LocalCNF.records (F.relabel finProdFinEquiv)+LocalCNF.records (G.relabel finProdFinEquiv) := by
    simp [CNF.relabel,LocalCNF.records]
  induction W with
  | nil=>rfl
  | cons t W ih=>
    change LocalCNF.records ((t.rows++formula W).relabel finProdFinEquiv)=_
    rw [both,show LocalCNF.records (t.rows.relabel finProdFinEquiv)=13 from rfl]
    change 13+LocalCNF.records (numbered W)=_
    rw [ih,List.length_cons];omega

theorem bits_upper (W : Wiring (Fin k×Fin d)) :
    (emit W).length ≤ 1+(2*(k*d).size+3)*(13*W.length) := by
  simpa only [emit,records] using HistoryCNF.serialize_length (numbered W)

theorem bits_polynomial (W : Wiring (Fin k×Fin d)) :
    (emit W).length ≤ 1+(2*(k*d)+3)*(13*W.length) := by
  have size : (k*d).size≤k*d:=Nat.size_le.mpr Nat.lt_two_pow_self
  exact (bits_upper W).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

theorem copies_bits (k : ℕ) (b : Bool) : (word k b).length≤1+(14*k+3)*(78*k) := by
  convert bits_polynomial (copies k b) using 1
  rw [copies_length]
  ring

set_option maxRecDepth 8192 in
theorem single_bytes (b : Bool) : (word 1 b).length=409 := by
  rw [word,file_length]
  have digits : ∀j : Fin 7, fee ((0:Fin 1),j)=3+2*(if j.val=0 then 0 else if j.val=1 then 1 else if j.val<4 then 2 else 3) := by
    intro j
    fin_cases j <;> norm_num [fee,finProdFinEquiv,SerializedCNFSize.digits,Nat.log2] <;> decide
  cases b <;> simp only [copies,List.finRange_succ]
  all_goals simp only [List.flatMap_cons,List.finRange_zero,List.map_nil,List.flatMap_nil,List.append_nil]
  all_goals change 1+8*6+3*(_ : List ℕ).sum=409
  all_goals simp only [ports,base,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    move,Triple.sites,List.cons_append,List.nil_append,digits,List.sum_cons,List.sum_nil]
  all_goals decide

end PhysicalPnp.WiringResidue
