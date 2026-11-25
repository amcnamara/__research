import PhysicalPnp.WiringResidueQueries

/-! Independent exact-one solutions on a connected ring. Each added triangle
of constraints fixes three sites low and one high. The ring carries one of
these fixed low values to its neighbor. The two other auxiliary sites are
uniquely determined by a local input bit. -/
namespace PhysicalPnp.WiringResidue.Connected

open Std.Sat
open SharingCircle (Triple)

def old (j : Fin 7) : Fin 13 := j.castLE (by decide)
def core (b : Bool) (i : Fin k) : Wiring (Fin k×Fin 13) := (base b).map (move fun j=>(i,old j))
def locks (i : Fin k) : Wiring (Fin k×Fin 13) :=
  [⟨(i,10),(i,11),(i,12)⟩,⟨(i,9),(i,11),(i,12)⟩,⟨(i,9),(i,10),(i,12)⟩]
def links (i : Fin k) : Wiring (Fin k×Fin 13) :=
  [⟨(i,old 4),(i,7),(i,9)⟩,⟨(i,7),(i,8),(i,10)⟩,⟨(i,7),(i,8),(finRotate k i,11)⟩]
def stage (b : Bool) (i : Fin k) := core b i ++ locks i ++ links i
def wiring (k : ℕ) (b : Bool) := (List.finRange k).flatMap (stage b)
def word (k : ℕ) (b : Bool) := emit (wiring k b)

def liftBit (u : Bits (Fin 7)) (j : Fin 13) : Bool :=
  if h:j.val<7 then u ⟨j.val,h⟩ else if j=7 then !(u 4) else if j=8 then u 4 else decide (j=12)

@[simp] theorem old_lift (u : Bits (Fin 7)) (j : Fin 7) : liftBit u (old j)=u j := by
  simp [liftBit,old,j.isLt]

@[simp] theorem lift_h (u : Bits (Fin 7)) : liftBit u 7= !(u 4) := rfl
@[simp] theorem lift_j (u : Bits (Fin 7)) : liftBit u 8=u 4 := rfl
@[simp] theorem lift_a (u : Bits (Fin 7)) : liftBit u 9=false := rfl
@[simp] theorem lift_b (u : Bits (Fin 7)) : liftBit u 10=false := rfl
@[simp] theorem lift_c (u : Bits (Fin 7)) : liftBit u 11=false := rfl
@[simp] theorem lift_d (u : Bits (Fin 7)) : liftBit u 12=true := rfl

private theorem each (b : Bool) (x : Bits (Fin k×Fin 13)) :
    (formula (wiring k b)).eval x=true ↔ ∀i : Fin k,
      (formula (base b)).eval (fun j=>x (i,old j))=true ∧
      (∀t∈locks i,t.Holds x) ∧ (∀t∈links i,t.Holds x) := by
  simp only [checks,wiring,List.mem_flatMap,List.mem_finRange,true_and,stage,List.mem_append,core,List.mem_map]
  constructor
  · intro h i
    exact ⟨fun t ht=>h _ ⟨i,.inl (.inl ⟨t,ht,rfl⟩)⟩,
      fun t ht=>h _ ⟨i,.inl (.inr ht)⟩,fun t ht=>h _ ⟨i,.inr ht⟩⟩
  · rintro h t ⟨i,(⟨u,hu,rfl⟩|hlock)|hlink⟩
    · exact (h i).1 u hu
    · exact (h i).2.1 t hlock
    · exact (h i).2.2 t hlink

abbrev one (a b c : Bool) := a.toNat+b.toNat+c.toNat=1

private theorem lock_values : ∀a b c d : Bool,one b c d → one a c d → one a b d→
    a=false ∧ b=false ∧ c=false ∧ d=true := by decide +kernel

private theorem forced (x : Model (wiring k b)) (i : Fin k) :
    x.val (i,9)=false ∧ x.val (i,10)=false ∧ x.val (i,11)=false ∧ x.val (i,12)=true := by
  have at_i:=((each b x.val).mp x.property i).2.1
  apply lock_values
  · exact at_i ⟨_,_,_⟩ (.head _)
  · exact at_i ⟨_,_,_⟩ (.tail _ (.head _))
  · exact at_i ⟨_,_,_⟩ (.tail _ (.tail _ (.head _)))

private theorem lead_values : ∀a h j : Bool,one a h false → one h j false→h= !a ∧ j=a := by decide +kernel

private theorem followers (x : Model (wiring k b)) (i : Fin k) :
    x.val (i,7)= !x.val (i,old 4) ∧ x.val (i,8)=x.val (i,old 4) := by
  have at_i:=((each b x.val).mp x.property i).2.2
  have first : one (x.val (i,old 4)) (x.val (i,7)) (x.val (i,9)):=at_i ⟨_,_,_⟩ (.head _)
  have next : one (x.val (i,7)) (x.val (i,8)) (x.val (i,10)):=at_i ⟨_,_,_⟩ (.tail _ (.head _))
  rw [(forced x i).1] at first
  rw [(forced x i).2.1] at next
  exact lead_values _ _ _ first next

def install (u : Fin k→Model (base b)) (ij : Fin k×Fin 13) : Bool := liftBit (u ij.1).val ij.2

theorem install_ok (u : Fin k→Model (base b)) : (formula (wiring k b)).eval (install u)=true := by
  apply (each ..).mpr
  intro i
  refine ⟨by simpa only [install,old_lift] using (u i).property,?_,?_⟩
  · intro t none
    simp only [locks,List.mem_cons,List.not_mem_nil,or_false] at none
    rcases none with rfl|rfl|rfl <;> simp [Triple.Holds,install]
  · intro t none
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at none
    rcases none with rfl|rfl|rfl <;> cases h:(u i).val 4 <;>
      simp [Triple.Holds,install,h]

def reduce (x : Model (wiring k b)) (i : Fin k) : Model (base b) :=
  ⟨fun j=>x.val (i,old j),((each b x.val).mp x.property i).1⟩

theorem restore (x : Model (wiring k b)) (i : Fin k) (j : Fin 13) :
    install (reduce x) (i,j)=x.val (i,j) := by
  by_cases low : j.val<7
  · have id_ : old ⟨j.val,low⟩=j:=rfl
    simp only [install,liftBit,low,dif_pos,reduce,id_]
  · obtain ⟨a,c,d,e⟩:=forced x i
    obtain ⟨h,v⟩:=followers x i
    have left : j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by
      apply (by decide : ∀j : Fin 13, ¬ j.val<7 → j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12);exact low
    rcases left with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [install,reduce,h,v,a,c,d,e]

def settingEquiv (k : ℕ) (b : Bool) : (Fin k→Model (base b)) ≃ Model (wiring k b) where
  toFun u:=⟨install u,install_ok u⟩
  invFun x:=reduce x
  left_inv u:=by funext i;exact Subtype.ext (funext (fun j=>old_lift _ j))
  right_inv x:=Subtype.ext (funext (fun ⟨i,j⟩=>restore x i j))

theorem count (k : ℕ) (b : Bool) : models (wiring k b)=(if b then 5 else 0)^k := by
  rw [models,Fintype.card_congr (settingEquiv k b).symm,Fintype.card_fun,Fintype.card_fin]
  exact congrArg (·^k) (local_count b)

theorem verdict (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (word k b) ↔ k=0 ∨ b=true := by
  rw [word,emit_iff,count]
  cases k <;> cases b <;> simp

theorem readout_zero (k : ℕ) (b : Bool) (P : Probe k 13) (small : P.seen.card<k) :
    readout (wiring k b) P=0 :=
  readout_zero_of _ b (settingEquiv k b) (fun _ u=>liftBit u.val) (fun _ _ _=>rfl) P small

theorem same_transcript (D : Experiment k 13 R) :
    D.run (readout (wiring k true))=D.run (readout (wiring k false)) :=
  same_run _ _ _ (fun P h=>(readout_zero _ true P h).trans (readout_zero _ false P h).symm)

end PhysicalPnp.WiringResidue.Connected
