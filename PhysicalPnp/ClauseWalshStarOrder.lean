import PhysicalPnp.ClauseWalshStarParameters
import PhysicalPnp.ParityBasisCut

/-! Two permutations of the very same star check columns. Each arm reads one
shared hub bit, one leaf bit and their pair bit. The constraints characterize
exactly the outcomes of the original public Walsh rows. -/

namespace PhysicalPnp.ClauseWalshStarOrder

open ClauseWalshStar (rows hub pair keys)
open ParityCutRank (Space bit word columnMap)
open ParityBasis (masked)
open ClauseWalsh (parity)

inductive Order where | grouped | separated
  deriving DecidableEq, Repr

abbrev Tag (b : ℕ) := Option (Fin b × Bool)

def support : Tag b→Finset (Fin (b+1))
  | none => {hub b}
  | some (i,false) => {i.succ}
  | some (i,true) => pair i

theorem actual_rows (b : ℕ) (nonempty : 0<b) (s : Finset (Fin (b+1))) :
    s∈rows b ↔ ∃ t : Tag b,support t=s := by
  rw [(ClauseWalshStar.rows_perm b nonempty).mem_iff,List.mem_cons,ClauseWalshStar.key_kind]
  constructor
  · rintro (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some (i,false),rfl⟩
    · exact ⟨some (i,true),rfl⟩
  · rintro ⟨(_|⟨i,v⟩),rfl⟩
    · exact .inl rfl
    · cases v
      · exact .inr (.inl ⟨i,rfl⟩)
      · exact .inr (.inr ⟨i,rfl⟩)

def offset (o : Order) : Tag b→ℕ
  | none => 0
  | some (i,side) =>
    match o,side with
    | .grouped,false => 2*i.val+1
    | .grouped,true => 2*i.val+2
    | .separated,false => i.val+1
    | .separated,true => b+i.val+1

def slot (o : Order) (t : Tag b) : Fin (2*b+1) :=
  ⟨offset o t,by
    rcases t with _|⟨i,v⟩
    · simp [offset]
    · have h := i.isLt
      cases o <;> cases v <;> dsimp [offset] <;> omega⟩

theorem slot_injective (o : Order) : Function.Injective (slot (b:=b) o) := by
  intro t u h
  have e := congrArg Fin.val h
  clear h
  change offset o t=offset o u at e
  rcases t with _|⟨i,x⟩ <;> rcases u with _|⟨j,y⟩
  · rfl
  · cases o <;> cases y <;> dsimp [offset] at e <;> omega
  · cases o <;> cases x <;> dsimp [offset] at e <;> omega
  · have hi := i.isLt
    have hj := j.isLt
    cases o <;> cases x <;> cases y <;> dsimp [offset] at e
    all_goals have ij : i.val=j.val := by omega
    all_goals obtain rfl := Fin.ext ij
    all_goals first | rfl | omega

theorem slot_bijective (o : Order) : Function.Bijective (slot (b:=b) o) := by
  apply (Fintype.bijective_iff_injective_and_card ..).mpr
  exact ⟨slot_injective _,by simp [Tag,Fintype.card_prod,Nat.mul_comm]⟩

noncomputable def slotEquiv (b : ℕ) (o : Order) : Tag b ≃ Fin (2*b+1) :=
  Equiv.ofBijective _ (slot_bijective o)

@[simp] theorem same_slot (o : Order) (t u : Tag b) : slot o t=slot o u ↔ t=u := (slot_injective o).eq_iff

def columns (b : ℕ) (o : Order) (j : Fin (2*b+1)) (i : Fin b) : Bool :=
  decide (j=slot o none ∨ j=slot o (some (i,false)) ∨ j=slot o (some (i,true)))

@[simp] theorem hub_column (o : Order) (i : Fin b) : columns b o (slot o none) i=true := by simp [columns]

@[simp] theorem arm_column (o : Order) (i j : Fin b) (v : Bool) :
    columns b o (slot o (some (j,v))) i=decide (j=i) := by cases v <;> simp [columns]

def before (t d : ℕ) : Finset (Fin t) := Finset.univ.filter (fun i=>i.val<d)
def after (t d : ℕ) : Finset (Fin t) := Finset.univ.filter (fun i=>d ≤ i.val)

def left (o : Order) (d : ℕ) : Space (2*b+1)→Space b :=
  columnMap (masked (columns b o) (before _ d))

def right (o : Order) (d : ℕ) (target : Space b) (x : Space (2*b+1)) : Space b :=
  target-columnMap (masked (columns b o) (after _ d)) x

def live (o : Order) (d : ℕ) (target : Space b) := ParityCutStates.live (left o d) (right o d target)

private def sel (S : Finset (Fin t)) (x : Space t) (j : Fin t) : ZMod 2 := if j∈S then x j else 0

theorem masked_value (o : Order) (S : Finset (Fin (2*b+1))) (x : Space (2*b+1)) (i : Fin b) :
    columnMap (masked (columns b o) S) x i=
      sel S x (slot o none)+sel S x (slot o (some (i,false)))+sel S x (slot o (some (i,true))) := by
  let h : Fin (2*b+1) := slot o none
  let a := slot o (some (i,false))
  let c := slot o (some (i,true))
  have ha : h≠a := by simp [h,a]
  have hc : h≠c := by simp [h,c]
  have ac : a≠c := by simp [a,c]
  have each (j : Fin (2*b+1)) :
      x j * bit (masked (columns b o) S j i)=
        (if j=h then sel S x h else 0)+(if j=a then sel S x a else 0)+(if j=c then sel S x c else 0) := by
    have arg : masked (columns b o) S j i=(if j∈S then decide (j=h ∨ j=a ∨ j=c) else false) := by
      by_cases mem : j∈S <;> simp [masked,columns,ParityBasis.zero,mem,h,a,c]
    rw [arg]
    by_cases e : j=h
    · subst j; by_cases mem : h∈S <;> simp [sel,mem,ha,hc]
    by_cases f : j=a
    · subst j; by_cases mem : a∈S <;> simp [sel,mem,e,ac]
    by_cases g : j=c
    · subst j; by_cases mem : c∈S <;> simp [sel,mem,e,f]
    by_cases mem : j∈S <;> simp [e,f,g,mem]
  change (∑ j,x j*bit (masked (columns b o) S j i))=_
  simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,h,a,c]

theorem left_value (o : Order) (d : ℕ) (x : Space (2*b+1)) (i : Fin b) :
    left o d x i=
      (if 0<d then x (slot o none) else 0)+
      (if offset o (some (i,false))<d then x (slot o (some (i,false))) else 0)+
      (if offset o (some (i,true))<d then x (slot o (some (i,true))) else 0) := by
  simp only [left,masked_value,sel,before,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem right_value (o : Order) (d : ℕ) (target : Space b) (x : Space (2*b+1)) (i : Fin b) :
    right o d target x i=target i-(
      (if d≤0 then x (slot o none) else 0)+
      (if d≤offset o (some (i,false)) then x (slot o (some (i,false))) else 0)+
      (if d≤offset o (some (i,true)) then x (slot o (some (i,true))) else 0)) := by
  simp only [right,Pi.sub_apply,masked_value,sel,after,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem check_word (o : Order) (x : Fin (2*b+1)→Bool) (i : Fin b) :
    ParityMinimum.syndrome (columns b o) x i=
      (x (slot o none) ^^ x (slot o (some (i,false))) ^^ x (slot o (some (i,true)))) := by
  have all : masked (columns b o) Finset.univ=columns b o := by funext j; simp [masked]
  have actual := congrFun (ParityCutRank.syndrome_map (columns b o) x) i
  apply bit.injective
  change bit (ParityMinimum.syndrome (columns b o) x i)=_ at actual
  have restricted := masked_value o Finset.univ (word _ x) i
  rw [all] at restricted
  rw [restricted] at actual
  simp only [sel,Finset.mem_univ,if_true] at actual
  simpa only [ParityCutRank.bit_add] using actual

/-- A forward syndrome on the named outcome bits vanishes precisely when a
single assignment realizes every hub, leaf and pair measurement. -/
theorem zero_iff (o : Order) (z : Fin (2*b+1)→Bool) :
    ParityMinimum.syndrome (columns b o) z=ParityMinimum.zero b ↔
      ∃ x : Fin (b+1)→Bool,∀ t : Tag b,parity (support t) x=z (slot o t) := by
  constructor
  · intro good
    let x : Fin (b+1)→Bool := Fin.cons (z (slot o none)) (fun i : Fin b=>z (slot o (some (i,false))))
    refine ⟨x,?_⟩
    rintro (_|⟨i,v⟩)
    · simp [support,x,hub]
    · cases v
      · simp [support,x]
      · have h := congrFun good i
        rw [check_word] at h
        change (_ ^^ _ ^^ _)=false at h
        change parity (pair i) x=_
        rw [ClauseWalshStar.pair_parity]
        change (z (slot o none) ^^ z (slot o (some (i,false))))=z (slot o (some (i,true)))
        have cancel (a b : Bool) : (a ^^ b)=false → a=b := by revert a b; decide
        exact cancel _ _ h
  · rintro ⟨x,h⟩
    funext i
    have a := h none
    have v := h (some (i,false))
    have p := h (some (i,true))
    simp only [support,ClauseWalsh.parity_singleton,ClauseWalshStar.pair_parity] at a v p
    simp only [check_word,ParityMinimum.zero,←a,←v,←p,Bool.xor_self]

theorem repaired_iff (o : Order) (err want : Fin (2*b+1)→Bool) :
    ParityMinimum.syndrome (columns b o) err=ParityMinimum.syndrome (columns b o) want ↔
      ∃ x : Fin (b+1)→Bool,∀ t : Tag b,
        parity (support t) x=(err (slot o t) ^^ want (slot o t)) := by
  let z := ParityMinimum.add err want
  change _ ↔ ∃ x : Fin (b+1)→Bool,∀t,parity (support t) x=z (slot o t)
  rw [←zero_iff o z]
  have cancel (a b c d e f : Bool) :
      (((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f))=false ↔ (a ^^ c ^^ e)=(b ^^ d ^^ f) := by
    revert a b c d e f; decide
  constructor
  · intro h
    funext i
    have e := congrFun h i
    simp only [check_word] at e
    simpa only [z,ParityMinimum.add,ParityMinimum.zero,check_word] using (cancel _ _ _ _ _ _).mpr e
  · intro h
    funext i
    have e := congrFun h i
    simp only [z,ParityMinimum.add,ParityMinimum.zero,check_word] at e
    simpa only [check_word] using (cancel _ _ _ _ _ _).mp e

/-- Read an arbitrary report on support names in either public order. -/
noncomputable def reorder (o : Order) (z : Finset (Fin (b+1))→Bool) (j : Fin (2*b+1)) : Bool :=
  z (support ((slotEquiv b o).symm j))

theorem zero_on_raw_rows (o : Order) (nonempty : 0<b) (z : Finset (Fin (b+1))→Bool) :
    ParityMinimum.syndrome (columns b o) (reorder o z)=ParityMinimum.zero b ↔
      ∃ x : Fin (b+1)→Bool,∀ s∈rows b,parity s x=z s := by
  have pull (t : Tag b) : reorder o z (slot o t)=z (support t) :=
    congrArg (fun u=>z (support u)) ((slotEquiv b o).symm_apply_apply t)
  rw [zero_iff]
  simp only [pull]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun s mem=>?_⟩
    obtain ⟨t,rfl⟩ := (actual_rows b nonempty s).mp mem
    exact h t
  · rintro ⟨x,h⟩
    exact ⟨x,fun t=>h (support t) ((actual_rows b nonempty (support t)).mpr ⟨t,rfl⟩)⟩

end PhysicalPnp.ClauseWalshStarOrder
