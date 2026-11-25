import PhysicalPnp.WiringCurveFactors
import PhysicalPnp.WiringCurveFive

/-! Twelve-station blocks may have arbitrary internal copy permutations.
Successor edges around the whole physical circle link neighboring blocks.
Summing the local equations forces the outgoing bit to equal the incoming bit. -/
namespace PhysicalPnp.WiringCrossed

open SharingCircle

abbrev Program (k : ℕ) := Fin k → Order 12
abbrev BlockBits := Fin 12 → Bool

def pos (j : Fin k) (s : Fin 12) : Fin (12*k) := ⟨12*j.val+s.val,by omega⟩

def addresses (k : ℕ) : Fin k × Fin 12 ≃ Fin (12*k) where
  toFun x:=pos x.1 x.2
  invFun i:=(⟨i.val/12,by omega⟩,⟨i.val%12,by omega⟩)
  left_inv:=by rintro ⟨j,s⟩;apply Prod.ext <;> apply Fin.ext <;> dsimp [pos] <;> omega
  right_inv:=by intro i;apply Fin.ext;dsimp [pos];omega

private def within (ps : Program k) : Equiv.Perm (Fin k×Fin 12) where
  toFun x:=(x.1,ps x.1 x.2)
  invFun x:=(x.1,(ps x.1).symm x.2)
  left_inv:=by rintro ⟨j,s⟩;simp
  right_inv:=by rintro ⟨j,s⟩;simp

def wires (ps : Program k) : Order (12*k) := (addresses k).symm.trans ((within ps).trans (addresses k))
def file (ps : Program k) := word (rot _) (wires ps)

@[simp] theorem wire_at (ps : Program k) (j : Fin k) (s : Fin 12) :
    wires ps (pos j s)=pos j (ps j s) := by
  change wires ps (addresses k (j,s))=_
  simp only [wires,Equiv.trans_apply,Equiv.symm_apply_apply];rfl

theorem rotate_value (s : Fin n) : (rot n s).val=if s.val+1<n then s.val+1 else 0 := by
  cases n with
  | zero=>exact Fin.elim0 s
  | succ n=>
    obtain ⟨j,bound⟩:=s
    by_cases inside : j<n
    · rw [show rot (n+1) ⟨j,bound⟩=⟨j+1,by omega⟩ from finRotate_of_lt inside]
      simp [inside]
    · have same : j=n := by omega
      subst j
      rw [show rot (n+1) ⟨n,bound⟩=0 from finRotate_last']
      simp

theorem turn (j : Fin k) (s : Fin 12) :
    rot _ (pos j s)=if s=11 then pos (rot k j) 0 else pos j (rot 12 s) := by
  by_cases last : s=11
  · subst s
    rw [if_pos rfl]
    apply Fin.ext
    rw [rotate_value]
    change (if 12*j.val+11+1<12*k then 12*j.val+11+1 else 0)=12*(rot k j).val+0
    rw [rotate_value]
    split <;> split <;> omega
  · rw [if_neg last]
    have ne : s.val≠11 := fun h=>last (Fin.ext (by exact h))
    have inside : s.val<11 := by omega
    apply Fin.ext
    rw [rotate_value]
    change (if 12*j.val+s.val+1<12*k then 12*j.val+s.val+1 else 0)=12*j.val+(rot 12 s).val
    rw [rotate_value]
    split <;> split <;> omega

def following (x : BlockBits) (outgoing : Bool) (s : Fin 12) :=
  if s=11 then outgoing else x (rot 12 s)

def Local (π : Order 12) (x : BlockBits) (outgoing : Bool) :=
  ∀s, (x s).toNat+(following x outgoing s).toNat+(x (π s)).toNat=1

instance (π : Order 12) (x : BlockBits) (b : Bool) : Decidable (Local π x b) := by
  unfold Local; infer_instance

theorem conserve (π : Order 12) (x : BlockBits) (b : Bool) (ok : Local π x b) : b=x 0 := by
  have last : rot 12 11=0 := by decide
  have atSite (s : Fin 12) :
      (following x b s).toNat+(if s=11 then (x 0).toNat else 0)=
      (x (rot 12 s)).toNat+(if s=11 then b.toNat else 0) := by
    by_cases isLast : s=11 <;> simp [following,isLast,last,add_comm]
  have moved := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 12))=Finset.univ) (fun s _=>atSite s)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Equiv.sum_comp (rot 12) (fun i=>(x i).toNat)] at moved
  have total : (∑s,((x s).toNat+(following x b s).toNat+(x (π s)).toNat))=∑ _ : Fin 12,1 :=
    Finset.sum_congr rfl (fun s _=>ok s)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp π (fun i=>(x i).toNat),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at total
  cases right : b <;> cases left : x 0 <;> simp_all <;> omega

def sectionBits (a : Fin (12*k)→Bool) (j : Fin k) : BlockBits := fun s=>a (pos j s)

theorem sections (ps : Program k) (a : Fin (12*k)→Bool) : Reduced (rot _) (wires ps) a ↔
    ∀j : Fin k, Local (ps j) (sectionBits a j) (sectionBits a (rot _ j) 0) := by
  have followingEq (j : Fin k) (s : Fin 12) : a (rot _ (pos j s)) =
      following (sectionBits a j) (sectionBits a (rot _ j) 0) s := by rw [turn];split <;> simp_all [following,sectionBits]
  constructor
  · intro ok j s
    simpa only [followingEq,wire_at,sectionBits] using ok (pos j s)
  · intro ok i
    obtain ⟨⟨j,s⟩,rfl⟩:=(addresses k).surjective i
    change (a (pos j s)).toNat+ (a (rot _ (pos j s))).toNat+(a (wires ps (pos j s))).toNat=1
    simpa only [followingEq,wire_at,sectionBits] using ok j s

end PhysicalPnp.WiringCrossed
