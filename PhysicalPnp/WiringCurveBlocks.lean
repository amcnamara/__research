import PhysicalPnp.WiringCurveReadout

/-! Every three consecutive origins may independently reorder their
outgoing copy wires. A five-bit transfer table forces the incoming and
outgoing bit pairs to agree on all viable transitions. -/
namespace PhysicalPnp.WiringCurve.Blocks

open SharingCircle
open private onehot from PhysicalPnp.WiringCurvePhases

abbrev Program (r : ℕ) := Fin (r+1)→Order 3

def pos (j : Fin (r+1)) (l : Fin 3) : Fin (3*r+3) := ⟨3*j.val+l.val,by omega⟩

def addresses (r : ℕ) : (Fin (r+1) × Fin 3) ≃ Fin (3*r+3) where
  toFun x:=pos x.1 x.2
  invFun i:=(⟨i.val/3,by omega⟩,⟨i.val%3,by omega⟩)
  left_inv:=by rintro ⟨j,l⟩;apply Prod.ext <;> apply Fin.ext <;> dsimp [pos] <;> omega
  right_inv:=by intro i;apply Fin.ext;dsimp [pos];omega

private def rewire (ps : Program r) : Equiv.Perm (Fin (r+1) × Fin 3) where
  toFun x:=(x.1,ps x.1 x.2)
  invFun x:=(x.1,(ps x.1).symm x.2)
  left_inv:=by intro x;simp
  right_inv:=by intro x;simp

def wires (ps : Program r) : Order (3*r+3) :=
  (addresses r).symm.trans ((rewire ps).trans ((addresses r).trans (straight _)))

def file (ps : Program r) := word (rot _) (wires ps)

theorem wire_at (ps : Program r) (j : Fin (r+1)) (l : Fin 3) :
    wires ps (pos j l)=straight _ (pos j (ps j l)) := by
  change wires ps (addresses r (j,l))=_;simp only [wires,Equiv.trans_apply,Equiv.symm_apply_apply];rfl

private theorem turn0 (j : Fin (r+1)) : rot _ (pos j 0)=pos j 1 :=
  finRotate_of_lt (by dsimp [pos];omega)
private theorem turn1 (j : Fin (r+1)) : rot _ (pos j 1)=pos j 2 :=
  finRotate_of_lt (by dsimp [pos];omega)
private theorem turn2 (j : Fin (r+1)) : rot _ (pos j 2)=pos (rot _ j) 0 := by
  obtain ⟨k,hk⟩:=j
  by_cases small:k<r
  · rw [show rot _ (⟨k,hk⟩ : Fin (r+1))=⟨k+1,by omega⟩ from finRotate_of_lt small]
    have next:=@finRotate_of_lt (3*r+2) (3*k+2) (by omega)
    exact next.trans (Fin.ext (by dsimp [pos];omega))
  · obtain rfl:k=r:=by omega
    rw [show rot _ (⟨k,hk⟩ : Fin (k+1))=0 from finRotate_last']
    exact finRotate_last'

private def rules (π : Fin 3→Fin 3) (a b c d e : Bool) : Prop := ∀l : Fin 3,
  (![a,b,c] l).toNat+(![b,c,d] l).toNat+(![c,d,e] (π l)).toNat=1
private instance (p : Fin 3→Fin 3) (a b c d e : Bool) : Decidable (rules p a b c d e) := by
  unfold rules;infer_instance

set_option maxHeartbeats 1400000 in
/-- The next block's first row excludes the boundary pair (true,true).
Among the other three boundaries, all permissible transitions are diagonal. -/
private theorem transfer : ∀(π : Fin 3→Fin 3),Function.Injective π → ∀a b c d e,
    d.toNat+e.toNat≤1 → rules π a b c d e → a=d ∧ b=e ∧ a.toNat+b.toNat+c.toNat=1 := by decide +kernel

private def localBits (a : Data (3*r+3)) (j : Fin (r+1)) (l : Fin 3) := a (pos j l)

private theorem next_copy (a : Data (3*r+3)) (ps : Program r) (j : Fin (r+1)) (l : Fin 3) :
    a (wires ps (pos j l)) = ![localBits a j 2,localBits a (rot _ j) 0,localBits a (rot _ j) 1] (ps j l) := by
  rw [wire_at];generalize ps j l=k;fin_cases k <;> simp [localBits,straight,turn0,turn1,turn2]

private theorem local_rows (ps : Program r) (a : Core (rot _) (wires ps)) (j : Fin (r+1)) :
    localBits a.val j 0=localBits a.val (rot _ j) 0 ∧ localBits a.val j 1=localBits a.val (rot _ j) 1 ∧
    (localBits a.val j 0).toNat+(localBits a.val j 1).toNat+(localBits a.val j 2).toNat=1 := by
  let j':=rot _ j
  apply transfer (ps j) (ps j).injective
  · have h:=a.property (pos j' 0);rw [turn0] at h
    change (a.val (pos j' 0)).toNat+(a.val (pos j' 1)).toNat≤1;omega
  · intro l;have h:=a.property (pos j l);rw [next_copy a.val ps j l] at h
    fin_cases l <;> simpa [localBits,turn0,turn1,turn2] using h

/-- All blocks of any surviving assignment share one period-three phase. -/
theorem exhaustive (ps : Program r) (a : Core (rot _) (wires ps)) : ∃p : Fin 3,a.val=phase p := by
  let x:=localBits a.val
  have firstTwo (j : Fin (r+1)) : x j 0=x 0 0 ∧ x j 1=x 0 1 := by
    induction j using Fin.induction with
    | zero=>exact ⟨rfl,rfl⟩
    | succ i ih=>
      have h:=local_rows ps a i.castSucc
      rw [show rot _ i.castSucc=i.succ from finRotate_of_lt i.isLt] at h
      exact ⟨h.1.symm.trans ih.1,h.2.1.symm.trans ih.2⟩
  have same (j : Fin (r+1)) (l : Fin 3) : x j l=x 0 l := by
    fin_cases l
    · exact (firstTwo j).1
    · exact (firstTwo j).2
    · have initial:=(local_rows ps a 0).2.2;have here:=(local_rows ps a j).2.2
      change (x j 0).toNat+(x j 1).toNat+(x j 2).toNat=1 at here
      change (x 0 0).toNat+(x 0 1).toNat+(x 0 2).toNat=1 at initial
      rw [(firstTwo j).1,(firstTwo j).2] at here
      cases h:x j 2 <;> cases k:x 0 2 <;> simp_all
  obtain ⟨p,hp⟩:=onehot (x 0) (local_rows ps a 0).2.2
  use p;funext i;obtain ⟨⟨j,l⟩,rfl⟩:=(addresses r).surjective i
  change x j l=decide ((3*j.val+l.val)%3=p.val)
  rw [same,hp,Nat.mul_add_mod,Nat.mod_eq_of_lt l.isLt]
  simp [Fin.ext_iff]

end PhysicalPnp.WiringCurve.Blocks
