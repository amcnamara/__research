import PhysicalPnp.WiringParityBasis
import PhysicalPnp.ClausePinMatchgateBasis
import PhysicalPnp.ClausePinMatchgateIdentities

/-! Fuse adjacent EXACTLY-ONE and COPY vertices by summing their shared
bit. Of the three two-versus-two cuts of the result, the original
clause/variable cut has rank two and the two crossing cuts have rank three. -/
namespace PhysicalPnp.WiringParityBasis.Fused

open ClausePinMatchgate (Pair flat rotate order place split indicator Gate MGI)

def value (K : Type*) [CommSemiring K] : ClausePinMatchgate.Tensor K :=
  fun a b c d => ∑ t : Bool, exactOne K a b t * copy K t c d

def active : ClausePinMatchgate.Tensor Bool := fun a b c d =>
  ((a ^^ b) && (!c) && (!d)) || ((!a) && (!b) && c && d)

theorem support (K : Type*) [CommSemiring K] : value K=indicator K active := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [value,exactOne,copy,Fintype.sum_bool,indicator,active]

variable {K : Type*} [Field K]

theorem natural_rank : (flat (value K)).rank=2 := by
  let C : Matrix Pair Bool K := fun u t => exactOne K u.1 u.2 t
  let V : Matrix Bool Pair K := fun t v => copy K t v.1 v.2
  have factor : flat (value K)=C*V := rfl
  have hi := (Matrix.rank_mul_le_left C V).trans (Matrix.rank_le_card_width C)
  let L : Matrix Bool Pair K := fun i u => if u=(!i,false) then 1 else 0
  let R : Matrix Pair Bool K := fun v j => if v=(j,j) then 1 else 0
  have clause : L*C=1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      L,C,Matrix.one_apply,exactOne]
  have var : V*R=1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      V,R,Matrix.one_apply,copy]
  have minor : L*(C*V)*R=1 := by rw [←Matrix.mul_assoc L C V,clause,Matrix.one_mul,var]
  have lo := (Matrix.rank_mul_le_left (L*(C*V)) R).trans (Matrix.rank_mul_le_right L (C*V))
  rw [minor,Matrix.rank_one,Fintype.card_bool] at lo
  rw [factor]; exact le_antisymm (by simpa using hi) lo

def cross : ClausePinMatchgate.Tensor Bool := fun a b c d => active a c b d

theorem cross_rank : (flat (indicator K cross)).rank=3 := by
  classical
  let live : Pair → K := fun i => if i=(true,true) then 0 else 1
  let toggle := Equiv.swap ((false,false):Pair) (true,false)
  have raw : flat (indicator K cross)=(Matrix.diagonal live).submatrix (Equiv.refl Pair) toggle := by
    ext ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [raw,Matrix.rank_submatrix,Matrix.rank_diagonal]
  let idx := Equiv.subtypeEquivRight (fun (i : Pair) =>
    show live i≠0 ↔ i≠(true,true) by by_cases eq : i=(true,true) <;> simp [live,eq])
  exact (Fintype.card_congr idx).trans (by decide +kernel)

private def swapPair (s : Bool) : Pair ≃ Pair := if s then Equiv.prodComm Bool Bool else Equiv.refl Pair

private def recut (r s : Bool) (f : ClausePinMatchgate.Tensor V) : ClausePinMatchgate.Tensor V := fun a b c d =>
  f ((swapPair r) (a,b)).1 ((swapPair r) (a,b)).2 ((swapPair s) (c,d)).1 ((swapPair s) (c,d)).2

private theorem recut_rank (r s : Bool) : (flat (indicator K (recut r s cross))).rank=3 := by
  change ((flat (indicator K cross)).submatrix (swapPair r) (swapPair s)).rank=3
  rw [Matrix.rank_submatrix,cross_rank]

private def reverseCut (f : ClausePinMatchgate.Tensor V) : ClausePinMatchgate.Tensor V := fun a b c d => f c d a b

private def Equal (f g : ClausePinMatchgate.Tensor Bool) := ∀ a b c d,f a b c d=g a b c d

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
private theorem layouts : ∀ i j k l : Fin 4,[i,j,k,l].Nodup →
    (if split i j then ∃ r s, Equal (place i j k l active) (recut r s cross)
      else Equal (place i j k l active) active ∨ Equal (place i j k l active) (reverseCut active)) ∧
    (∃ r s, Equal (place i j k l active) (recut r s cross) ∨
      Equal (rotate (place i j k l active)) (recut r s cross)) := by
  unfold Equal
  decide +kernel

private theorem separate (p : Equiv.Perm (Fin 4)) : [p 0,p 1,p 2,p 3].Nodup := by simp [p.injective.eq_iff]

private theorem lift_order {p : Equiv.Perm (Fin 4)} {g : ClausePinMatchgate.Tensor Bool}
    (eq : Equal (order p active) g) : order p (value K)=indicator K g := by
  rw [support]
  funext a b c d
  exact congrArg (fun z : Bool => if z then (1:K) else 0) (eq a b c d)

private theorem lift_rotated {p : Equiv.Perm (Fin 4)} {g : ClausePinMatchgate.Tensor Bool}
    (eq : Equal (rotate (order p active)) g) : rotate (order p (value K))=indicator K g := by
  rw [support]
  funext a b c d
  exact congrArg (fun z : Bool => if z then (1:K) else 0) (eq a b c d)

theorem order_rank (p : Equiv.Perm (Fin 4)) :
    (flat (order p (value K))).rank=if split (p 0) (p 1) then 3 else 2 := by
  have h := (layouts _ _ _ _ (separate p)).1
  cases test : split (p 0) (p 1)
  · simp only [test,Bool.false_eq_true,if_false] at h ⊢
    rcases h with same|rev
    · rw [lift_order (p:=p) same,←support,natural_rank]
    · rw [lift_order (p:=p) rev]
      change (flat (indicator K active)).transpose.rank=2
      rw [Matrix.rank_transpose,←support,natural_rank]
  · simp only [test,if_pos rfl,if_true] at h ⊢
    obtain ⟨r,s,eq⟩ := h
    rw [lift_order (p:=p) eq,recut_rank]

theorem some_contiguous (p : Equiv.Perm (Fin 4)) :
    (flat (order p (value K))).rank=3 ∨ (flat (rotate (order p (value K)))).rank=3 := by
  obtain ⟨r,s,first|second⟩ := (layouts _ _ _ _ (separate p)).2
  · left; rw [lift_order (p:=p) first,recut_rank]
  · right; rw [lift_rotated (p:=p) second,recut_rank]

theorem three_cuts : (flat (value K)).rank=2 ∧
    (flat (order (Equiv.swap 1 2) (value K))).rank=3 ∧ (flat (order (Equiv.swap 1 3) (value K))).rank=3 := by
  exact ⟨natural_rank,(order_rank _).trans rfl,(order_rank _).trans rfl⟩

theorem obstruction (p : Equiv.Perm (Fin 4)) (A B C D : Binary K)
    (a : A.det≠0) (b : B.det≠0) (c : C.det≠0) (d : D.det≠0) :
    ¬Gate (ClausePinMatchgate.change A B C D (order p (value K))) := by
  intro gate
  rcases some_contiguous (K:=K) p with bad|bad
  · exact (ClausePinMatchgate.gate_rank_ne_three _ gate) ((ClausePinMatchgate.change_rank _ _ _ _ a b c d _).trans bad)
  · apply ClausePinMatchgate.gate_rank_ne_three _ (ClausePinMatchgate.gate_rotate _ gate)
    rw [ClausePinMatchgate.rotate_change,ClausePinMatchgate.change_rank _ _ _ _ d a b c,bad]

theorem no_mgi (p : Equiv.Perm (Fin 4)) (A B C D : Binary K) (a : A.det≠0) (b : B.det≠0)
    (c : C.det≠0) (d : D.det≠0) : ¬MGI (ClausePinMatchgate.change A B C D (order p (value K))) :=
  fun law => obstruction p A B C D a b c d (ClausePinMatchgate.gate_of_mgi _ law)

theorem no_synthesis (p : Equiv.Perm (Fin 4)) (A B C D : Binary K) (a : A.det≠0) (b : B.det≠0)
    (c : C.det≠0) (d : D.det≠0) (f : ClausePinMatchgate.Tensor K) (gate : Gate f) :
    ClausePinMatchgate.change A B C D f ≠ order p (value K) := by
  intro eq
  rcases some_contiguous (K:=K) p with bad|bad
  · rw [←eq,ClausePinMatchgate.change_rank _ _ _ _ a b c d] at bad
    exact ClausePinMatchgate.gate_rank_ne_three _ gate bad
  · rw [←eq,ClausePinMatchgate.rotate_change,ClausePinMatchgate.change_rank _ _ _ _ d a b c] at bad
    exact ClausePinMatchgate.gate_rank_ne_three _ (ClausePinMatchgate.gate_rotate _ gate) bad

end PhysicalPnp.WiringParityBasis.Fused
