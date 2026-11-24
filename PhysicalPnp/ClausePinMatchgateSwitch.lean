import PhysicalPnp.ClausePinMatchgate
import PhysicalPnp.ClauseTwoTerminalBoundaryPins

/-! The actual three-setting switch at its four public boundary pins. Its
natural pairing has flattening rank two; each cut which separates both
endpoints of an offered rail has rank three. -/
namespace PhysicalPnp.ClausePinMatchgate

open ClauseTwoTerminal.Pins (readRow)

def pinBits : Tensor Bool := fun a b c d=>(readRow ⟨a,b,c,d⟩).isSome
def indicator (K : Type*) [Zero K] [One K] (f : Tensor Bool) : Tensor K :=
  fun a b c d=>if f a b c d then 1 else 0

def switch (K : Type*) [Zero K] [One K] : Tensor K := indicator K pinBits

/-- p maps each original endpoint to its new boundary position. -/
def place (i j k l : Fin 4) (f : Tensor K) : Tensor K := fun a b c d=>
  let bits := ![a,b,c,d]
  f (bits i) (bits j) (bits k) (bits l)

def order (p : Equiv.Perm (Fin 4)) (f : Tensor K) := place (p 0) (p 1) (p 2) (p 3) f
def split (i j : Fin 4) := decide (i.val<2) ^^ decide (j.val<2)
def crossBits (swap : Bool) : Tensor Bool := fun a b c d=>
  if swap then pinBits a d b c else pinBits a c b d

private def Equal (f g : Tensor Bool) := ∀a b c d,f a b c d=g a b c d

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
private theorem layouts : ∀i j k l : Fin 4,[i,j,k,l].Nodup →
    (if split i j then ∃swap,Equal (place i j k l pinBits) (crossBits swap)
     else Equal (place i j k l pinBits) pinBits) ∧
    (∃ swap,Equal (place i j k l pinBits) (crossBits swap) ∨
       Equal (rotate (place i j k l pinBits)) (crossBits swap)) := by
  unfold Equal
  decide +kernel

private theorem separate (p : Equiv.Perm (Fin 4)) : [p 0,p 1,p 2,p 3].Nodup := by
  simp [p.injective.eq_iff]

variable {K : Type*} [Field K]

private def live (K : Type*) [Zero K] [One K] (i : Pair) : K :=
  if i=(true,true) then 0 else 1

private theorem diag_rank : (Matrix.diagonal (live K)).rank=3 := by
  classical
  rw [Matrix.rank_diagonal]
  let e : {i : Pair // live K i≠0} ≃ {i : Pair // i≠(true,true)} :=
    Equiv.subtypeEquivRight (fun i=>by by_cases h : i=(true,true) <;> simp [live,h])
  exact (Fintype.card_congr e).trans (by decide +kernel)

private theorem cross_rank (s : Bool) : (flat (indicator K (crossBits s))).rank=3 := by
  cases s
  · have raw : flat (indicator K (crossBits false))=Matrix.diagonal (live K) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [raw,diag_rank]
  · have raw : flat (indicator K (crossBits true))=(Matrix.diagonal (live K)).submatrix
          (Equiv.refl Pair) (Equiv.prodComm Bool Bool) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [raw,Matrix.rank_submatrix,diag_rank]

theorem natural_rank : (flat (switch K)).rank=2 := by
  have supported : Supported (switch K) false := by
    intro a b c d no
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact (no rfl).elim
  have even : (evenBlock (switch K)).det= -1 := by
    rw [Matrix.det_fin_two]
    change (1 : K)*0-1*1= -1
    ring
  have odd : oddBlock (switch K)=0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have full := Matrix.rank_of_isUnit (evenBlock (switch K)) ((Matrix.isUnit_iff_isUnit_det _).mpr
    (by simp [even]))
  rw [even_rank _ supported,full,odd,Matrix.rank_zero]
  simp

private theorem lift_equal {p : Equiv.Perm (Fin 4)} {g : Tensor Bool} (eq : Equal (order p pinBits) g) :
    order p (switch K)=indicator K g := by
  funext a b c d
  exact congrArg (fun x : Bool=>if x then (1:K) else 0) (eq a b c d)

private theorem lift_rotated {p : Equiv.Perm (Fin 4)} {g : Tensor Bool} (eq : Equal (rotate (order p pinBits)) g) :
    rotate (order p (switch K))=indicator K g := by
  funext a b c d
  exact congrArg (fun x : Bool=>if x then (1:K) else 0) (eq a b c d)

/-- Exact rank in every external order on the first-two versus last-two cut. -/
theorem order_rank (p : Equiv.Perm (Fin 4)) :
    (flat (order p (switch K))).rank=if split (p 0) (p 1) then 3 else 2 := by
  have h := (layouts _ _ _ _ (separate p)).1
  cases q : split (p 0) (p 1)
  · simp only [q,Bool.false_eq_true,if_false] at h ⊢
    rw [lift_equal (p:=p) h]
    exact natural_rank
  · simp only [q,if_pos rfl] at h ⊢
    obtain ⟨s,eq⟩:=h
    rw [lift_equal (p:=p) eq]
    exact cross_rank _

/-- Every cyclic order exposes rank three at one of two contiguous cuts. -/
theorem some_contiguous (p : Equiv.Perm (Fin 4)) :
    (flat (order p (switch K))).rank=3 ∨ (flat (rotate (order p (switch K)))).rank=3 := by
  obtain ⟨s,h|h⟩ := (layouts _ _ _ _ (separate p)).2
  · exact Or.inl ((congrArg (fun f=> (flat f).rank) (lift_equal (K:=K) (p:=p) h)).trans (cross_rank s))
  · exact Or.inr ((congrArg (fun f=> (flat f).rank) (lift_rotated (K:=K) (p:=p) h)).trans (cross_rank s))

theorem no_order (p : Equiv.Perm (Fin 4)) : ¬Gate (order p (switch K)) := by
  intro gate
  exact (some_contiguous p).elim (gate_rank_ne_three _ gate) (gate_rank_ne_three _ (gate_rotate _ gate))

end PhysicalPnp.ClausePinMatchgate
