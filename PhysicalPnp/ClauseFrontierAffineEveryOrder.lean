import PhysicalPnp.ClauseFrontierAffineClique

/-! A public variable permutation can place the clique reports anywhere.
Complementing all source bits leaves those reports unchanged, and can ensure
that a supplied source satisfies the nonlinear OR. Recording which of the
two complements was used loses at most one bit of the frontier lower bound. -/
namespace PhysicalPnp.ClauseFrontierAffine.Clique

open ClauseFrontierOrder
open ClauseLocalAffine (Bits)
open Std.Sat (CNF)

def changeSources (bit : Bool) (x : Bits (Parity.width v)) (j : Fin (Parity.width v)) : Bool :=
  match (Parity.number v).symm j with
  | .inl _ => x j ^^ bit
  | .inr _ => x j

@[simp] theorem change_data (t : Bool) (x : Bits (Parity.width v)) (i : Fin v) :
    changeSources t x (Parity.data i)=(x (Parity.data i) ^^ t) := by simp [changeSources,Parity.data]
@[simp] theorem change_parity (t : Bool) (x : Bits (Parity.width v)) (i : Parity.Edge v) :
    changeSources t x (Parity.parity i)=x (Parity.parity i) := by simp [changeSources,Parity.parity]

@[simp] theorem change_twice (t : Bool) (x : Bits (Parity.width v)) :
    changeSources t (changeSources t x)=x := by
  funext j; obtain ⟨s,rfl⟩ := (Parity.number v).surjective j
  rcases s with i|e
  · change changeSources t (changeSources t x) (Parity.data i)=_; simp [Parity.data,changeSources]
  · change changeSources t (changeSources t x) (Parity.parity e)=_; simp [Parity.parity,changeSources]

theorem change_core (t : Bool) (x : Bits (Parity.width v)) (ok : (Parity.formula v).eval x=true) :
    (Parity.formula v).eval (changeSources t x)=true := by
  apply (Parity.models ..).mpr
  intro e
  simp only [change_parity,change_data,(Parity.models _ x).mp ok e]
  cases x (Parity.data e.val.1) <;> cases x (Parity.data e.val.2) <;> cases t <;> rfl

theorem change_mix (t : Bool) (U : Finset (Fin (Parity.width v))) (x y : Bits (Parity.width v)) :
    changeSources t (mix U x y)=mix U (changeSources t x) (changeSources t y) := by
  funext j; by_cases h : j∈U <;> simp [changeSources,mix,h]

/-- One optional bit of metadata accounts for globally complementary seeds. -/
theorem marked_suffixes (m : ℕ) (U : Finset (Fin (sites m))) (half : (Parity.inputs U).card=m+2) :
    ∃ (tag : Bits (m+2)→Bool) (seed : Bits (m+2)→Bits (sites m)),
      (∀u,decision (formula m true) U (seed u) (seed u)=true) ∧
      ∀x u v,tag u=tag v→decision (formula m true) U x (seed u)=true→
        decision (formula m true) U x (seed v)=true→u=v := by
  obtain ⟨s,yes,only⟩ := Parity.private_suffixes (m+2) U half
  let tag := fun u=>!(s u (Parity.data (a m)))
  let seed := fun u=>changeSources (tag u) (s u)
  refine ⟨tag,seed,?_,?_⟩
  · intro u
    have orig := yes u
    rw [decision,mix_same] at orig ⊢
    apply (models ..).mpr
    refine ⟨change_core _ _ orig,?_,rfl⟩
    simp [anySource,seed,tag]
  · intro x u v same hu hv
    have undo (t : Bool) (i : Bits (m+2)) (eq : tag i=t)
        (pass : decision (formula m true) U x (seed i)=true) :
        decision (Parity.formula (sources m)) U (changeSources t x) (s i)=true := by
      have core := ((models ..).mp pass).1
      have step := change_core t _ core
      change (Parity.formula (sources m)).eval (changeSources t (mix U x (changeSources (tag i) (s i))))=true at step
      rwa [eq,change_mix,change_twice] at step
    exact only (changeSources (tag u) x) u v (undo _ u rfl hu) (undo _ v same.symm hv)

private theorem fibers {T : Type} [Fintype T] (tag : T→Bool) (C : ℕ)
    (bounded : ∀b,Fintype.card {u // tag u=b}≤C) : Fintype.card T≤2*C := by
  have eq := Fintype.card_congr (Equiv.sigmaFiberEquiv tag).symm
  rw [Fintype.card_sigma,Fintype.sum_bool] at eq
  have p := bounded false; have q := bounded true; omega

theorem colored_frontiers (m : ℕ) (F : LocalReferenceSpin.Formula n) (U : Finset (Fin n))
    (tag : Bits (m+2)→Bool) (seed : Bits (m+2)→Bits n)
    (yes : ∀u,decision F U (seed u) (seed u)=true)
    (only : ∀x u v,tag u=tag v→decision F U x (seed u)=true→decision F U x (seed v)=true→u=v) :
    2^(m+1)≤(rowFrontier F U).card ∧ 2^(m+1)≤(residualFrontier F U).card := by
  classical
  have count {A : Type} [DecidableEq A] (score : Bits n→Finset A)
      (mono : ∀x z y,score x⊆score z→decision F U x y=true→decision F U z y=true) :
      2^(m+1)≤(maxLive score (decision F U)).card := by
    have cap := fibers tag (maxLive score (decision F U)).card (fun b=>
      certified_count score (decision F U) mono (fun u : {x // tag x=b}=>seed u.val)
        (fun u=>seed u.val) (fun u=>yes u.val) (fun x u v hu hv=>Subtype.ext
          (only x u.val v.val (u.property.trans v.property.symm) hu hv)))
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at cap
    rw [show m+2=(m+1)+1 by omega,pow_succ] at cap
    omega
  exact ⟨count _ (rows_mono F U),count _ (residual_mono F U)⟩

theorem frontier_cut (m : ℕ) (U : Finset (Fin (sites m))) (half : (Parity.inputs U).card=m+2) :
    2^(m+1)≤(rowFrontier (formula m true) U).card ∧
    2^(m+1)≤(residualFrontier (formula m true) U).card := by
  obtain ⟨tag,seed,yes,only⟩ := marked_suffixes m U half
  exact colored_frontiers m _ U tag seed yes only

theorem colored_execution (m : ℕ) (F : LocalReferenceSpin.Formula n) (ks : List (Fin n)) (nd : ks.Nodup)
    (tag : Bits (m+2)→Bool) (seed : Bits (m+2)→Bits n)
    (yes : ∀u,decision F ks.toFinset (seed u) (seed u)=true)
    (only : ∀x u v,tag u=tag v→decision F ks.toFinset x (seed u)=true→decision F ks.toFinset x (seed v)=true→u=v) :
    2^(m+1)≤(executed F ks).length := by
  classical
  let fs := executed F ks
  have hit (u : Bits (m+2)) : ∃G∈fs,G.eval (seed u)=true :=
    List.any_eq_true.mp (retains F ks nd _ _ (yes u))
  choose out mem ok using hit
  let id_ (u : Bits (m+2)) : Bool × ↥fs.toFinset := (tag u,⟨out u,List.mem_toFinset.mpr (mem u)⟩)
  have inj : Function.Injective id_ := by
    intro u v h
    have key : tag u=tag v := congrArg Prod.fst h
    have same : out u=out v := congrArg (fun p=>p.2.val) h
    obtain ⟨z,hz⟩ := original_branch F ks nd _ (mem u)
    exact only z u v key ((hz _).symm.trans (ok u)) ((hz _).symm.trans (same.symm ▸ ok v))
  have bound := Fintype.card_le_of_injective id_ inj
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at bound
  rw [show m+2=(m+1)+1 by omega,pow_succ] at bound
  have s := List.toFinset_card_le fs
  change 2^(m+1)≤fs.length
  omega

theorem executed_cut (m : ℕ) (ks : List (Fin (sites m))) (nd : ks.Nodup)
    (half : (Parity.inputs ks.toFinset).card=m+2) :
    2^(m+1)≤(executed (formula m true) ks).length := by
  obtain ⟨tag,seed,yes,only⟩ := marked_suffixes m ks.toFinset half
  exact colored_execution m _ ks nd tag seed yes only

/-- Every public variable order has a cut where both maximal semantic counts
and the actual ordinary no-merge list exceed this exponential threshold. -/
theorem every_order (m : ℕ) (order : Equiv.Perm (Fin (sites m))) :
    ∃t≤sites m, let U:=inspected order t
      2^(m+1)≤(rowFrontier (formula m true) U).card ∧
      2^(m+1)≤(residualFrontier (formula m true) U).card ∧
      2^(m+1)≤(executed (formula m true) (keys order t)).length := by
  obtain ⟨t,le_,half⟩ := Parity.middle (m+2) order
  obtain ⟨x,y⟩ := frontier_cut m (inspected order t) half
  exact ⟨t,le_,x,y,executed_cut m _ (keys_nodup ..) ((keys_set ..).symm ▸ half)⟩

end PhysicalPnp.ClauseFrontierAffine.Clique
