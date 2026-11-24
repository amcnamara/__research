import PhysicalPnp.TourSwitchOddRing
import Mathlib.Logic.Relation

/-! A directed path exists between every two vertices for every base.
An alternative edge followed by the return path along a finite base cycle
advances one lane within its source layer. Base edges reach every layer. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm TourSwitchLayers Relation

private theorem mapped_walk {R : β → β → Prop} (q : Perm α) (f : α → β)
    (step : ∀ a, ReflTransGen R (f a) (f (q a))) (a : α) (t : ℕ) :
    ReflTransGen R (f a) (f ((q^t) a)) := by
  induction t with
  | zero => exact ReflTransGen.refl
  | succ t ih => rw [pow_succ',mul_apply]; exact ih.trans (step _)

abbrev Path (p : Base m) : Vertex m → Vertex m → Prop := ReflTransGen (fun u v => edge p u v=true)

private theorem forward (p : Base m) (u : Vertex m) : Path p u (lift p u) :=
  ReflTransGen.single (decide_eq_true ⟨rfl,Or.inl rfl⟩)

private theorem backward (p : Base m) (u : Vertex m) : Path p (lift p u) u := by
  have same : (lift p).SameCycle (lift p u) u := sameCycle_apply_left.mpr SameCycle.rfl
  obtain ⟨t,hit⟩ := same.exists_nat_pow_eq
  simpa only [id_eq,hit] using mapped_walk (lift p) id (forward p) (lift p u) t

theorem within_layer (p : Base m) (l a b : Lane m) : Path p (l,a) (l,b) := by
  have changeLane (i : Lane m) : Path p (l,i) (l,rot m i) := by
    have next : Path p (l,i) (lift p (l,rot m i)) :=
      ReflTransGen.single (decide_eq_true ⟨rfl,Or.inr rfl⟩)
    exact next.trans (backward p (l,rot m i))
  obtain ⟨t,hit⟩ := ((TourSwitchSAT.rotation_cycle (side m)).2 (Set.mem_univ a) (Set.mem_univ b)).exists_nat_pow_eq
  simpa only [hit] using mapped_walk (rot m) (fun i => (l,i)) changeLane a t

private theorem layer_pow (p : Base m) (u : Vertex m) (t : ℕ) :
    ((lift p^t) u).1=(rot m^t) u.1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pow_succ',mul_apply,lift,Equiv.coe_fn_mk]; exact congrArg (rot m) ih

theorem strong_coordinates (p : Base m) (u v : Vertex m) : Path p u v := by
  obtain ⟨t,hit⟩ := ((TourSwitchSAT.rotation_cycle (side m)).2 (Set.mem_univ u.1) (Set.mem_univ v.1)).exists_nat_pow_eq
  let w := (lift p^t) u
  have start : Path p u w := mapped_walk (lift p) id (forward p) u t
  have aligned : w.1=v.1 := (layer_pow p u t).trans hit
  have finish : Path p (w.1,w.2) (w.1,v.2) := within_layer p _ _ _
  exact start.trans ((show (w.1,v.2)=v from Prod.ext aligned rfl) ▸ finish)

theorem strongly_connected (e : Fin n ≃ Vertex m) (p : Base m) (i j : Fin n) :
    Relation.ReflTransGen (fun a b => matrix e p a b=true) i j := by
  have lifted := (strong_coordinates p (e i) (e j)).lift e.symm
    (p:=fun a b => matrix e p a b=true)
    (fun a b h => by simpa only [matrix,Equiv.apply_symm_apply] using h)
  simpa only [Equiv.symm_apply_apply] using lifted

end PhysicalPnp.TourSwitchOddRing
