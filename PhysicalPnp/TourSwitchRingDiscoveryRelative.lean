import PhysicalPnp.TourSwitchRingDiscoveryRaw

/-! The parser may choose either orientation of an alternating cycle.
Within a layer that choice is uniform. The returned source-relative map
therefore agrees with the hidden relative permutation or with its inverse. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open Equiv Equiv.Perm
open TourSwitchParse (Board Matrix Directory Represents)

def offer (first second : Arrows k s) (l : Fin (k+1)) (b : Bool) :=
  if b then second l else first l

def twist (first second : Arrows k s) (l : Fin (k+1)) (b : Bool) : Perm (Fin (s+1)) :=
  (offer first second l b)⁻¹ * offer first second l (!b)

theorem twist_true (first second : Arrows k s) (l : Fin (k+1)) :
    twist first second l true=(twist first second l false)⁻¹ := by simp [twist,offer]

def OrientedAt (o : Layout n) (e : Fin n ≃ Vertex k s) (first second : Arrows k s)
    (l : Fin (k+1)) (flip : Bool) : Prop :=
  ∀ a, let u := e.symm (l,a)
       e (o.first.get u)=(finRotate _ l, offer first second l flip a) ∧
       e (o.second.get u)=(finRotate _ l, offer first second l (!flip) a) ∧
       e (o.relative.get u)=(l,twist first second l flip a)

theorem snapshot_orientation {B : Board n} (D : Directory B) (start : Fin n) (spec : Represents B A)
    {e : Fin n ≃ Vertex k s} {first second : Arrows k s} (model : Presents A e first second)
    (genuine : Genuine first second) (l : Fin (k+1)) :
    ∃ flip, OrientedAt (snapshot D start) e first second l flip := by
  let src (a : Fin (s+1)) := e.symm (l,a)
  let d (a : Fin (s+1)) := (e (B.base (src a))).2
  have h0 (a : Fin (s+1)) :
      (e (B.base (src a))).1=finRotate _ l ∧ (d a=first l a ∨ d a=second l a) := by
    simpa only [src,d,Equiv.apply_symm_apply] using (model (src a) _).mp ((spec _ _).mpr (Or.inl rfl))
  have h1 (a : Fin (s+1)) :
      (e (B.base (B.switch (src a)))).1=finRotate _ l ∧
      ((e (B.base (B.switch (src a)))).2=first l a ∨ (e (B.base (B.switch (src a)))).2=second l a) := by
    simpa only [src,Equiv.apply_symm_apply] using (model (src a) _).mp ((spec _ _).mpr (Or.inr rfl))
  have inj : Function.Injective d := by
    intro a b ab
    have h := e.symm.injective (B.base.injective (e.injective (Prod.ext ((h0 a).1.trans (h0 b).1.symm) ab)))
    exact congrArg Prod.snd h
  have linked : TourSwitchExceptionalGraph.LinkedPair (offer first second l) := Or.inr (genuine l)
  obtain ⟨f,picked⟩ := TourSwitchExceptionalGraph.uniform_pair (offer first second l) linked d inj (fun a => (h0 a).2)
  have baseMap (a : Fin (s+1)) :
      e (B.base (src a))=(finRotate _ l, offer first second l f a) := Prod.ext (h0 a).1 (picked a)
  have altMap (a : Fin (s+1)) :
      e (B.base (B.switch (src a)))=(finRotate _ l, offer first second l (!f) a) := by
    apply Prod.ext (h1 a).1
    have diff : (e (B.base (B.switch (src a)))).2≠offer first second l f a := by
      intro eq
      apply B.moves (src a)
      exact B.base.injective (e.injective ((Prod.ext (h1 a).1 eq).trans (baseMap a).symm))
    cases f with
    | false => exact (h1 a).2.resolve_left diff
    | true => exact (h1 a).2.resolve_right diff
  refine ⟨f,fun a => ?_⟩
  simp [snapshot,Vector.get]
  refine ⟨by simpa [src] using baseMap a,by simpa [src] using altMap a,?_⟩
  let b := (e (B.switch (src a))).2
  have layer : (e (B.switch (src a))).1=l := by simpa [src] using switch_layer spec model (src a)
  have again : src b=B.switch (src a) := e.injective (by
    change e (e.symm (l,b))=e (B.switch (src a))
    rw [e.apply_symm_apply]
    exact Prod.ext layer.symm rfl)
  have same := (baseMap b).symm
  rw [again] at same
  have y := congrArg Prod.snd (same.trans (altMap a))
  refine Prod.ext layer ((offer first second l f).injective ?_)
  change offer first second l f b = offer first second l f ((offer first second l f).symm _)
  rwa [Equiv.apply_symm_apply]

theorem readAs_orientation (w : Word) (e : Fin n ≃ Vertex k s) (first second : Arrows k s)
    (model : Presents (TourSwitchParse.matrix n w) e first second) (genuine : Genuine first second)
    (o : Layout n) (hit : readAs n w=some o) (l : Fin (k+1)) :
    ∃ f, OrientedAt o e first second l f := by
  by_cases dim : TourSwitchWord.side w.length=n
  · rw [readAs_eq w dim,at_value _ _ (origin e).isLt] at hit
    obtain ⟨B,parsed,compiled⟩ := Option.bind_eq_some.mp hit
    let spec := TourSwitchParse.parse_spec _ _ B parsed
    have ok := discover_genuine B.directory (origin e) spec model genuine
    change discover B.directory (origin e) = some o at compiled
    rw [ok] at compiled
    obtain rfl := Option.some.inj compiled
    exact snapshot_orientation _ _ spec model genuine l
  · simp [readAs,dim] at hit

end PhysicalPnp.TourSwitchRingDiscovery
