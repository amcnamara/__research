import PhysicalPnp.TourSwitchChartAddress

/-! Validate a three-lane chart against every adjacency bit. The six possible
forbidden permutations are compared with the nine entries to the next layer;
a final square-matrix comparison detects stray edges to other layers. -/
namespace PhysicalPnp.TourSwitchChart

open TourSwitchParse (Board Matrix)
open TourSwitchThree (Vertex Lane Local)

structure Chart (m : ℕ) where
  labels : Raw m ≃ Vertex m
  forbidden : Fin (m+1)→Local

def Exact (A : Matrix (Size m)) (c : Chart m) : Prop :=
  ∀i j,A i j=TourSwitchThree.edge c.forbidden (c.labels i) (c.labels j)

def options : List Local :=
  [1,Equiv.swap 0 1,Equiv.swap 1 2,Equiv.swap 0 2,finRotate 3,(finRotate 3)⁻¹]

theorem mem_options : ∀p : Local,p∈options := by decide +kernel

def fits (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) (p : Local) : Bool :=
  (List.finRange 3).all (fun a=>(List.finRange 3).all fun b=>
    A (e.symm (i,a)) (e.symm (finRotate (m+1) i,b)) == decide (b≠p a))

theorem fits_iff (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) (p : Local) :
    fits A e i p=true ↔
      ∀a b,A (e.symm (i,a)) (e.symm (finRotate (m+1) i,b)) = decide (b≠p a) := by
  simp [fits]

theorem fits_unique (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) {p q : Local}
    (hp : fits A e i p=true) (hq : fits A e i q=true) : p=q := by
  apply Equiv.ext
  intro a
  have hh := ((fits_iff ..).mp hp a (p a)).symm.trans ((fits_iff ..).mp hq a (p a))
  simpa using hh

def missing (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) : Local :=
  (options.find? (fits A e i)).getD 1

theorem missing_eq (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) (i : Fin (m+1)) (p : Local)
    (h : fits A e i p=true) : missing A e i=p := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨p,mem_options p,h⟩)
  simpa [missing,hq] using fits_unique A e i (List.find?_some hq) h

def candidate (A : Matrix (Size m)) (e : Raw m ≃ Vertex m) : Chart m :=
  let choices := Vector.ofFn (missing A e)
  ⟨e,fun i=>choices[i.val]⟩

def verify (A : Matrix (Size m)) (c : Chart m) : Bool :=
  (List.finRange (Size m)).all (fun i=>(List.finRange (Size m)).all fun j=>
    A i j == TourSwitchThree.edge c.forbidden (c.labels i) (c.labels j))

theorem verify_iff (A : Matrix (Size m)) (c : Chart m) : verify A c=true ↔ Exact A c := by
  simp [verify,Exact]

def discover (m : ℕ) (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) : Option (Chart m) := do
  let e ← labeling B r
  let c := candidate A e
  if verify A c then some c else none

theorem discover_sound (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m) {c : Chart m}
    (hit : discover m B A r=some c) : (∀v,c.labels.symm v=address B r v) ∧ Exact A c := by
  cases he : labeling B r with
  | none => simp [discover,he] at hit
  | some e =>
    by_cases h : verify A (candidate A e)=true
    · have eq : candidate A e=c := by simpa [discover,he,h] using hit
      subst c
      exact ⟨labeling_spec B r he,(verify_iff ..).mp h⟩
    · simp [discover,he,h] at hit

theorem discover_complete (B : Board (Size m)) (A : Matrix (Size m)) (r : Raw m)
    (bij : Function.Bijective (address B r)) (f : Fin (m+1)→Local)
    (entries : ∀u v,A (address B r u) (address B r v)=TourSwitchThree.edge f u v) :
    ∃c,discover m B A r=some c ∧ (∀v,c.labels.symm v=address B r v) ∧ c.forbidden=f := by
  obtain ⟨e,he⟩ := labeling_exists B r bij
  have coord := labeling_spec B r he
  have cf (i : Fin (m+1)) : missing A e i=f i := by
    apply missing_eq
    apply (fits_iff ..).mpr
    intro a b
    rw [coord,coord,entries]
    simp [TourSwitchThree.edge]
  have fc : (candidate A e).forbidden=f := by funext i; simp [candidate,cf]
  have ok : Exact A (candidate A e) := by
    intro i j
    rw [fc]
    change A i j=TourSwitchThree.edge f (e i) (e j)
    simpa only [←coord,Equiv.symm_apply_apply] using entries (e i) (e j)
  exact ⟨candidate A e,by simp [discover,he,(verify_iff ..).mpr ok],coord,fc⟩

end PhysicalPnp.TourSwitchChart
