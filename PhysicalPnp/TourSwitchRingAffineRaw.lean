import PhysicalPnp.TourSwitchRingHiddenChart

/-! A raw adjacency file supplies the square dimension, matching directory,
layer boundaries, lane numbering, affine coefficients and the exceptional
layer's location. Each successful result is checked again on that file. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchRawBranch (Hamiltonian)
open TourSwitchWord (side)
open TourSwitchParse (matrix Regular)

private theorem trial_hit (w : Word) {o : Layout (side w.length)} {r : Fin (side w.length)}
    (shape : w.length=side w.length*side w.length) (reg : Regular (matrix (side w.length) w))
    {start : Fin (side w.length)} (ok : Certified (matrix (side w.length) w) start o) (chart : Binding o (rootVector o r b) s)
    (fits : ∀ i : Fin b,(fit (asBank (assemble o (rootVector o r b) s) i.succ)).isSome=true)
    (ham : Hamiltonian (matrix (side w.length) w)) : (trial w o r b s).isSome=true := by
  let rs := rootVector o r b
  let t := asBank (assemble o rs s)
  have flags := (chart.tour_iff ok).mp ham
  obtain ⟨witness,hit⟩ := Option.isSome_iff_exists.mp
    ((backend_complete t chart.actions chart.cells fits).mpr flags)
  have cycle := backend_sound t chart.actions chart.cells witness hit
  have verified := (TourSwitchRawBranch.verify_iff w (output o rs witness)).mpr
    ⟨shape,reg,_,chart.writes witness,chart.covered _ ok,
      (TourSwitchPresentation.conjugate_tour chart.numbering _).mpr cycle⟩
  change (((backend t).map (output o rs)).filter (TourSwitchRawBranch.verify w)).isSome=true
  rw [hit]
  simp [Option.filter,verified]

theorem solve_sound (w : Word) (found : (solve w).isSome=true) :
    Hamiltonian (matrix (side w.length) w) := by
  obtain ⟨ans,h⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨_,_,p,_,allowed,single⟩ := (TourSwitchRawBranch.verify_iff w ans).mp (solve_verified w ans h)
  exact ⟨p,allowed,single⟩

/-- For arbitrary vertex labels, every generating relative step may have
its own modular increment. All but a single unknown layer have affine
arrows with a common unit slope at that layer. No chart enters `solve`. -/
theorem solve_iff (w : Word) (e : Fin (side w.length) ≃ Vertex k s) (first second : Arrows k s)
    (square : w.length=side w.length*side w.length) (reg : Regular (matrix (side w.length) w))
    (model : Presents (matrix (side w.length) w) e first second) (steps : UnitSteps first second)
    (exception : ∃ ex,∀ l, l≠ex → AffineAt first second l) :
    (solve w).isSome=true ↔ Hamiltonian (matrix (side w.length) w) := by
  refine ⟨solve_sound w,fun ham => ?_⟩
  obtain ⟨o,found,ok,classes,ordered⟩ := recovered w e first second square reg model steps.genuine
  obtain ⟨ex,aff⟩ := exception
  let oriented := readAs_orientation w e first second model steps.genuine o found
  have reading : read w=some o := by simpa [readAs] using found
  have len : o.layers.length=k+1 := by simpa only [List.length_map,List.length_iterate] using congrArg List.length ordered
  let t := e.symm (ex,0)
  let r := o.owner.get t
  have member : r∈o.layers := ok.covers t
  have position : (e r).1=ex := (owner_layer ok classes t).trans (by simp [t])
  obtain ⟨chart,good⟩ := bind_hidden ok classes oriented steps r member
  have tail (i : Fin k) : i.succ+(e r).1 ≠ ex := by
    rw [position]
    intro h
    exact Fin.succ_ne_zero i (add_right_cancel (b:=ex) (by simpa only [zero_add] using h))
  have success := trial_hit w square reg ok chart (fun i => good i.succ (aff _ (tail i))) ham
  have lanes := members_size ok classes r member
  unfold solve
  rw [reading]
  change (searchLayout w o).isSome=true
  unfold searchLayout
  dsimp only
  cases h : o.layers.findSome? _ with
  | some ans => rfl
  | none =>
    have no := List.findSome?_eq_none_iff.mp h r member
    rw [len,lanes] at no
    simp only [Nat.add_sub_cancel] at no
    rw [no] at success
    contradiction

/-- The same theorem directly on any permutation of the input vertex
numbers. Two or more layers and lanes ensure the public regularity test. -/
theorem encoded_iff (A : TourSwitchParse.Matrix n) (e : Fin n ≃ Vertex k s) (first second : Arrows k s)
    (model : Presents A e first second) (steps : UnitSteps first second)
    (exception : ∃ ex,∀ l,l≠ex → AffineAt first second l) (layers : 0<k) (lanes : 0<s) :
    (solve (TourSwitchWord.encode A)).isSome=true ↔ Hamiltonian A := by
  let w := TourSwitchWord.encode A
  have shape : w.length=n*n := TourSwitchWord.encode_length A
  have dim : side w.length=n := shape ▸ TourSwitchWord.side_square n
  have matrix_eq : matrix n w=A := TourSwitchWord.matrix_encode A
  have general (m : ℕ) (dim_ : side w.length=m) (e' : Fin m ≃ Vertex k s)
      (len : w.length=m*m) (reg : Regular (matrix m w)) (mod_ : Presents (matrix m w) e' first second) :
      (solve w).isSome=true ↔ Hamiltonian (matrix m w) := by
    subst m
    exact solve_iff w e' first second len reg mod_ steps exception
  change (solve w).isSome=true ↔ Hamiltonian A
  rw [←matrix_eq] at model
  exact (general n dim e shape (regular model steps.genuine layers lanes) model).trans (congrArg Hamiltonian matrix_eq).to_iff

/-- The relative map may come from an arbitrary exceptional permutation
and its translate. The generating increment follows from its full orbit. -/
def RotationAt (first second : Arrows k s) (l : Fin (k+1)) : Prop :=
  ∃ d : TourSwitchTranslation.Lane s,∀a,twist first second l false a=a+d

theorem AffineAt.rotation {first second : Arrows k s} {l : Fin (k+1)}
    (h : AffineAt first second l) : RotationAt first second l := by
  obtain ⟨c,u,at_⟩ := h
  let inv : TourSwitchTranslation.Lane s := ↑u.unit⁻¹
  let d := inv*(c.second-c.first)
  have cancel : c.scale*inv=1 := Units.mul_inv_of_eq u.unit_spec
  have shift : c.scale*d=c.second-c.first := by
    change c.scale*(inv*(c.second-c.first))=_
    rw [←mul_assoc,cancel,one_mul]
  refine ⟨d,fun a => (offer first second l false).injective ?_⟩
  change offer first second l false ((offer first second l false).symm (offer first second l true a))=_
  rw [Equiv.apply_symm_apply,at_,at_]
  change c.scale*a+c.second=c.scale*(a+d)+c.first
  rw [mul_add,shift]
  abel

theorem steps_of_rotations {first second : Arrows k s} (genuine : Genuine first second)
    (rotations : ∀ l,RotationAt first second l) : UnitSteps first second := by
  intro l
  obtain ⟨d,h⟩ := rotations l
  have eq : twist first second l false=(TourSwitchTranslation.Motion.mk false d).perm := Equiv.ext h
  have single := genuine l
  change (twist first second l false).IsCycleOn Set.univ at single
  rw [eq,TourSwitchTranslation.rotation_iff,TourSwitchTranslation.inverse_iff] at single
  exact ⟨single.unit,fun a => (h a).trans (congrArg (a+·) single.unit_spec.symm)⟩

theorem encoded_hidden (A : TourSwitchParse.Matrix n) (e : Fin n ≃ Vertex k s) (first second : Arrows k s)
    (model : Presents A e first second) (genuine : Genuine first second)
    (hidden : ∃ ex,RotationAt first second ex ∧ ∀ l,l≠ex → AffineAt first second l)
    (layers : 0<k) (lanes : 0<s) :
    (solve (TourSwitchWord.encode A)).isSome=true ↔ Hamiltonian A := by
  obtain ⟨ex,special,aff⟩ := hidden
  apply encoded_iff A e first second model _ ⟨ex,aff⟩ layers lanes
  apply steps_of_rotations genuine
  intro l
  by_cases h : l=ex
  · exact h ▸ special
  · exact (aff l h).rotation

end PhysicalPnp.TourSwitchRingDiscovery
