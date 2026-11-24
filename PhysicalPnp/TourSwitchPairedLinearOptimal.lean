import PhysicalPnp.TourSwitchPairedLinear

/-! Optimality in the same forward matrix model as the executable program.
After the first switch the two reachable vectors must be distinct: a fixed
suffix separates them. Both must also be nonzero: another fixed suffix
accepts them both. A binary vector space of dimension at most one has at
most one nonzero vector. -/
namespace PhysicalPnp.TourSwitchPairedLinear

open TourSwitchBasis (K Vec Operator Layer follow dot)
open TourSwitchWeights.Paired (Key Allowed setting naming)
open TourSwitchLaneIndex (Block)
open TourSwitchParse (Board Directory Represents)
open TourSwitchPaired (Vertex)
open private ordered_rows from PhysicalPnp.TourSwitchPairedLinear

private def zeroPoint (d : ℕ) : Vec d := Vector.ofFn (fun _ => 0)

private theorem apply_zero (A : Operator d) : TourSwitchBasis.apply A (zeroPoint d)=zeroPoint d := by
  apply Vector.ext
  intro i hi
  change (TourSwitchBasis.apply A (zeroPoint d)).get ⟨i,hi⟩=(zeroPoint d).get ⟨i,hi⟩
  rw [TourSwitchBasis.apply_get]
  simp [zeroPoint,Vector.get]

private theorem zero_rejects (out : Vec d) (ops : List (Layer d)) (flags : List Bool) :
    (follow (zeroPoint d) ops flags).map (dot out)≠some 1 := by
  induction ops generalizing flags with
  | nil =>
    cases flags <;> simp [follow,dot,zeroPoint,Vector.get]
  | cons A rest ih =>
    cases flags with
    | nil => simp [follow]
    | cons b bs => simpa only [follow,apply_zero] using ih bs

private theorem tiny_unique (small : d≤1) (v w : Vec d)
    (hv : v≠zeroPoint d) (hw : w≠zeroPoint d) : v=w := by
  cases d with
  | zero => exact Vector.ext fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ d =>
    obtain rfl : d=0 := by omega
    have atOne (v : Vec 1) (nonzero : v≠zeroPoint 1) : v.get 0=1 := by
      apply (TourSwitchBasis.zero_or_one _).resolve_left
      intro z
      apply nonzero
      apply Vector.ext
      intro i hi
      obtain rfl : i=0 := by omega
      change v.get 0=(zeroPoint 1).get 0
      simpa only [zeroPoint,Vector.get,Vector.getElem_ofFn] using z
    apply Vector.ext
    intro i hi
    obtain rfl : i=0 := by omega
    exact (atOne v hv).trans (atOne w hw).symm

/-- Three choices pass and the joint choice fails. The remaining input can
be held fixed. Even if the stored labels at either switch are reversed,
an exact linear program for this restricted experiment needs two coordinates. -/
theorem probe_lower (start out : Vec d) (ops : List (Layer d)) (l r : Bool → Bool)
    (tail : List Bool) (correct : ∀ x y,
      (follow start ops (l x :: r y :: tail)).map (dot out)=some 1 ↔ (x=true → y=false)) :
    2≤d := by
  cases ops with
  | nil => simpa [follow] using (correct false false).mpr (by simp)
  | cons A rest =>
    let after (x : Bool) := TourSwitchBasis.apply (A (l x)) start
    have test (x y : Bool) : (follow (after x) rest (r y :: tail)).map (dot out)=some 1 ↔
        (x=true → y=false) := correct x y
    have nz (x : Bool) : after x ≠ zeroPoint d := by
      intro h
      have hit := (test x false).mpr (by simp)
      rw [h] at hit
      exact zero_rejects out rest _ hit
    by_contra! small
    have same := tiny_unique (by omega) (after false) (after true) (nz false) (nz true)
    have hit := (test false true).mpr (by simp)
    rw [same] at hit
    exact Bool.noConfusion ((test true true).mp hit rfl)

private def vary (base : Key m → Bool) (x y : Bool) (k : Key m) : Bool :=
  if k.2=0 then base k ^^ (if k.1=0 then x else y) else base k

private theorem vary_allowed (base : Key m → Bool) (x y : Bool) :
    Allowed base (vary base x y) ↔ (x=true → y=false) := by
  have cancel (a b : Bool) : ((a ^^ b) ^^ a)=b := by cases a <;> cases b <;> rfl
  constructor
  · intro h
    simpa [vary,cancel] using h 0
  · intro h i
    by_cases zero : i=0
    · subst i
      simpa [vary,cancel] using h
    · simp [vary,zero]

private def fixedTail (base : Key m → Bool) : List Bool :=
  (List.finRange m).flatMap (fun i => [base (0,i.succ),base (1,i.succ)])

private theorem vary_bits (base : Key m → Bool) (x y : Bool) :
    bits (vary base x y)=(base (0,0) ^^ x) :: (base (1,0) ^^ y) :: fixedTail base := by
  rw [bits,ordered_rows,List.finRange_succ]
  simp [vary,fixedTail,List.flatMap_map,Function.comp_def]

/-- Every program on the actual chronological bits has dimension at least
two when it is correct on all choices, for any fixed set of base flips. -/
theorem dimension_lower (base : Key m → Bool) (start out : Vec d) (ops : List (Layer d))
    (correct : ∀ use : Key m → Bool,
      (follow start ops (bits use)).map (dot out)=some 1 ↔ Allowed base use) :
    2≤d := by
  apply probe_lower start out ops (fun x => base (0,0) ^^ x) (fun y => base (1,0) ^^ y) (fixedTail base)
  intro x y
  rw [←vary_bits,correct,vary_allowed]

/-- The lower bound and the constructive two-coordinate program apply to
the same successors in the same raw graph under every supplied numbering. -/
theorem represented_dimension {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) :
    IsLeast {d : ℕ | ∃ (start out : Vec d) (ops : List (Layer d)), ∀ use : Key m → Bool,
      (follow start ops (bits use)).map (dot out)=some 1 ↔
      (TourSwitchWeights.successor D (use ∘ naming D e spec)).IsCycleOn Set.univ} 2 := by
  refine ⟨⟨seed,seed,layers (setting e B.base),exact_relative D e spec⟩,?_⟩
  rintro d ⟨start,out,ops,correct⟩
  exact dimension_lower (setting e B.base) start out ops
    (fun use => (correct use).trans (TourSwitchWeights.Paired.relative_tour D e spec use))

end PhysicalPnp.TourSwitchPairedLinear
