import PhysicalPnp.ClauseLocalAffineEquations

/-! Try one Gaussian candidate and test that same assignment in every
original block. This is complete for affine tables and whenever the necessary
equations of a satisfiable input fix all data bits. -/
namespace PhysicalPnp.ClauseLocalAffine

structure Report (n : ℕ) where
  result : Option (Bits n)
  wordsChecked : ℕ

def validates (bs : List (Block n)) (x : Bits n) := bs.all (fun B=>B.read x)

theorem validates_iff (bs : List (Block n)) (x : Bits n) : validates bs x=true ↔ Pass bs x :=
  List.all_eq_true

def run (bs : List (Block n)) : Report n :=
  match candidate (equations bs) with
  | none => ⟨none,0⟩
  | some x => ⟨if validates bs x then some x else none,1⟩

def solve (bs : List (Block n)) := (run bs).result

theorem accepts_iff (bs : List (Block n)) (x : Bits n) :
    solve bs=some x ↔ candidate (equations bs)=some x ∧ Pass bs x := by
  cases eq : candidate (equations bs) with
  | none => simp [solve,run,eq]
  | some y =>
    simp only [solve,run,eq,Option.some.injEq]
    cases pass : validates bs y
    · have fail := mt (validates_iff bs y).mpr (Bool.eq_false_iff.mp pass)
      simp [fail]
      rintro rfl; exact fail
    · have pass' := (validates_iff ..).mp pass
      simp [and_iff_left_of_imp (fun h : y=x=>h ▸ pass')]

theorem sound (bs : List (Block n)) (x : Bits n) (hit : solve bs=some x) : Pass bs x :=
  ((accepts_iff bs x).mp hit).2

theorem complete_affine (bs : List (Block n)) (closed : ∀B∈bs,B.Affine) (x : Bits n) (pass : Pass bs x) :
    ∃y,solve bs=some y := by
  obtain ⟨y,eq⟩ := candidate_complete _ x (necessary bs x pass)
  exact ⟨y,(accepts_iff bs y).mpr ⟨eq,(affine_exact bs closed y).mp (candidate_sound _ y eq)⟩⟩

theorem complete_unique (bs : List (Block n)) (x : Bits n) (pass : Pass bs x)
    (unique : ∀y,Satisfies (equations bs) y → y=x) : solve bs=some x := by
  obtain ⟨y,h⟩ := candidate_complete _ x (necessary bs x pass)
  obtain rfl := unique y (candidate_sound _ y h)
  exact (accepts_iff ..).mpr ⟨h,pass⟩

/-- This rank condition can be read from the same stored elimination plan. -/
theorem full_rank_unique (es : List (Equation n)) (full : (ParityBasis.compile (lhs es)).rank=n)
    (x y : Bits n) (a : Satisfies es x) (b : Satisfies es y) : x=y := by
  let A := lhs es
  let reachable := {v : Bits A.length // ∃x,ParityBasis.evalRows A x=v}
  let image (u : Bits n) : reachable := ⟨ParityBasis.evalRows A u,⟨u,rfl⟩⟩
  have onto : Function.Surjective image := fun v=>by
    obtain ⟨u,hu⟩ := v.2
    exact ⟨u,Subtype.ext hu⟩
  have count : Fintype.card (Bits n)=Fintype.card reachable := by
    rw [ParityBasis.image_card,full]
    simp [Bits]
  have inj := ((Fintype.bijective_iff_surjective_and_card image).mpr ⟨onto,count⟩).injective
  exact inj (Subtype.ext (((equations_iff ..).mp a).trans ((equations_iff ..).mp b).symm))

theorem complete_full_rank (bs : List (Block n)) (full : (ParityBasis.compile (lhs (equations bs))).rank=n)
    (x : Bits n) (pass : Pass bs x) : solve bs=some x :=
  complete_unique bs x pass (fun y good=>full_rank_unique _ full y x good (necessary bs x pass))

theorem one_word (bs : List (Block n)) : (run bs).wordsChecked≤1 ∧
    ((run bs).wordsChecked=1 ↔ ∃x,Satisfies (equations bs) x) := by
  rw [←candidate_iff]
  cases h : candidate (equations bs) <;> simp [run,h]

theorem search_budget (bs : List (Block n)) :
    let g := ParityBasis.Dense.report (lhs (equations bs))
    (bs.map (fun B=>tests B.table)).sum≤64*bs.length ∧
    g.siteReads≤(2*n+1)*(8*bs.length)^2 ∧ g.xors≤n*(8*bs.length)^2 ∧ (run bs).wordsChecked≤1 := by
  have tests_bound : (bs.map (fun B=>tests B.table)).sum≤64*bs.length := by
    induction bs with
    | nil => simp
    | cons B bs ih =>
      have limit := (local_budget B).2.2.2.1
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]; omega
  obtain ⟨reads,xors,_⟩ := elimination_budget (equations bs)
  have square := Nat.pow_le_pow_left (row_budget bs) 2
  exact ⟨tests_bound,reads.trans (Nat.mul_le_mul_left _ square),xors.trans (Nat.mul_le_mul_left _ square),(one_word bs).1⟩

end PhysicalPnp.ClauseLocalAffine
