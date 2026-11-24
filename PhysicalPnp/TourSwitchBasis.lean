import PhysicalPnp.TourSwitchBasisCompression

/-! Search a list of publicly stored binary choices of linear maps. At each
layer the bank stores actual reachable points and their switch histories.
The larger list of all paths is used only to state and prove correctness. -/
namespace PhysicalPnp.TourSwitchBasis

structure Candidate (D : ℕ) where
  point : Vec D
  history : List Bool

private def push (A : Operator D) (flag : Bool) (c : Candidate D) : Candidate D :=
  ⟨apply A c.point, flag :: c.history⟩

def successors (layer : Layer D) (bank : List (Candidate D)) : List (Candidate D) :=
  let off := layer false
  let on := layer true
  bank.flatMap (fun c => [push off false c, push on true c])

private theorem mem_successors (layer : Layer D) (bank : List (Candidate D)) {c : Candidate D} :
    c ∈ successors layer bank ↔ ∃ a ∈ bank, ∃ flag : Bool, c = push (layer flag) flag a := by
  simp only [successors, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Bool.exists_bool]

theorem successors_length (layer : Layer D) (bank : List (Candidate D)) :
    (successors layer bank).length = 2*bank.length := by
  induction bank with
  | nil => rfl
  | cons c cs ih =>
    change ([_, _] ++ successors layer cs).length = _
    simp [ih, Nat.mul_add]

private theorem gen_mem (bank : List (Candidate D)) (c : Candidate D) (mem : c ∈ bank) :
    c.point.get ∈ generated Candidate.point bank :=
  Submodule.subset_span ⟨c, mem, rfl⟩

private theorem gen_le (bank : List (Candidate D)) (P : Submodule K (Space D))
    (each : ∀ c ∈ bank, c.point.get ∈ P) : generated Candidate.point bank ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c, mem, rfl⟩
  exact each c mem

private theorem successors_span (layer : Layer D) (bank : List (Candidate D)) :
    generated Candidate.point (successors layer bank) =
      (generated Candidate.point bank).map (asMatrix (layer false)).mulVecLin ⊔
      (generated Candidate.point bank).map (asMatrix (layer true)).mulVecLin := by
  let V := generated Candidate.point bank
  let image (b : Bool) := V.map (asMatrix (layer b)).mulVecLin
  have inside (b : Bool) (c : Candidate D) (hc : c ∈ bank) :
      (push (layer b) b c).point.get ∈ image b := ⟨c.point.get, gen_mem bank c hc, (apply_eq ..).symm⟩
  have back (b : Bool) : image b ≤ generated Candidate.point (successors layer bank) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply gen_le
    intro c hc
    change (asMatrix (layer b)).mulVecLin c.point.get ∈
      generated Candidate.point (successors layer bank)
    rw [←apply_eq]
    exact gen_mem _ (push (layer b) b c) ((mem_successors ..).2 ⟨c, hc, b, rfl⟩)
  apply le_antisymm _ (sup_le (back false) (back true))
  apply gen_le
  intro c hc
  obtain ⟨a, ha, b, rfl⟩ := (mem_successors ..).1 hc
  cases b with
  | false => exact (le_sup_left : image false ≤ image false ⊔ image true) (inside false a ha)
  | true => exact (le_sup_right : image true ≤ image false ⊔ image true) (inside true a ha)

/-- Process the earlier switches before the head of this reversed list.
Both child vectors are materialized for every retained parent. Switch
histories are immutable lists with one new cons cell per child. -/
def stages (seed : Vec D) : List (Layer D) → Meter (List (Candidate D))
  | [] => compressReport Candidate.point [⟨seed, []⟩]
  | layer :: earlier =>
    let parent := stages seed earlier
    let children := successors layer parent.value
    let out := compressReport Candidate.point children
    ⟨out.value, parent.work + out.work + 32*(D+1)^2*(parent.value.length+1)⟩

/-- Uncompressed reference semantics; the search never calls this function. -/
def allPaths (seed : Vec D) : List (Layer D) → List (Candidate D)
  | [] => [⟨seed, []⟩]
  | layer :: earlier => successors layer (allPaths seed earlier)

theorem stages_length (seed : Vec D) (rev : List (Layer D)) :
    (stages seed rev).value.length ≤ D := by
  cases rev <;> exact compress_length _ _

theorem stages_span (seed : Vec D) (rev : List (Layer D)) :
    generated Candidate.point (stages seed rev).value = generated Candidate.point (allPaths seed rev) := by
  induction rev with
  | nil => exact compress_span _ _
  | cons layer earlier ih =>
    change generated _ (compress _ _) = generated _ (successors _ _)
    rw [compress_span, successors_span, successors_span, ih]

theorem stages_reachable (seed : Vec D) (rev : List (Layer D)) :
    ∀ c ∈ (stages seed rev).value, c ∈ allPaths seed rev := by
  induction rev with
  | nil => exact fun _ mem => compress_mem _ _ mem
  | cons layer earlier ih =>
    intro c mem
    obtain ⟨p, hp, b, eq⟩ := (mem_successors ..).1 (compress_mem _ _ mem)
    exact (mem_successors ..).2 ⟨p, ih p hp, b, eq⟩

private theorem follow_snoc (seed : Vec D) (layers : List (Layer D)) (flags : List Bool)
    (A : Layer D) (b : Bool) :
    follow seed (layers ++ [A]) (flags ++ [b]) =
      (follow seed layers flags).map (fun v => apply (A b) v) := by
  induction layers generalizing seed flags with
  | nil =>
    cases flags with
    | nil => rfl
    | cons f fs => cases fs <;> rfl
  | cons L rest ih =>
    cases flags with
    | nil => cases rest <;> rfl
    | cons f fs => exact ih (apply (L f) seed) fs

private def revFollow (seed : Vec D) : List (Layer D) → List Bool → Option (Vec D)
  | [], [] => some seed
  | L::rest, f::fs => (revFollow seed rest fs).map (fun v => apply (L f) v)
  | _, _ => none

private theorem revFollow_eq (seed : Vec D) (rev : List (Layer D)) (flags : List Bool) :
    revFollow seed rev flags = follow seed rev.reverse flags.reverse := by
  induction rev generalizing flags with
  | nil =>
    cases flags with
    | nil => rfl
    | cons f fs =>
      simp only [revFollow, List.reverse_nil, List.reverse_cons]
      cases fs.reverse <;> rfl
  | cons L rest ih =>
    cases flags with
    | nil =>
      simp only [revFollow, List.reverse_nil, List.reverse_cons]
      cases rest.reverse <;> rfl
    | cons f fs => simp only [revFollow, List.reverse_cons, follow_snoc, ih]

theorem path_iff (seed : Vec D) (rev : List (Layer D)) (flags : List Bool) (v : Vec D) :
    Candidate.mk v flags ∈ allPaths seed rev ↔ follow seed rev.reverse flags.reverse = some v := by
  rw [←revFollow_eq]
  induction rev generalizing flags v with
  | nil => cases flags <;> simp [allPaths, revFollow, eq_comm]
  | cons L rest ih =>
    rw [allPaths, mem_successors]
    cases flags with
    | nil => simp [push, revFollow]
    | cons f fs =>
      simp only [revFollow, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨u, us⟩, hc, q, eq⟩
        cases eq
        exact ⟨u, (ih ..).1 hc, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, fs⟩, (ih ..).2 hu, f, rfl⟩

/-- Terminal scan of the actual retained points. The only reversed
history copied out is that of the selected witness. -/
def report (seed : Vec D) (layers : List (Layer D)) (out : Vec D) : Meter (Option (List Bool)) :=
  let bank := stages seed layers.reverse
  let hit := bank.value.find? (fun c => dot out c.point == 1)
  ⟨hit.map (fun c => c.history.reverse),
    bank.work + (8*D+8)*(bank.value.length+1) + 4*(layers.length+1)⟩

def solve (seed : Vec D) (layers : List (Layer D)) (out : Vec D) : Option (List Bool) :=
  (report seed layers out).value

theorem sound (seed : Vec D) (layers : List (Layer D)) (out : Vec D) (flags : List Bool)
    (found : solve seed layers out = some flags) :
    ∃ v, follow seed layers flags = some v ∧ dot out v = 1 := by
  obtain ⟨c, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  have mem := stages_reachable seed layers.reverse c (List.mem_of_find?_eq_some hit)
  refine ⟨c.point, ?_, beq_iff_eq.mp
    (List.find?_some (p := fun c : Candidate D => dot out c.point == 1) hit)⟩
  simpa only [List.reverse_reverse] using (path_iff seed layers.reverse c.history c.point).1 mem

theorem complete (seed : Vec D) (layers : List (Layer D)) (out : Vec D) :
    (solve seed layers out).isSome = true ↔
      ∃ flags v, follow seed layers flags = some v ∧ dot out v = 1 := by
  constructor
  · intro hit
    obtain ⟨flags, eq⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨flags, sound seed layers out flags eq⟩
  · rintro ⟨flags, v, followHit, accepted⟩
    let bank := (stages seed layers.reverse).value
    change ((bank.find? (fun c => dot out c.point == 1)).map (fun c => c.history.reverse)).isSome = true
    cases found : bank.find? (fun c => dot out c.point == 1) with
    | some c => rfl
    | none =>
      have vanishes : generated Candidate.point bank ≤ LinearMap.ker (observe out) := by
        apply gen_le
        intro c mem
        apply LinearMap.mem_ker.mpr
        apply (zero_or_one (dot out c.point)).resolve_right
        exact fun one => List.find?_eq_none.mp found c mem (beq_iff_eq.mpr one)
      have member : Candidate.mk v flags.reverse ∈ allPaths seed layers.reverse :=
        (path_iff ..).2 (by simpa only [List.reverse_reverse] using followHit)
      have original := gen_mem _ _ member
      rw [←stages_span] at original
      exact False.elim (one_ne_zero ((accepted.symm.trans (LinearMap.mem_ker.mp (vanishes original)))))

end PhysicalPnp.TourSwitchBasis
