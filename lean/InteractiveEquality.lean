import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
A finite linear obstruction to exact equality on thirteen labels.
The two communicated registers each have two basis coordinates.
The memory spaces and lossless local maps are arbitrary. See the
accompanying working proof for the passage from physical channels.
-/

open Module
noncomputable section

namespace InteractiveEquality

abbrev Name := Fin 13
abbrev Wire := Fin 2
abbrev Blocks (U : Type*) := Wire → Wire → U
abbrev Other (i : Name) := { j : Name // j ≠ i }

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]

def diag (K U : Type*) [Field K] [AddCommGroup U] [Module K U] :
    U →ₗ[K] Blocks U where
  toFun x b c := if b = c then x else 0
  map_add' x y := by ext b c; by_cases e : b = c <;> simp [e]
  map_smul' a x := by ext b c; by_cases e : b = c <;> simp [e]

theorem otherCount (i : Name) : Fintype.card (Other i) = 12 := by
  change Fintype.card {j : Name // ¬ j = i} = 12
  rw [Fintype.card_subtype_compl]
  simp [Name]

/-- The image of one label can be read in its own support on each block.
Every other test kills these blocks when taken together. -/
def Isolate (S : Name → Submodule K U) (T : Name → Blocks U →ₗ[K] U) : Prop :=
  ∀ (i : Name) (v : U), v ∈ S i →
    ∃ X : Blocks U, (∀ b c, X b c ∈ S i) ∧
      ∀ j : Name, T j X = if j = i then v else 0

def contrast (T : Name → Blocks U →ₗ[K] U) (i : Name) :
    Blocks U →ₗ[K] (Other i → U) :=
  LinearMap.pi (fun j : Other i => T j.val - T i)

def pack (S : Name → Submodule K U) (i : Name) :
    ((j : Other i) → S j.val) →ₗ[K] (Other i → U) where
  toFun x j := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_injective (S : Name → Submodule K U) (i : Name) :
    Function.Injective (pack S i) := by
  intro x y h
  funext j
  exact Subtype.ext (congrFun h j)

theorem pack_le {S : Name → Submodule K U} {T : Name → Blocks U →ₗ[K] U}
    (isolates : Isolate S T) (i : Name) :
    LinearMap.range (pack S i) ≤ LinearMap.range (contrast T i) := by
  rintro _ ⟨x,rfl⟩
  choose X _ hX using fun j : Other i => isolates j.val (x j) (x j).property
  refine ⟨∑ j, X j, ?_⟩
  funext j
  change T j.val (∑ k, X k) - T i (∑ k, X k) = (x j).val
  rw [map_sum, map_sum]
  have e (k : Other i) : i ≠ k.val := Ne.symm k.property
  simp [hX, e, Subtype.val_inj]

section Rank
variable [FiniteDimensional K U]

theorem four_dim : finrank K (Blocks U) = 4 * finrank K U := by
  simp [Blocks, Wire, finrank_pi_fintype]
  omega

theorem tight {S : Name → Submodule K U} {T : Name → Blocks U →ₗ[K] U}
    (isolates : Isolate S T) (same : ∀ i v, T i (diag K U v) = v)
    (large : ∀ i, finrank K U ≤ 4 * finrank K (S i)) (i : Name) :
    LinearMap.range (pack S i) = LinearMap.range (contrast T i) := by
  have hk : LinearMap.range (diag K U) ≤ LinearMap.ker (contrast T i) := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change T j.val (diag K U x) - T i (diag K U x) = 0
    rw [same, same, sub_self]
  have hd := Submodule.finrank_mono hk
  have inj : Function.Injective (diag K U) := Function.LeftInverse.injective (same i)
  rw [LinearMap.finrank_range_of_inj inj] at hd
  have tot := (contrast T i).finrank_range_add_finrank_ker
  rw [four_dim] at tot
  apply Submodule.eq_of_le_of_finrank_le (pack_le isolates i)
  rw [LinearMap.finrank_range_of_inj (pack_injective S i), finrank_pi_fintype]
  have hs : ∑ _ : Other i, finrank K U ≤ ∑ j : Other i, 4 * finrank K (S j.val) :=
    Finset.sum_le_sum (fun j _ => large j.val)
  rw [Finset.sum_const, Finset.card_univ, otherCount, smul_eq_mul, ← Finset.mul_sum] at hs
  omega

/-- At equality the missing label supplies a constant column. Therefore
its support lies inside every other label's support. -/
theorem shared {S : Name → Submodule K U} {T : Name → Blocks U →ₗ[K] U}
    (isolates : Isolate S T) (same : ∀ i v, T i (diag K U v) = v)
    (large : ∀ i, finrank K U ≤ 4 * finrank K (S i)) (i j : Name) :
    S i ≤ S j := by
  by_cases e : j = i
  · subst j
    exact le_refl _
  intro v hv
  obtain ⟨X, _, hX⟩ := isolates i v hv
  have hr : contrast T i X ∈ LinearMap.range (pack S i) := by
    rw [tight isolates same large i]
    exact ⟨X,rfl⟩
  obtain ⟨w, hw⟩ := hr
  have h := congrFun hw (⟨j, e⟩ : Other i)
  change (w ⟨j,e⟩).val = T j X - T i X at h
  have hx : T j X - T i X ∈ S j := h ▸ (w ⟨j,e⟩).property
  simpa [hX, e] using hx

/-- Four blocks in a common support cannot supply thirteen independent
copies of that support. -/
theorem impossible {S : Name → Submodule K U} {T : Name → Blocks U →ₗ[K] U}
    (isolates : Isolate S T) (same : ∀ i v, T i (diag K U v) = v)
    (large : ∀ i, finrank K U ≤ 4 * finrank K (S i)) [Nontrivial U] : False := by
  have incl := shared isolates same large
  let W := S 0
  let source : Blocks W →ₗ[K] Blocks U :=
    { toFun := fun X b c => X b c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let out : Blocks W →ₗ[K] (Name → U) := (LinearMap.pi T).comp source
  let allLabels : (Name → W) →ₗ[K] (Name → U) :=
    { toFun := fun v i => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ha : Function.Injective allLabels := by
    intro v w h
    funext i
    exact Subtype.ext (congrFun h i)
  have he : LinearMap.range allLabels ≤ LinearMap.range out := by
    rintro _ ⟨x,rfl⟩
    choose X hmem hX using fun i : Name => isolates i (x i) (incl 0 i (x i).property)
    let Y (i : Name) : Blocks W := fun b c => ⟨X i b c, incl i 0 (hmem i b c)⟩
    refine ⟨∑ i, Y i, ?_⟩
    funext j
    change T j (source (∑ i, Y i)) = (x j).val
    rw [map_sum, map_sum]
    change ∑ i, T j (X i) = (x j).val
    simp [hX]
  have h := (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le out)
  rw [LinearMap.finrank_range_of_inj ha, four_dim, finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  change 13 * finrank K W ≤ 4 * finrank K W at h
  have ht : finrank K U ≤ 4 * finrank K W := large 0
  have hpos : 0 < finrank K U := Module.finrank_pos
  omega

end Rank

section Messages

variable {H Y Z W E : Type*}
  [AddCommGroup H] [Module K H] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]
  [AddCommGroup E] [Module K E]

/-- Bob's spaces use the algebraic dual convention. M is the starting
amplitude in Alice's support. R is the transpose of Bob's first local
operation, so one column gives the conditional amplitude after sending. -/
def column (M : Y →ₗ[K] H) (R : (Wire → Z) →ₗ[K] Y) : Z →ₗ[K] (Wire → H) :=
  LinearMap.pi fun a => M.comp (R.comp (LinearMap.single K (fun _ => Z) a))

theorem four_times_range [FiniteDimensional K H]
    {M : Y →ₗ[K] H} {R : (Wire → Z) →ₗ[K] Y}
    (hM : Function.Surjective M) (hR : Function.Surjective R) :
    finrank K (Wire → H) ≤ 4 * finrank K (LinearMap.range (column M R)) := by
  let S := LinearMap.range (column M R)
  let collapse : (Wire → S) →ₗ[K] H :=
    ∑ a : Wire, (LinearMap.proj a).comp (S.subtype.comp (LinearMap.proj a))
  have hs : Function.Surjective collapse := by
    intro h
    obtain ⟨y,rfl⟩ := hM h
    obtain ⟨z,rfl⟩ := hR y
    refine ⟨fun a => (column M R).rangeRestrict (z a), ?_⟩
    unfold collapse
    rw [LinearMap.sum_apply]
    change ∑ a : Wire, M (R (Pi.single a (z a))) = M (R z)
    rw [← map_sum, ← map_sum]
    have : ∑ a, Pi.single a (z a) = z := by
      funext a
      rw [Finset.sum_apply, Fintype.sum_pi_single]
    rw [this]
  have h := LinearMap.finrank_range_le collapse
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  change finrank K H ≤ 2 * finrank K (LinearMap.range (column M R)) at h
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  change 2 * finrank K H ≤ _
  omega

/-- In the forward convention Alice is injective. The acceptance
and rejection amplitudes use the same contraction with the returned wire. -/
def contract (A : U →ₗ[K] (Wire → W)) : (Wire → U) →ₗ[K] W :=
  ∑ b : Wire, (LinearMap.proj b).comp (A.comp (LinearMap.proj b))

def send (A : U →ₗ[K] (Wire → W)) (V : Z →ₗ[K] U) : (Wire → Z) →ₗ[K] W :=
  (contract A).comp (LinearMap.pi (fun b => V.comp (LinearMap.proj b)))

def applyTest (A : U →ₗ[K] (Wire → W)) (L : (Wire → W) →ₗ[K] U) :
    Blocks U →ₗ[K] U :=
  L.comp (LinearMap.pi (fun c => (contract A).comp
    (LinearMap.pi fun b => (LinearMap.proj c : (Wire → U) →ₗ[K] U).comp
      (LinearMap.proj b : Blocks U →ₗ[K] (Wire → U)))))

theorem apply_diag {A : U →ₗ[K] (Wire → W)} {L : (Wire → W) →ₗ[K] U}
    (hL : L.comp A = LinearMap.id) (v : U) :
    applyTest A L (diag K U v) = v := by
  have h (c : Wire) :
      contract A (fun b => diag K U v b c) = A v c := by
    unfold contract
    rw [LinearMap.sum_apply]
    change ∑ b : Wire, A (if b = c then v else 0) b = A v c
    simp only [apply_ite A, map_zero, ite_apply, Pi.zero_apply, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  change L (fun c => contract A (fun b => diag K U v b c)) = v
  simp_rw [h]
  exact DFunLike.congr_fun hL v

theorem lift_isolates
    (A : Name → U →ₗ[K] (Wire → W)) (L : Name → (Wire → W) →ₗ[K] U)
    (V : Name → Z →ₗ[K] U)
    (yes no : Name → E →ₗ[K] (Wire → Z))
    (hL : ∀ j, (L j).comp (A j) = LinearMap.id)
    (covers : ∀ i (r : Wire → Z), ∃ p n, yes i p + no i n = r)
    (off : ∀ i j, j ≠ i → ∀ p, send (A j) (V i) (yes i p) = 0)
    (onDiag : ∀ i n, send (A i) (V i) (no i n) = 0) :
    Isolate (fun i => LinearMap.range (V i)) (fun j => applyTest (A j) (L j)) := by
  rintro i _ ⟨z,rfl⟩
  let basis (c : Wire) : Wire → Z := fun b => if b = c then z else 0
  choose p n hpn using fun c => covers i (basis c)
  let X : Blocks U := fun b c => V i (yes i (p c) b)
  refine ⟨X, fun b c => ⟨yes i (p c) b, rfl⟩, ?_⟩
  intro j
  change L j (fun c => send (A j) (V i) (yes i (p c))) = _
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl]
    have he (c : Wire) : send (A i) (V i) (yes i (p c)) =
        contract (A i) (fun b => diag K U (V i z) b c) := by
      have hh := congrArg (send (A i) (V i)) (hpn c)
      rw [map_add, onDiag, add_zero] at hh
      rw [hh]
      change contract (A i) (fun b => V i (if b = c then z else 0)) = _
      congr 1
      funext b
      simp only [diag, LinearMap.coe_mk, AddHom.coe_mk, apply_ite (V i), map_zero]
    simp_rw [he]
    exact apply_diag (hL i) _
  · rw [if_neg hj]
    simp_rw [off i j hj]
    exact map_zero _

/-- Transposes of Bob's two isometries give a surjection onto his
initial dual, then a jointly surjective pair of answer maps. M is
surjective after restricting to the initial support on Alice's side.
Zero wrong amplitudes on all inputs contradict these assumptions. -/
theorem noThirteen [FiniteDimensional K H] [Nontrivial H]
    (M : Y →ₗ[K] H) (R : Name → (Wire → Z) →ₗ[K] Y)
    (A : Name → (Wire → H) →ₗ[K] (Wire → W))
    (yes no : Name → E →ₗ[K] (Wire → Z))
    (hM : Function.Surjective M) (hR : ∀ i, Function.Surjective (R i))
    (hA : ∀ j, Function.Injective (A j))
    (covers : ∀ i (r : Wire → Z), ∃ p n, yes i p + no i n = r)
    (off : ∀ i j, j ≠ i → ∀ p, send (A j) (column M (R i)) (yes i p) = 0)
    (onDiag : ∀ i n, send (A i) (column M (R i)) (no i n) = 0) :
    False := by
  choose L hL using fun j => (A j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hA j))
  apply impossible (lift_isolates A L (fun i => column M (R i)) yes no hL covers off onDiag)
  · exact fun i v => apply_diag (hL i) v
  · exact fun i => four_times_range hM (hR i)

end Messages

#print axioms four_times_range
#print axioms tight
#print axioms shared
#print axioms impossible
#print axioms lift_isolates
#print axioms noThirteen

end InteractiveEquality
