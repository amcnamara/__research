import PhysicalPnp.QuantumRawParityPairsLayout
import PhysicalPnp.QuantumSearchDecisionBitsBorn

/-! A pair of occupied raw-address modes carries two independent signs.
Two public swaps transfer both modes to the next two addresses. The final
measurement is projection onto their normalized difference. -/
namespace PhysicalPnp.QuantumRawParityPairs
open QuantumSearchHybrid (State pack)
open QuantumSearchDecision (Measurement probability)
open private scale scale_mul scale_star from PhysicalPnp.QuantumSearchDecisionBitsBorn
open scoped InnerProductSpace
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- After placing the left mode, the second swap fixes its new address. -/
def transfer (a b : Ports I) : Equiv.Perm I :=
  let first := Equiv.swap a.left b.left
  first.trans (Equiv.swap (first a.right) b.right)

omit [Fintype I] in
theorem transfer_left (a b : Ports I) : transfer a b a.left=b.left := by
  let first := Equiv.swap a.left b.left
  have atLeft : first a.left=b.left := Equiv.swap_apply_left ..
  have apart : b.left≠first a.right := fun h=>a.distinct (first.injective (atLeft.trans h))
  change Equiv.swap (first a.right) b.right (first a.left)=b.left
  rw [atLeft,Equiv.swap_apply_of_ne_of_ne apart b.distinct]

omit [Fintype I] in
theorem transfer_right (a b : Ports I) : transfer a b a.right=b.right := Equiv.swap_apply_left ..

def move (p : Equiv.Perm I) : State I K→ₗᵢ[ℂ]State I K where
  toFun v := pack (fun i=>v (p.symm i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖pack (fun i=>v (p.symm i))‖=‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Equiv.sum_comp p.symm (fun i=>‖v i‖^2)

private def branch (b : Bool) (u : K) : K := (if b then -scale else scale) • u

def ray (p : Ports I) (u : K) (a b : Bool) : State I K :=
  pack (fun i=>if i=p.left then branch a u else if i=p.right then branch b u else 0)

theorem move_ray (p q : Ports I) (u : K) (a b : Bool) :
    move (transfer p q) (ray p u a b)=ray q u a b := by
  have hit (i j : I) : (transfer p q).symm i=j ↔ i=transfer p q j := (transfer p q).symm_apply_eq
  ext i
  change (if (transfer p q).symm i=p.left then _ else if (transfer p q).symm i=p.right then _ else 0)=_
  simp only [hit,transfer_left,transfer_right]
  rfl

private theorem sum_pair [AddCommMonoid A] (p : Ports I) (u v : A) :
    (∑i,if i=p.left then u else if i=p.right then v else 0)=u+v := by
  have split (i : I) : (if i=p.left then u else if i=p.right then v else 0)=
      (if i=p.left then u else 0)+(if i=p.right then v else 0) := by
    by_cases same : i=p.left
    · subst i; simp [p.distinct]
    · simp [same]
  simp [split,Finset.sum_add_distrib]

private def matchSign (a b : Bool) : ℂ := if a=b then 1/2 else -(1/2)

private theorem branch_inner (u : K) (unit : ‖u‖=1) (a b : Bool) :
    ⟪branch a u,branch b u⟫_ℂ=matchSign a b := by
  have scalars (s t : ℂ) : ⟪s • u,t • u⟫_ℂ=(starRingEnd ℂ) s*t := by
    rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
    simp
  unfold branch
  rw [scalars]
  cases a <;> cases b <;> norm_num [matchSign,scale_star,scale_mul]

theorem overlap (p : Ports I) (u : K) (unit : ‖u‖=1) (a b c d : Bool) :
    ⟪ray p u a b,ray p u c d⟫_ℂ=matchSign a c+matchSign b d := by
  rw [PiLp.inner_apply,←sum_pair p]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i=p.left
  · simp [ray,pack,h,branch_inner u unit]
  by_cases k : i=p.right <;> simp [ray,pack,h,k,Ne.symm p.distinct,branch_inner u unit]

theorem ray_unit (p : Ports I) (u : K) (unit : ‖u‖=1) (a b : Bool) : ‖ray p u a b‖=1 := by
  have h := congrArg Complex.re (overlap p u unit a b a b)
  have f (z : State I K) : (⟪z,z⟫_ℂ).re=‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
  rw [f] at h
  norm_num [matchSign] at h
  exact h.resolve_right (by have := norm_nonneg (ray p u a b); linarith)

def detect (p : Ports I) (u : K) (unit : ‖u‖=1) : Measurement (State I K) ℂ where
  accept := {
    toFun := fun z=>⟪ray p u false true,z⟫_ℂ
    map_add' := fun _ _=>inner_add_right _ _ _
    map_smul' := by intro c z; simp [inner_smul_right] }
  contracts := fun z=>(norm_inner_le_norm _ z).trans_eq (by rw [ray_unit p u unit,one_mul])

theorem detected (p : Ports I) (u : K) (unit : ‖u‖=1) (a b : Bool) :
    probability (detect p u unit) (ray p u a b)=if a ^^ b then 1 else 0 := by
  change ‖⟪ray p u false true,ray p u a b⟫_ℂ‖^2=_
  rw [overlap p u unit]
  cases a <;> cases b <;> norm_num [matchSign,Bool.xor]

def phaseGate (b : Bool) : K→ₗᵢ[ℂ]K where
  toFun z := if b then -z else z
  map_add' := by intro x y; cases b <;> simp [add_comm]
  map_smul' := by intro c x; cases b <;> simp
  norm_map' := by intro z; cases b <;> simp

omit [Fintype I] in
theorem query_ray (gate : Bool→K→ₗᵢ[ℂ]K) (u : K) (eigen : ∀b,gate b u=if b then -u else u)
    (file : I→Bool) (p : Ports I) (a b : Bool) :
    QuantumRawParity.query (fun _=>gate) file (ray p u a b)=ray p u (a ^^ file p.left) (b ^^ file p.right) := by
  have shift (t sign : Bool) : gate t (branch sign u)=branch (sign ^^ t) u := by
    cases t <;> cases sign <;> simp [branch,map_smul,eigen,Bool.xor]
  ext i
  by_cases left : i=p.left
  · subst i; simp [QuantumRawParity.query,ray,pack,shift]
  by_cases right : i=p.right
  · subst i; simp [QuantumRawParity.query,ray,pack,Ne.symm p.distinct,shift]
  · simp [QuantumRawParity.query,ray,pack,left,right]

end
end PhysicalPnp.QuantumRawParityPairs
