import PhysicalPnp.TourSwitchDetAffine

/-! Each input label traverses the switches in list order before the final
successor lookup. A switch has one shared random bit for its two rows,
independent of the other switches. The root cofactor of the mean successor
table is the mean tour indicator, even if different switches share a label. -/
namespace PhysicalPnp.TourSwitchDet

open scoped Matrix

variable {V : Type*} [DecidableEq V]

abbrev Kernel (V : Type*) := V → V → ℚ

def successor (p : Equiv.Perm V) : Kernel V := fun i j => delta (p i) j

/-- The lookup `π` records the choices already made on the path to this table. -/
def reduced (r : V) (π : Equiv.Perm V) (K : Kernel V) : Matrix (Other r) (Other r) ℚ :=
  fun i j => delta i.val j.val - K (π i.val) j.val

def blendRows (e : V × V) (t : ℚ) (K : Kernel V) : Kernel V :=
  fun i j => (1-t) * K i j + t * K (Equiv.swap e.1 e.2 i) j

private def rowFactor (r : V) (π : Equiv.Perm V) (e : V × V) (i : Other r) : ℚ :=
  delta (π i.val) e.1 - delta (π i.val) e.2

private def colFactor (r : V) (K : Kernel V) (e : V × V) (j : Other r) : ℚ :=
  K e.1 j.val - K e.2 j.val

private theorem blend_update (r : V) (π : Equiv.Perm V) (K : Kernel V) (e : V × V) (t : ℚ) :
    reduced r π (blendRows e t K) =
      reduced r π K + t • outer (rowFactor r π e) (colFactor r K e) := by
  obtain ⟨a,b⟩ := e
  ext i j
  by_cases ab : a=b
  · subst b
    simp [reduced,blendRows,outer,rowFactor,colFactor]
    ring
  by_cases left : π i.val=a
  · simp [reduced,blendRows,outer,rowFactor,colFactor,left,delta,ab]
    ring
  by_cases right : π i.val=b
  · simp [reduced,blendRows,outer,rowFactor,colFactor,right,delta,Ne.symm ab]
    ring
  simp [reduced,blendRows,outer,rowFactor,colFactor,
    Equiv.swap_apply_of_ne_of_ne left right,delta,left,right]
  ring

variable [Fintype V]

theorem blend_det (r : V) (π : Equiv.Perm V) (K : Kernel V) (e : V × V) (t : ℚ) :
    (reduced r π (blendRows e t K)).det =
      (1-t)*(reduced r π K).det + t*(reduced r (Equiv.swap e.1 e.2 * π) K).det := by
  rw [blend_update,rankOne_affine]
  have one := blend_update r π K e 1
  have full : reduced r π (blendRows e 1 K) = reduced r (Equiv.swap e.1 e.2 * π) K := by
    ext i j
    simp [reduced,blendRows,Equiv.Perm.mul_apply]
  rw [full,one_smul] at one
  rw [one]

/-- The rational parameters may vary from switch to switch. -/
def meanKernel (K : Kernel V) : List ((V × V) × ℚ) → Kernel V
  | [] => K
  | (e,t) :: rest => blendRows e t (meanKernel K rest)

def expectation (payoff : Equiv.Perm V → ℚ) (π : Equiv.Perm V) : List ((V × V) × ℚ) → ℚ
  | [] => payoff π
  | (e,t) :: rest =>
    (1-t)*expectation payoff π rest + t*expectation payoff (Equiv.swap e.1 e.2 * π) rest

theorem mean_eq (r : V) (π : Equiv.Perm V) (K : Kernel V) (ss : List ((V × V) × ℚ)) :
    (reduced r π (meanKernel K ss)).det = expectation (fun ρ => (reduced r ρ K).det) π ss := by
  induction ss generalizing π with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨e,t⟩ := step
    rw [meanKernel,blend_det,expectation,ih,ih]

open Classical in
theorem weighted_tours (r : V) (p π : Equiv.Perm V) (ss : List ((V × V) × ℚ)) :
    (reduced r π (meanKernel (successor p) ss)).det =
      expectation (fun ρ => if (p*ρ).IsCycleOn Set.univ then 1 else 0) π ss := by
  rw [mean_eq]
  congr 1
  funext ρ
  exact cofactor_cycle r (p*ρ)

/-- Leaves keep multiplicities: each Boolean switch setting occurs once. -/
def choices (p π : Equiv.Perm V) : List (V × V) → List (Equiv.Perm V)
  | [] => [p*π]
  | e :: rest => choices p π rest ++ choices p (Equiv.swap e.1 e.2 * π) rest

omit [Fintype V] in
theorem choices_length (p π : Equiv.Perm V) (es : List (V × V)) :
    (choices p π es).length = 2^es.length := by
  induction es generalizing π with
  | nil => rfl
  | cons e rest ih => simp [choices,ih,pow_succ,Nat.mul_two]

def fair (es : List (V × V)) := es.map (fun e => (e,(1/2:ℚ)))

open Classical in
noncomputable def tourCount (p π : Equiv.Perm V) (es : List (V × V)) : ℕ :=
  (choices p π es).countP (fun σ => decide (σ.IsCycleOn Set.univ))

open Classical in
theorem count_eq (r : V) (p π : Equiv.Perm V) (es : List (V × V)) :
    (2:ℚ)^es.length * (reduced r π (meanKernel (successor p) (fair es))).det =
      (tourCount p π es : ℚ) := by
  induction es generalizing π with
  | nil =>
    change 1 * (minor r (p*π)).det = _
    rw [cofactor_cycle]
    by_cases h : (p*π).IsCycleOn Set.univ <;> simp [tourCount,choices,h]
  | cons e rest ih =>
    change (2:ℚ)^(rest.length+1) * (reduced r π (blendRows e (1/2) _)).det = _
    rw [blend_det]
    have left := ih π
    have right := ih (Equiv.swap e.1 e.2 * π)
    simp only [tourCount,choices,List.countP_append,Nat.cast_add] at left right ⊢
    rw [pow_succ]
    rw [←left,←right]
    unfold fair
    ring

open Classical in
theorem positive_iff (r : V) (p π : Equiv.Perm V) (es : List (V × V)) :
    0 < (reduced r π (meanKernel (successor p) (fair es))).det ↔
      ∃σ ∈ choices p π es, σ.IsCycleOn Set.univ := by
  have counted := count_eq r p π es
  have scale : 0 < (2:ℚ)^es.length := by positivity
  rw [←mul_pos_iff_of_pos_left scale,counted,Nat.cast_pos]
  simp [tourCount,List.countP_pos_iff]

end PhysicalPnp.TourSwitchDet
