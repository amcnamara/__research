import PhysicalPnp.ParityShareReadout
import PhysicalPnp.PairGroundIdentifiability

/-! Holding the decoded logical word fixed leaves four share assignments
per logical site. On these same physical sites each ground fiber carries
the full uniform pair frequencies. Any pairwise Hamiltonian minimized
throughout one fiber is therefore constant on every configuration. -/
namespace PhysicalPnp.ParityShareRigidity

open ParityShareReadout (Site Micro Logical decode assemble coordinates total pairMass)
open PairGroundIdentifiability (Bits Law Pairwise Minimizes pairs SamePairs Ground uniform uniform_pairs)

abbrev Fiber (v : Logical n) := {x : Micro n // decode x=v}

def freeBits (v : Logical n) : Fiber v ≃ (Fin n→Bool × Bool) where
  toFun x := ((coordinates n) x.val).2
  invFun y := ⟨assemble v y,ParityShareReadout.decode_assemble v y⟩
  left_inv x := by
    apply Subtype.ext
    have back := (coordinates n).symm_apply_apply x.val
    change assemble (decode x.val) ((coordinates n x.val).2)=x.val at back
    rwa [x.property] at back
  right_inv _ := rfl

theorem fiber_card (v : Logical n) : Fintype.card (Fiber v)=4^n := by
  rw [Fintype.card_congr (freeBits v)]
  simp [Fintype.card_fun]

def point (v : Logical n) (z : Logical n) : ℚ := if z=v then 1 else 0

theorem total_point (v : Logical n) : total (point v)=4^n := by
  rw [ParityShareReadout.partition]
  simp [point]

private theorem positive (v : Logical n) : 0<total (point v) := by rw [total_point]; positivity

private theorem nonneg (v : Logical n) (x : Micro n) : 0≤point v (decode x) := by
  unfold point
  split <;> norm_num

/-- The formula also covers the diagonal pair at a single physical site. -/
theorem probabilities (w : Logical n→ℚ) (pos : 0<total w) (i j : Site n) (a b : Bool) :
    pairMass w i j a b/total w=if i=j then (if a=b then 1/2 else 0) else 1/4 := by
  by_cases same : i=j
  · subst j
    rw [if_pos rfl]
    have diag := ParityShareReadout.diagonal w i a b
    apply (div_eq_iff pos.ne').mpr
    by_cases hit : a=b <;> simp [hit] at diag ⊢ <;> linarith
  · rw [if_neg same]
    exact ParityShareReadout.probability w pos i j same a b

def law (v : Logical n) : Law (Site n) :=
  PairGroundIdentifiability.normalize (fun x=>point v (decode x)) (nonneg v) (positive v)

theorem fiber_probabilities (v : Logical n) (i j : Site n) (a b : Bool) :
    pairs (law v) i j a b=if i=j then (if a=b then 1/2 else 0) else 1/4 := by
  rw [law,PairGroundIdentifiability.normalized_pairs]
  exact probabilities (point v) (positive v) i j a b

theorem fiber_support (v : Logical n) (x : Micro n) : 0<(law v).mass x ↔ decode x=v := by
  change 0<point v (decode x)/total (point v) ↔ _
  rw [div_pos_iff_of_pos_right (positive v)]
  by_cases hit : decode x=v <;> simp [point,hit]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def castLaw {V : Type*} [Fintype V] [DecidableEq V] (μ : Law V) : Law V K where
  mass x := (μ.mass x:K)
  nonneg x := by exact_mod_cast μ.nonneg x
  total := by simpa only [Rat.cast_sum,Rat.cast_one] using congrArg (fun q : ℚ=>(q:K)) μ.total

private theorem cast_pairs {V : Type*} [Fintype V] [DecidableEq V] (μ : Law V) (i j : V) (a b : Bool) :
    pairs (castLaw (K:=K) μ) i j a b=((pairs μ i j a b : ℚ):K) := by
  simp only [pairs,PairGroundIdentifiability.jointMass,castLaw,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hit : x i=a ∧ x j=b <;> simp [hit]

/-- Ground energies and couplings may be real even though the isolating
ensemble has exact rational probabilities. -/
theorem fiber_rigidity (v : Logical n) (H : Micro n→K) (locality : Pairwise H)
    (ground : ∀x,decode x=v → Minimizes H x) : ∀x y,H x=H y := by
  apply PairGroundIdentifiability.uniform_rigidity (castLaw (law v)) H locality
  · intro i j a b
    rw [cast_pairs,fiber_probabilities,uniform_pairs]
    by_cases site : i=j <;> by_cases row : a=b <;> simp [site,row]
  · intro x hx
    have pos : 0<(law v).mass x := by
      change 0<((law v).mass x:K) at hx
      exact_mod_cast hx
    exact ground x ((fiber_support v x).mp pos)

private def origin (v : Logical n) := assemble v (fun _=>(false,false))

@[simp] private theorem decode_origin (v : Logical n) : decode (origin v)=v := ParityShareReadout.decode_assemble ..

/-- Exact energy on the displayed share spins, with no additional sites. -/
theorem pairwise_iff_constant (E : Logical n→K) :
    Pairwise (fun x : Micro n=>E (decode x)) ↔ ∀u v,E u=E v := by
  constructor
  · intro pair
    obtain ⟨v,_,best⟩ := Finset.exists_min_image (Finset.univ : Finset (Logical n)) E Finset.univ_nonempty
    have equal := fiber_rigidity v (fun x=>E (decode x)) pair (fun x hx y=>by
      change E (decode x)≤E (decode y)
      rw [hx]
      exact best _ (Finset.mem_univ (decode y)))
    intro u w
    simpa only [decode_origin] using equal (origin u) (origin w)
  · intro same
    exact ⟨E (fun _=>false),[],funext (fun x=>same (decode x) _)⟩

theorem offset_iff (c : K) (E : Logical n→K) :
    Pairwise (fun x : Micro n=>c+E (decode x)) ↔ ∀u v,E u=E v := by
  simpa only [add_right_inj] using pairwise_iff_constant (fun u=>c+E u)

/-- No pairwise energy on just the shares can have a nonempty proper
union of entire logical fibers as its exact set of minimizing configurations. -/
theorem no_ground_set (P : Logical n→Prop) (yes : ∃v,P v) (no : ∃w,¬P w) :
    ¬∃ H : Micro n→K, Pairwise H ∧ ∀x,Minimizes H x ↔ P (decode x) := by
  rintro ⟨H,pair,ground⟩
  obtain ⟨v,hv⟩ := yes
  obtain ⟨w,hw⟩ := no
  have eq := fiber_rigidity v H pair (fun x hit=>(ground x).mpr (hit ▸ hv))
  have minimal : Minimizes H (origin w) := fun y=>(eq _ y).le
  exact hw (decode_origin w ▸ (ground (origin w)).mp minimal)

end PhysicalPnp.ParityShareRigidity
