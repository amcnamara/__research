import PhysicalPnp.WarmBoundaryTransmission
import PhysicalPnp.SpinFlip

/-! The relative contrast obtained by changing the sign of one closing
bond is exactly the pinned endpoint response times the single-bond factor.
The rest of the network can carry arbitrary signed couplings. -/

namespace PhysicalPnp.WarmClosingBond

open SignedCut (Network)
open WarmIsingInfluence (Free extend pinnedEnergy)
open WarmBoundaryTransmission (occ)

variable {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J]

def close (G : Network V J) (s t : V) (neg : Bool) : Network V (Option J) where
  left := Option.elim' s G.left
  right := Option.elim' t G.right
  negative := Option.elim' neg G.negative

omit [DecidableEq V] [Fintype V] in
theorem energy (G : Network V J) (s t : V) (neg : Bool) (x : V → Bool) :
    SignedCut.energy (close G s t neg) x =
      IsingSignedPatch.edgeCost neg (x s) (x t) + SignedCut.energy G x := by
  simp [SignedCut.energy, SignedCut.cost, close, Fintype.sum_option]

noncomputable def total (G : Network V J) (s t : V) (neg : Bool) :=
  ∑ x : V → Bool, (3/4:ℝ)^SignedCut.energy (close G s t neg) x

theorem total_pos (G : Network V J) (s t : V) (neg : Bool) : 0 < total G s t neg :=
  Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

private def fill (s : V) (b : Bool) := extend ({s} : Finset V) (fun _ => b)
private def freeSite (s t : V) (h : s ≠ t) : Free {s} := ⟨t, by simpa using h.symm⟩

private def assemble (s : V) : Bool × (Free {s} → Bool) ≃ (V → Bool) where
  toFun pair := fill s pair.1 pair.2
  invFun x := (x s, fun i => x i.val)
  left_inv pair := by
    apply Prod.ext
    · simp [fill, extend]
    · funext i
      exact WarmIsingInfluence.extend_free {s} (fun _=>pair.1) pair.2 i
  right_inv x := by
    funext v
    by_cases eq : v = s
    · subst v; simp [fill,extend]
    · simp [fill,extend,eq]

private noncomputable def W (G : Network V J) (s : V) (b : Bool) (x : Free {s} → Bool) :=
  (3/4:ℝ)^SignedCut.energy G (fill s b x)
private noncomputable def Z (G : Network V J) (s : V) (b : Bool) := ∑ x, W G s b x
private noncomputable def T (G : Network V J) (s t : V) (h : s ≠ t) (b : Bool) :=
  ∑ x, if x (freeSite s t h) = true then W G s b x else 0

private theorem symmetry (G : Network V J) (s : V) : Z G s true = Z G s false := by
  unfold Z
  rw [← (SpinFlip.spinEquiv (Free {s})).sum_comp (W G s true)]
  apply Finset.sum_congr rfl
  intro x _
  have flip (v : V) : fill s true (SpinFlip.spinEquiv _ x) v = !(fill s false x v) := by
    by_cases eq : v = s
    · subst v; simp [fill,extend]
    · simp [fill,extend,eq,SpinFlip.spinEquiv,SpinFlip.flip]
  unfold W
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [SignedCut.cost,flip]
  generalize G.negative e = sign
  generalize fill s false x (G.left e) = l
  generalize fill s false x (G.right e) = r
  cases sign <;> cases l <;> cases r <;> rfl

private theorem occupation (G : Network V J) (s t : V) (h : s ≠ t) (b : Bool) :
    occ G s t h b = T G s t h b / Z G s b := by
  simp only [occ, GibbsPatterns.probability, GibbsPatterns.mass, if_true, Z, T, W, pinnedEnergy, fill, freeSite, WarmBoundaryTransmission.readSite]

private noncomputable def coeff (neg b u : Bool) : ℝ := (3/4:ℝ)^IsingSignedPatch.edgeCost neg b u

private theorem translate (G : Network V J) (s t : V) (distinct : s ≠ t) (neg : Bool) :
    total G s t neg = ∑ b : Bool, (coeff neg b false * Z G s b +
      (coeff neg b true - coeff neg b false)*T G s t distinct b) := by
  unfold total
  rw [← (assemble s).sum_comp (fun x => (3/4:ℝ)^SignedCut.energy (close G s t neg) x), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Z, T, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have ls : assemble s (b,x) s = b := by simp [assemble, fill, extend]
  have rt : assemble s (b,x) t = x (freeSite s t distinct) :=
    WarmIsingInfluence.extend_free {s} (fun _=>b) x (freeSite s t distinct)
  rw [energy, ls, rt, pow_add]
  change coeff neg b (x (freeSite s t distinct)) * W G s b x = _
  cases eq : x (freeSite s t distinct) <;> simp [eq]
  ring

/-- A signed identity. All the quantities in its denominator are positive. -/
theorem response (G : Network V J) (s t : V) (distinct : s ≠ t) :
    (total G s t false - total G s t true)/(total G s t false + total G s t true) =
      (1/7:ℝ)*(occ G s t distinct true - occ G s t distinct false) := by
  rw [translate G s t distinct false, translate G s t distinct true,
    occupation G s t distinct true, occupation G s t distinct false]
  simp only [Fintype.sum_bool, symmetry]
  norm_num [coeff, IsingSignedPatch.edgeCost, HotChain.mismatch]
  have pos : 0 < Z G s false := Finset.sum_pos (fun _ _ => by unfold W; positivity) Finset.univ_nonempty
  set E := Z G s false
  set x := T G s t distinct false
  set y := T G s t distinct true
  have denom : 0 < (3/4*E+(1-3/4)*y + (E+(3/4-1)*x)) +
      (E+(3/4-1)*y + (3/4*E+(1-3/4)*x)) := by linarith only [pos]
  field_simp [pos.ne', denom.ne']
  ring_nf
  field_simp [pos.ne']

/-- Only the preexisting signed network enters the degree and distance bounds.
The newly added bond can close a cycle in any surrounding graph. -/
theorem contrast (G : Network V J) (simple : WarmIsingInfluence.Simple G)
    (degree : ∀ i, (GibbsPatterns.neighbors G i).card ≤ 4) (s t : V) (distinct : s ≠ t) (L : ℕ)
    (far : WarmBoundaryTransmission.separated G s L t) :
    |total G s t false-total G s t true|/(total G s t false+total G s t true) ≤ (1/7:ℝ)*(4/7)^L := by
  classical
  have pos := add_pos (total_pos G s t false) (total_pos G s t true)
  have h := congrArg abs (response G s t distinct)
  rw [abs_div, abs_of_pos pos, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/7), abs_sub_comm (occ _ _ _ _ true)] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (WarmBoundaryTransmission.remote G simple degree s t distinct L far) (by norm_num)

end PhysicalPnp.WarmClosingBond
