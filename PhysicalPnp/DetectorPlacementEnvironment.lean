import PhysicalPnp.DetectorPlacementLocality

/-! A hidden finite workspace can evolve arbitrarily at each step. Only the
visible jump radius, a common subinvariant product weight, and the initial
density bound enter the first-hit estimate. Summing the normalized hidden
reference law over a visible boundary removes the workspace cardinality. -/
namespace PhysicalPnp.DetectorPlacement.Environment

open Std.Sat Cooling GibbsBarrier Neighborhood
open scoped BigOperators
open private boundary_count from PhysicalPnp.DetectorPlacementLocality

noncomputable section
variable {A : Type*}

abbrev Joint (n : ℕ) (A : Type*) := Pattern n × A

def weight (F : CNF (Fin n)) (β : ℝ) (π : A→ℝ) (u : Joint n A) :=
  Locality.weight F β u.1 * π u.2

/-- The preparation may correlate the hidden register with the initial
visible signs. D bounds its pointwise density against the reference law. -/
def Prepared (π : A→ℝ) (D : ℝ) (μ : Joint n A→ℝ) :=
  ∀u,μ u≤Locality.start n u.1*(D*π u.2)

variable [Fintype A]

def bounded (K : Kernel (Joint n A)) (r : ℕ) :=
  ∀u v,0<K.prob u v → distance u.1 v.1≤r

def stable (F : CNF (Fin n)) (β : ℝ) (π : A→ℝ) (K : Kernel (Joint n A)) :=
  Subinvariant K (weight F β π)

def scheduleHit (F : CNF (Fin n)) (μ : Joint n A→ℝ) (ks : List (Kernel (Joint n A))) :=
  mass μ (DetectorPlacementGateway.scheduled (fun u=>u.1∈ground F) ks)

/-- Boundary weight factors exactly even when some reference probabilities
are zero. No update rule or preparation hypothesis is needed here. -/
theorem boundary_sum (F : CNF (Fin n)) (β : ℝ) (π : A→ℝ) (normalized : ∑a,π a=1)
    (B : Finset (Pattern n)) :
    (∑u∈B ×ˢ (Finset.univ : Finset A),weight F β π u) = ∑S∈B,Locality.weight F β S := by
  rw [Finset.sum_product]
  simp only [weight,←Finset.mul_sum,normalized,mul_one]

theorem schedule_at (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℝ) (hβ : 0≤β) (π : A→ℝ) (hπ : ∀a,0≤π a) (normalized : ∑a,π a=1)
    (D : ℝ) (hD : 0≤D) (μ : Joint n A→ℝ) (hμ : ∀u,0≤μ u) (dom : Prepared π D μ)
    (ks : List (Kernel (Joint n A))) (r : ℕ) (localMoves : ∀K∈ks,bounded K r)
    (invariant : ∀K∈ks,stable F β π K) :
    scheduleHit F μ ks≤D*(ks.length:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  let B := punctured z r
  let full := B ×ˢ (Finset.univ : Finset A)
  let q := factor F β
  let C := D/((2:ℝ)^n*q)
  have pos : 0<q := Real.exp_pos _
  have hC : 0≤C := by dsimp [C]; positivity
  have nonneg (u : Joint n A) : 0≤weight F β π u :=
    mul_nonneg (Locality.nonnegative_weight F β u.1) (hπ u.2)
  have start (u : Joint n A) : μ u ≤ C*weight F β π u := by
    apply (dom u).trans
    calc
      _ ≤ (1/((2:ℝ)^n*q)*Locality.weight F β u.1)*(D*π u.2) :=
        mul_le_mul_of_nonneg_right (Locality.warm F β u.1) (mul_nonneg hD (hπ u.2))
      _ = _ := by dsimp [C,weight]; ring
  have initial (u : Joint n A) (goal : u.1∈ground F) : μ u=0 := by
    have h:=dom u
    rw [Locality.zero_start F u.1 goal,zero_mul] at h
    exact le_antisymm h (hμ u)
  have cut (K : Kernel (Joint n A)) (mem : K∈ks) :
      DetectorPlacementGateway.Boundary K (fun u=>u.1∈ground F) full := by
    intro u v out yes step
    have target : v.1=z := Finset.mem_singleton.mp (one ▸ yes)
    have prior : u.1≠z := fun eq=>out (by simp [one,eq])
    have jump := localMoves K mem u v step
    rw [target] at jump
    exact Finset.mem_product.mpr ⟨(mem_punctured ..).mpr ⟨prior,jump⟩,Finset.mem_univ _⟩
  have seen:=DetectorPlacementGateway.schedule_boundary (weight F β π) μ C hC nonneg start
    (fun u=>u.1∈ground F) initial full ks invariant cut
  have flux : (∑S∈B,Locality.weight F β S)≤(B.card:ℝ)*q := by
    calc
      _ ≤ ∑ _S∈B,q := by
        apply Finset.sum_le_sum; intro S mem
        apply Locality.weight_bound F β hβ S
        exact fun goal=>((mem_punctured ..).mp mem).1 (Finset.mem_singleton.mp (one ▸ goal))
      _ = _ := by simp
  change scheduleHit F μ ks≤(ks.length:ℝ)*C*(∑u∈B ×ˢ Finset.univ,weight F β π u) at seen
  rw [boundary_sum F β π normalized] at seen
  apply (seen.trans (mul_le_mul_of_nonneg_left flux (mul_nonneg (Nat.cast_nonneg _) hC))).trans_eq
  change (ks.length:ℝ)*(D/((2:ℝ)^n*q))*((B.card:ℝ)*q)=D*(ks.length:ℝ)*(B.card:ℝ)/(2:ℝ)^n
  field_simp [pos.ne']; ring

theorem fixed_at (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (β : ℝ) (hβ : 0≤β) (π : A→ℝ) (hπ : ∀a,0≤π a) (normalized : ∑a,π a=1)
    (D : ℝ) (hD : 0≤D) (μ : Joint n A→ℝ) (hμ : ∀u,0≤μ u) (dom : Prepared π D μ)
    (K : Kernel (Joint n A)) (r : ℕ) (localMoves : bounded K r) (invariant : stable F β π K)
    (t : ℕ) : mass μ (hit K (fun u=>u.1∈ground F) t) ≤ D*(t:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  have same (J) (mem : J∈List.replicate t K) : J=K := (List.mem_replicate.mp mem).2
  simpa only [scheduleHit,DetectorPlacementGateway.fixed,List.length_replicate] using
    schedule_at F z one β hβ π hπ normalized D hD μ hμ dom (List.replicate t K) r
      (fun J m=>same J m ▸ localMoves) (fun J m=>same J m ▸ invariant)

/-- A uniform upper bound when only the existence of a unique ground layout
is known and its coordinates have not been supplied. -/
theorem model_bound (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (β : ℝ) (hβ : 0≤β) (π : A→ℝ) (hπ : ∀a,0≤π a) (normalized : ∑a,π a=1)
    (D : ℝ) (hD : 0≤D) (μ : Joint n A→ℝ) (hμ : ∀u,0≤μ u) (dom : Prepared π D μ)
    (ks : List (Kernel (Joint n A))) (r : ℕ) (localMoves : ∀K∈ks,bounded K r)
    (invariant : ∀K∈ks,stable F β π K) :
    scheduleHit F μ ks≤D*(ks.length:ℝ)*((2*n+3)^r:ℕ)/(2:ℝ)^n := by
  obtain ⟨z,one⟩:=Finset.card_eq_one.mp ((ground_size F).trans unique)
  apply (schedule_at F z one β hβ π hπ normalized D hD μ hμ dom ks r localMoves invariant).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD (Nat.cast_nonneg _))
  exact_mod_cast boundary_count z r

end
end PhysicalPnp.DetectorPlacement.Environment
