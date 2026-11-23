import PhysicalPnp.SignedCut
import Mathlib.Data.Finset.Sort

/-! The signed total variation of a scalar field is an exact weighted sum of
the Boolean cut energies at its thresholds. The construction applies both to
real fields and to executable rational records. -/

namespace PhysicalPnp.SignedCutCoarea

open SignedCut (Network weight polarity crosses)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def threshold (u : V→K) (t : K) (i : V) := decide (t≤u i)

def variation [Fintype E] (G : Network V E) (x : V→Bool) (u : V→K) :=
  ∑ e,(polarity G x e:K)*|u (G.left e)-u (G.right e)|

/-- Integrate a step function using its constant value at the right endpoint
of each interval. The input list is ordered in the applications below. -/
def sweep (f : K→K) (a : K) : List K → K
  | [] => 0
  | t::ts => (t-a)*f t+sweep f t ts

section SweepAlgebra
omit [LinearOrder K] [IsStrictOrderedRing K]

private theorem sweep_congr (ts : List K) {f h : K→K} (agree : ∀ t∈ts,f t=h t) (a : K) :
    sweep f a ts=sweep h a ts := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    rw [sweep,sweep,agree t (by simp),ih (fun v hv => agree v (List.mem_cons_of_mem _ hv))]

private theorem sweep_zero (ts : List K) (a : K) : sweep (fun _ => (0:K)) a ts=0 := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simp [sweep,ih]

private theorem sweep_sub (ts : List K) (f h : K→K) (a : K) :
    sweep (fun t => f t-h t) a ts=sweep f a ts-sweep h a ts := by
  induction ts generalizing a with
  | nil => simp [sweep]
  | cons t ts ih => simp only [sweep,ih]; ring

private theorem sweep_scale (ts : List K) (c : K) (f : K→K) (a : K) :
    sweep (fun t => c*f t) a ts=c*sweep f a ts := by
  induction ts generalizing a with
  | nil => simp [sweep]
  | cons t ts ih => simp only [sweep,ih]; ring

private theorem sweep_sum [Fintype E] (ts : List K) (f : E→K→K) (a : K) :
    sweep (fun t => ∑ e,f e t) a ts=∑ e,sweep (f e) a ts := by
  induction ts generalizing a with
  | nil => simp [sweep]
  | cons t ts ih => simp only [sweep,ih,Finset.mul_sum,Finset.sum_add_distrib]

end SweepAlgebra

private theorem sweep_mono {ts : List K} {a : K} (sorted : (a::ts).Pairwise (·<·))
    {f h : K→K} (le : ∀ v∈ts,f v≤h v) : sweep f a ts≤sweep h a ts := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le _ (by simp)) (sub_nonneg.mpr ((List.pairwise_cons.mp sorted).1 t (by simp)).le)
    · exact ih (List.pairwise_cons.mp sorted).2 (fun v hv => le v (List.mem_cons_of_mem _ hv))

private def below (b t : K) := if t≤b then (1:K) else 0

omit [IsStrictOrderedRing K] in
private theorem sweep_below {ts : List K} {a b : K} (sorted : (a::ts).Pairwise (·<·))
    (hit : b∈a::ts) : sweep (below b) a ts=b-a := by
  induction ts generalizing a with
  | nil => simp at hit; simp [sweep,hit]
  | cons t ts ih =>
    rcases List.mem_cons.mp hit with eq|later
    · subst b
      rw [sweep_congr (t::ts) (h:=fun _ => 0) (fun v hv => by
        simp [below,not_le.mpr ((List.pairwise_cons.mp sorted).1 v hv)]),sweep_zero,sub_self]
    · have tail := (List.pairwise_cons.mp sorted).2
      have le : t≤b := (List.mem_cons.mp later).elim (fun e => e.symm.le)
        (fun next => ((List.pairwise_cons.mp tail).1 b next).le)
      rw [sweep,ih tail later]
      simp [below,le]

def steps [Fintype V] (u : V→K) :=
  (insert 1 ((Finset.univ.image u).filter (fun t => 0<t))).sort (·≤·)

omit [IsStrictOrderedRing K] in
theorem mem_steps [Fintype V] (u : V→K) (t : K) :
    t∈steps u ↔ t=1 ∨ (∃ i,u i=t) ∧ 0<t := by simp [steps]

private theorem ordered [Fintype V] (u : V→K) : (0::steps u).Pairwise (·<·) := by
  refine List.pairwise_cons.mpr ⟨?_,Finset.sort_sorted_lt _⟩
  intro t ht
  rcases (mem_steps u t).mp ht with rfl|h
  · exact zero_lt_one
  · exact h.2

omit [IsStrictOrderedRing K] in
private theorem has_level [Fintype V] (u : V→K) (lo : ∀ i,0≤u i) (i : V) : u i∈0::steps u := by
  rcases (lo i).lt_or_eq with positive|zero
  · exact List.mem_cons_of_mem _ ((mem_steps u _).mpr (Or.inr ⟨⟨_,rfl⟩,positive⟩))
  · simp [zero.symm]

omit [IsStrictOrderedRing K] in
private theorem crossing_difference {a b t : K} (le : a≤b) :
    (if ((decide (t≤a)) ^^ (decide (t≤b))) then (1:K) else 0)=below b t-below a t := by
  by_cases ha : t≤a
  · simp [ha,ha.trans le,below]
  · by_cases hb : t≤b <;> simp [ha,hb,below]

private theorem sweep_distance [Fintype V] (u : V→K) (lo : ∀ i,0≤u i) (i j : V) :
    sweep (fun t => if threshold u t i ^^ threshold u t j then (1:K) else 0) 0 (steps u)=|u i-u j| := by
  have identity (i j : V) (le : u i≤u j) :
      sweep (fun t => if threshold u t i ^^ threshold u t j then (1:K) else 0) 0 (steps u)=u j-u i := by
    unfold threshold
    simp_rw [crossing_difference le]
    rw [sweep_sub,sweep_below (ordered u) (has_level u lo j),sweep_below (ordered u) (has_level u lo i)]
    simp
  rcases le_total (u i) (u j) with le|le
  · rw [identity _ _ le,abs_of_nonpos (sub_nonpos.mpr le)]; ring
  · simp_rw [Bool.xor_comm (threshold u _ i) (threshold u _ j)]
    exact (identity _ _ le).trans (abs_of_nonneg (sub_nonneg.mpr le)).symm

theorem coarea [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (u : V→K) (lo : ∀ i,0≤u i) :
    sweep (fun t => (weight G x (threshold u t):K)) 0 (steps u)=variation G x u := by
  have expand (t : K) : (weight G x (threshold u t):K)=
      ∑ e,(polarity G x e:K)*(if threshold u t (G.left e) ^^ threshold u t (G.right e) then 1 else 0) := by
    simp only [weight,crosses,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp_all
  simp only [expand,sweep_sum,sweep_scale,variation,sweep_distance u lo]

private theorem unit_span [Fintype V] (u : V→K) (hi : ∀ i,u i≤1) :
    sweep (fun _ => (1:K)) 0 (steps u)=1 := by
  have eq : sweep (fun _ => (1:K)) 0 (steps u)=sweep (below 1) 0 (steps u) := by
    apply sweep_congr
    intro t ht
    rcases (mem_steps u t).mp ht with rfl|⟨⟨i,rfl⟩,_⟩ <;> simp_all [below]
  rw [eq,sweep_below (ordered u) (List.mem_cons_of_mem _ ((mem_steps u 1).mpr (Or.inl rfl))),sub_zero]

omit [IsStrictOrderedRing K] in
/-- The sweep compares at most one more threshold than there are sites. -/
theorem number_of_steps [Fintype V] (u : V→K) : (steps u).length≤Fintype.card V+1 := by
  rw [steps,Finset.length_sort]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_filter_le ..).trans (Finset.card_image_le.trans_eq Finset.card_univ)) _)

theorem threshold_below [Fintype V] [Fintype E] (G : Network V E) (x : V→Bool) (u : V→K)
    (lo : ∀ i,0≤u i) (hi : ∀ i,u i≤1) {bound : K} (low : variation G x u<bound) :
    ∃ t∈steps u, (weight G x (threshold u t):K)<bound := by
  by_contra! none
  have h := sweep_mono (ordered u) none
  change sweep (fun _ => bound) 0 _ ≤ _ at h
  have mass : sweep (fun _ => bound) 0 (steps u)=bound := by
    simpa only [mul_one,unit_span u hi] using sweep_scale (steps u) bound (fun _ => 1) 0
  rw [mass,coarea G x u lo] at h
  exact (not_lt_of_ge h) low

def bitField (S : V→Bool) (i : V) : K := if S i then 1 else 0

theorem variation_bit [Fintype E] (G : Network V E) (x S : V→Bool) :
    variation G x (bitField S:V→K)=(weight G x S:K) := by
  simp only [variation,weight,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases a : S (G.left e) <;> cases b : S (G.right e) <;> simp [bitField,crosses,a,b]

end PhysicalPnp.SignedCutCoarea
