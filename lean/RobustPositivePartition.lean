import RobustSyndromeFiber

/-! The positive partition comparison on the full finite numbered raw cube. -/
namespace RobustLift.Positive
open RobustLift

def rawMass (F : Formula n) (c : Colors n) (a b : Nat) (x : Raw) :=
  homogeneous a b (rows F c).length (H F c x)

def rawPartition (F : Formula n) (c : Colors n) (a b : Nat) :=
  total (fun xs => rawMass F c a b (unpack xs)) (cube (width F c))

private theorem loss_le_length (F : Formula n) (c : Colors n) (x : Raw) :
    H F c x≤(rows F c).length := by
  have h := total_le (rows F c) (fun r => (wrong x r).toNat) (fun _ => 1) (by
    intro r _; change (wrong x r).toNat≤1; cases wrong x r <;> decide)
  rwa [total_const,Nat.one_mul] at h

/-- The full row loss of a matched word changes by the clean cost, up to two per mark. -/
theorem matched_loss (F : Formula n) (c : Colors n) (u x : Raw)
    (same : syndrome F c x=syndrome F c u) :
    let k := cleanLoss F c u
    let m := total (fun g => (marked F c u g).toNat) (gates F)
    let y := mate F c u x
    H F c y+k≤H F c x+2*m ∧ H F c x≤H F c y+k+2*m := by
  have cleanX : cleanLoss F c x=cleanLoss F c u := by
    rw [←syndrome_cost,←syndrome_cost,same]
  have cleanY : cleanLoss F c (mate F c u x)=0 := by
    rw [←syndrome_cost,(mate_zero F c u x).mpr same,zero_pop]
  have forward := paired_cross_loss F c u x
  have backward := paired_cross_loss F c u (mate F c u x)
  rw [mate_twice] at backward
  dsimp only
  rw [full_loss,full_loss,cleanX,cleanY]
  constructor <;> omega

/-- The mass inequality already holds for individual matched words and all activities a/b ≤ 1. -/
theorem matched_atom (gap : MGGGap) (F : Formula n) (c : Colors n) (u x : Raw)
    (same : syndrome F c x=syndrome F c u) (a b : Nat) (ab : a≤b) :
    let e := (cleanLoss F c u+1)/2
    b^e*rawMass F c a b x ≤ a^e*rawMass F c a b (mate F c u x) := by
  have cross := (matched_loss F c u x same).1
  have pay := marks_paid gap F c u
  apply homogeneous_gap ab _ (loss_le_length F c x)
  omega

theorem coset_mass (gap : MGGGap) (F : Formula n) (c : Colors n) (u : Raw)
    (hu : Fits (width F c) u) (a b : Nat) (ab : a≤b) :
    let e := (cleanLoss F c u+1)/2
    b^e*sliceMass F c (syndrome F c u) (rawMass F c a b) ≤
      a^e*sliceMass F c (zeroMask F c) (rawMass F c a b) := by
  let e := (cleanLoss F c u+1)/2
  let src := fun xs => if syndrome F c (unpack xs)=syndrome F c u then rawMass F c a b (unpack xs) else 0
  let dst := fun xs => if syndrome F c (unpack xs)=zeroMask F c then rawMass F c a b (unpack xs) else 0
  let X := cube (width F c)
  change b^e*total src X≤a^e*total dst X
  calc
    _ = total (fun xs => b^e*src xs) X := (total_mul _ _ _).symm
    _ ≤ total (fun xs => a^e*dst (pairedWord F c u xs)) X := by
      apply total_le; intro xs hx
      have restored := unpack_paired F c u hu xs ((cube_mem _ _).mp hx)
      by_cases same : syndrome F c (unpack xs)=syndrome F c u
      · simpa only [src,dst,restored,(mate_zero _ _ _ _).mpr same,same,if_true] using
          matched_atom gap F c u (unpack xs) same a b ab
      · simp [src,same]
    _ = _ := by rw [total_mul,paired_total F c u hu dst]

private theorem exchange (xs : List α) (ys : List β) (f : α → β → Nat) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (total_zero _ _ (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [total,ih,total_add]

private theorem one_hit (xs : List (List Bool)) (unique : xs.Nodup) (tag : List Bool)
    (mem : tag ∈ xs) (value : Nat) : total (fun s => if tag=s then value else 0) xs=value := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases eq : tag=x
    · subst x
      have zero := total_zero xs (fun s => if tag=s then value else 0) (fun s hs => by
        have diff : tag≠s := fun e => fresh (e ▸ hs)
        simp [diff])
      simp [total,zero]
    · have next := (List.mem_cons.mp mem).resolve_left eq
      simp [total,eq,ih tail next]

theorem all_slices (F : Formula n) (c : Colors n) (a b : Nat) :
    total (fun tag => sliceMass F c tag (rawMass F c a b)) (cube (cleanRows F c).length)=rawPartition F c a b := by
  unfold sliceMass rawPartition
  rw [exchange]
  apply total_congr; intro xs _
  apply one_hit _ (cube_unique _)
  exact (cube_mem _ _).mpr (List.length_map _)

/-- For every rational upper root u/v of z=a/b in [0,1]. At fixed row count all
weights have the same positive denominator b^rows, so it cancels from both sides. -/
theorem partition_comparison (gap : MGGGap) (F : Formula n) (c : Colors n) (a b u v : Nat)
    (ab : a≤b) (bp : 0<b) (uv : u≤v) (vp : 0<v) (root : a*v^2≤b*u^2) :
    let intact := sliceMass F c (zeroMask F c) (rawMass F c a b)
    let all := rawPartition F c a b
    intact≤all ∧ v^(cleanRows F c).length*all≤intact*(v+u)^(cleanRows F c).length := by
  dsimp only
  constructor
  · apply total_le; intro xs _; split <;> simp
  · rw [←all_slices]
    apply sum_syndromes
    intro tag _
    let hits := fun xs => decide (syndrome F c (unpack xs)=tag)
    by_cases existsHit : (cube (width F c)).any hits=true
    · obtain ⟨xs,hx,truth⟩ := List.any_eq_true.mp existsHit
      have eq : syndrome F c (unpack xs)=tag := of_decide_eq_true truth
      have hu : Fits (width F c) (unpack xs) := (cube_mem _ _).mp hx ▸ unpack_fits xs
      rw [←eq]
      apply root_scale bp uv vp root _ (coset_mass gap F c (unpack xs) hu a b ab)
      rw [syndrome_cost]
      omega
    · have zero : sliceMass F c tag (rawMass F c a b)=0 := by
        apply total_zero; intro xs hx
        have diff : syndrome F c (unpack xs)≠tag := fun eq =>
          existsHit (List.any_eq_true.mpr ⟨xs,hx,decide_eq_true eq⟩)
        simp [diff]
      rw [zero,Nat.mul_zero]
      exact Nat.zero_le _

end RobustLift.Positive
