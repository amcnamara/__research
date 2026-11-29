import RobustHub

/-! Majority rounding on the eight-generator Margulis–Gabber–Galil multigraph.
    The rational Poincaré inequality is the sole spectral input. -/
namespace RobustLift

theorem total_add (xs : List α) (f g : α → Nat) :
    total (fun x => f x+g x) xs = total f xs+total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

theorem total_mul (xs : List α) (f : α → Nat) (k : Nat) :
    total (fun x => k*f x) xs = k*total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.mul_add]

abbrev Opinion := Option Bool

def opinion (w : Nat → Twin) : Opinion :=
  if ∀ i : Fin 39, slope (w i.val)=slope (w 0) then some (slope (w 0)) else none

theorem opinion_some (w : Nat → Twin) (h : opinion w=some d) (i : Fin 39) : slope (w i.val)=d := by
  unfold opinion at h; split at h
  · rename_i constant
    exact (constant i).trans (Option.some.inj h)
  · cases h

theorem opinion_none (w : Nat → Twin) (h : opinion w=none) : 22 ≤ cleanCharge 13 w := by
  unfold opinion at h; split at h
  · cases h
  · rename_i mixed
    apply Decidable.byContradiction; intro cheap
    exact mixed (fun i => Decidable.byContradiction (fun diff => cheap (mixed_hub_charge w i diff)))

theorem opinion_const (d : Bool) : opinion (fun _ => pair false d)=some d := by simp [opinion,pair,slope]

def vertices (s : Nat) := List.range (s*s)

/-- Four forward shears in the printer's order, followed by their four inverses. -/
def neighbor (s v : Nat) (j : Fin 8) :=
  let x := v/s
  let y := v%s
  let k := j.val%4
  let shift := fun a b => if j.val<4 then (a+2*b+k%2)%s else (a+3*s-(2*b+k%2))%s
  if k<2 then (shift x y)*s+y else x*s+shift y x

def countTag (xs : List Nat) (t : Nat → Opinion) (a : Opinion) :=
  total (fun v => (decide (t v=a)).toNat) xs

def majority (xs : List Nat) (t : Nat → Opinion) :=
  decide (countTag xs t (some false) < countTag xs t (some true))

def missed (a : Opinion) (d : Bool) := (decide (a≠some d)).toNat

/-- Assign the energy of a mixed/uniform edge to its mixed endpoint and the energy
    of a zero/one edge to its zero endpoint. This counts each unoriented edge once. -/
def ownedEnergy : Opinion → Opinion → Nat
  | none, some _ => 1
  | some false, some true => 4
  | _, _ => 0

def energy (s : Nat) (t : Nat → Opinion) :=
  total (fun v => total (fun j => ownedEnergy (t v) (t (neighbor s v j))) (List.finRange 8)) (vertices s)

/-- The external 12/13 lower bound for the unnormalized MGG Laplacian. Labels
    none, some false, some true have numerical values 0, -1, +1 respectively. -/
def MGGGap : Prop := ∀ (s : Nat), 0<s → ∀ t : Nat → Opinion,
  let vs := vertices s
  let a := countTag vs t (some false)
  let b := countTag vs t (some true)
  let f := countTag vs t none
  12*(4*a*b+(a+b)*f) ≤ 13*(s*s)*energy s t

def compatible (a b : Opinion) : Prop := ∀ x y : Bool, a=some x → b=some y → x=y

private theorem edge_bound (a b : Opinion) (h : compatible a b) :
    ownedEnergy a b ≤ (decide (a=none)).toNat := by
  cases a with
  | none => cases b <;> simp [ownedEnergy]
  | some x =>
    cases b with
    | none => cases x <;> decide
    | some y =>
      have eq := h x y rfl rfl
      subst y; cases x <;> decide

theorem energy_bound (s : Nat) (t : Nat → Opinion)
    (agree : ∀ v ∈ vertices s, ∀ j, compatible (t v) (t (neighbor s v j))) :
    energy s t ≤ 8 * countTag (vertices s) t none := by
  unfold energy countTag
  rw [←total_mul]
  apply total_le; intro v hv
  have e := total_le (List.finRange 8) (fun j => ownedEnergy (t v) (t (neighbor s v j)))
    (fun _ => (decide (t v=none)).toNat) (fun j _ => edge_bound _ _ (agree v hv j))
  simpa [total_const,Nat.mul_comm] using e

private theorem population (xs : List Nat) (t : Nat → Opinion) :
    countTag xs t (some false)+countTag xs t (some true)+countTag xs t none = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countTag,total,List.length_cons] at *
    cases h : t x with
    | none => simp [h] at *; omega
    | some b => cases b <;> simp_all <;> omega

private theorem variance_ordered (a b f : Nat) (h : a≤b) :
    2*a*(a+b+f) ≤ 4*a*b+(a+b)*f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

private theorem variance_min (a b f : Nat) :
    2*min a b*(a+b+f) ≤ 4*a*b+(a+b)*f := by
  by_cases h : a≤b
  · rw [Nat.min_eq_left h]; exact variance_ordered a b f h
  · have h' : b≤a := by omega
    rw [Nat.min_eq_right h']
    simpa only [Nat.add_comm b a,Nat.mul_assoc,Nat.mul_comm b a] using variance_ordered b a f h'

theorem minority_bound (gap : MGGGap) (s : Nat) (hs : 0<s) (t : Nat → Opinion)
    (agree : ∀ v ∈ vertices s, ∀ j, compatible (t v) (t (neighbor s v j))) :
    3*min (countTag (vertices s) t (some false)) (countTag (vertices s) t (some true)) ≤
      13 * countTag (vertices s) t none := by
  let a := countTag (vertices s) t (some false)
  let b := countTag (vertices s) t (some true)
  let f := countTag (vertices s) t none
  let n := s*s
  have pos : 0<n := Nat.mul_pos hs hs
  have pop : a+b+f=n := by simpa [a,b,f,n,vertices] using population (vertices s) t
  have var := variance_min a b f
  rw [pop] at var
  have spec : 12*(4*a*b+(a+b)*f) ≤ 13*n*energy s t := gap s hs t
  have en := energy_bound s t agree
  have bound := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 12 var) spec) (Nat.mul_le_mul_left (13*n) en)
  change _ ≤ 13*n*(8*f) at bound
  have scaled : n*((12*2)*min a b) ≤ n*((13*8)*f) := calc
    n*((12*2)*min a b) = 12*(2*min a b*n) := by ac_rfl
    _ ≤ 13*n*(8*f) := bound
    _ = n*((13*8)*f) := by ac_rfl
  have weak := Nat.le_of_mul_le_mul_left scaled pos
  change 3*min a b ≤ 13*f
  omega

private theorem missed_count (xs : List Nat) (t : Nat → Opinion) (d : Bool) :
    total (fun v => missed (t v) d) xs = countTag xs t none + countTag xs t (some (!d)) := by
  unfold countTag; rw [←total_add]
  apply total_congr; intro v _
  cases t v with
  | none => cases d <;> decide
  | some b => cases b <;> cases d <;> decide

theorem four_charged_hubs (gap : MGGGap) (s : Nat) (hs : 0<s) (h : Nat → Nat → Twin)
    (agree : ∀ v ∈ vertices s, ∀ j, compatible (opinion (h v)) (opinion (h (neighbor s v j)))) :
    4*total (fun v => missed (opinion (h v)) (majority (vertices s) (fun u => opinion (h u)))) (vertices s) ≤
    total (fun v => cleanCharge 13 (h v)) (vertices s) := by
  let t := fun v => opinion (h v)
  let xs := vertices s
  let f := countTag xs t none
  let a := countTag xs t (some false)
  let b := countTag xs t (some true)
  have minB : 3*min a b ≤ 13*f := minority_bound gap s hs t agree
  have pay : 22*f ≤ total (fun v => cleanCharge 13 (h v)) xs := by
    change 22*total (fun v => (decide (t v=none)).toNat) xs ≤ _
    rw [←total_mul]
    apply total_le; intro v _
    by_cases empty : t v=none
    · simpa [empty] using opinion_none (h v) empty
    · simp [empty]
  change 4*total (fun v => missed (t v) (majority xs t)) xs ≤ _
  rw [missed_count]
  by_cases lt : a<b
  · have d : majority xs t=true := decide_eq_true lt
    rw [d,Nat.min_eq_left (by omega : a≤b)] at *
    change 4*(f+a) ≤ total (fun v => cleanCharge 13 (h v)) xs
    omega
  · have d : majority xs t=false := decide_eq_false lt
    rw [d,Nat.min_eq_right (by omega : b≤a)] at *
    change 4*(f+b) ≤ total (fun v => cleanCharge 13 (h v)) xs
    omega

theorem charged_hubs (gap : MGGGap) (s : Nat) (hs : 0<s) (h : Nat → Nat → Twin)
    (agree : ∀ v ∈ vertices s, ∀ j, compatible (opinion (h v)) (opinion (h (neighbor s v j)))) :
    2*total (fun v => missed (opinion (h v)) (majority (vertices s) (fun u => opinion (h u)))) (vertices s) ≤
    total (fun v => cleanCharge 13 (h v)) (vertices s) := by
  have bound := four_charged_hubs gap s hs h agree
  omega

end RobustLift
