import RobustIncidence

/-! Homogeneous positive weights and an exact binomial sum for a full list of syndromes. -/
namespace RobustLift.Positive
open RobustLift

def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem cube_mem (n : Nat) (xs : List Bool) : xs ∈ cube n ↔ xs.length=n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨fun _ => rfl,fun _ => List.Mem.head _⟩
    | cons b xs =>
      constructor
      · intro h; cases List.mem_singleton.mp h
      · intro h; cases h
  | succ n ih =>
    constructor
    · intro hit
      rcases List.mem_append.mp hit with hit|hit
      all_goals
        obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hit
        exact congrArg Nat.succ ((ih ys).mp hy)
    · intro size
      cases xs with
      | nil => cases size
      | cons bit tail =>
        have hit := (ih tail).mpr (Nat.succ.inj size)
        cases bit
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨tail,hit,rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨tail,hit,rfl⟩)

theorem cube_unique (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on _ _ ih (by intro _ _ _ _ eq; exact (List.cons.inj eq).2),
      nodup_map_on _ _ ih (by intro _ _ _ _ eq; exact (List.cons.inj eq).2),?_⟩
    intro x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    simp

def pop (xs : List Bool) := total Bool.toNat xs
def homogeneous (a b rows errors : Nat) := a^errors * b^(rows-errors)

theorem homogeneous_gap {a b rows cold warm e : Nat} (ab : a≤b) (step : cold+e≤warm)
    (maximal : warm≤rows) :
    b^e*homogeneous a b rows warm ≤ a^e*homogeneous a b rows cold := by
  obtain ⟨r,hr⟩ : ∃ r, warm=cold+e+r := ⟨warm-(cold+e),by omega⟩
  let tail := rows-warm
  have h : rows-cold=e+r+tail := by dsimp [tail]; omega
  change b^e*(a^warm*b^tail) ≤ a^e*(a^cold*b^(rows-cold))
  rw [hr,h,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = (a^cold*a^e*b^e*b^tail)*a^r := by ac_rfl
    _ ≤ (a^cold*a^e*b^e*b^tail)*b^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab r)
    _ = _ := by ac_rfl

/-- Clear the square-root envelope by writing a rational upper root as u/v. -/
theorem root_factor {a b u v k e : Nat} (uv : u≤v) (vp : 0<v)
    (root : a*v^2≤b*u^2) (charge : k≤2*e) :
    a^e*v^k≤b^e*u^k := by
  have hi := Nat.pow_le_pow_left root e
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hi
  obtain ⟨j,eq⟩ : ∃ j, 2*e=k+j := ⟨2*e-k,by omega⟩
  rw [eq,Nat.pow_add,Nat.pow_add] at hi
  apply Nat.le_of_mul_le_mul_right (c := v^j) _ (Nat.pow_pos vp)
  calc
    _ = a^e*(v^k*v^j) := by ac_rfl
    _ ≤ b^e*(u^k*u^j) := hi
    _ ≤ b^e*(u^k*v^j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uv j))
    _ = _ := by ac_rfl

theorem root_scale {a b u v k e mass intact : Nat} (bp : 0<b) (uv : u≤v) (vp : 0<v)
    (root : a*v^2≤b*u^2) (charge : k≤2*e) (cost : b^e*mass≤a^e*intact) :
    v^k*mass≤u^k*intact := by
  apply Nat.le_of_mul_le_mul_left (c := b^e) _ (Nat.pow_pos bp)
  calc
    _ = v^k*(b^e*mass) := by ac_rfl
    _ ≤ v^k*(a^e*intact) := Nat.mul_le_mul_left _ cost
    _ = (a^e*v^k)*intact := by ac_rfl
    _ ≤ (b^e*u^k)*intact := Nat.mul_le_mul_right _ (root_factor uv vp root charge)
    _ = _ := by ac_rfl

def bern (u v : Nat) : List Bool → Nat
  | [] => 1
  | x::xs => (if x then u else v)*bern u v xs

theorem bern_powers (u v : Nat) (xs : List Bool) : bern u v xs=u^(pop xs)*v^(xs.length-pop xs) := by
  have le (ys : List Bool) : pop ys≤ys.length := by
    induction ys with
    | nil => simp [pop,total]
    | cons x ys ih => cases x <;> simp [pop,total] at * <;> omega
  induction xs with
  | nil => simp [bern,pop,total]
  | cons x xs ih =>
    have size := le xs
    cases x
    · have eq : xs.length+1-pop xs=(xs.length-pop xs)+1 := by omega
      simp only [bern,Bool.false_eq_true,↓reduceIte,ih,List.length_cons]
      change v*(u^(pop xs)*v^(xs.length-pop xs))=u^(0+pop xs)*v^(xs.length+1-(0+pop xs))
      rw [Nat.zero_add,eq,Nat.pow_succ]; ac_rfl
    · change u*bern u v xs = u^(1+pop xs)*v^(xs.length+1-(1+pop xs))
      rw [ih,show xs.length+1-(1+pop xs)=xs.length-pop xs by omega,Nat.add_comm 1,Nat.pow_succ]
      ac_rfl

theorem cube_binomial (u v n : Nat) : total (bern u v) (cube n)=(v+u)^n := by
  induction n with
  | zero => simp [cube,total,bern]
  | succ n ih =>
    simp only [cube,total_append,total_map,bern,Bool.false_eq_true,↓reduceIte,total_mul,ih]
    rw [Nat.pow_succ,Nat.mul_add]
    ac_rfl

/-- The numerator statement of Z v^s ≤ Z₀(v+u)^s, valid for every rational square-root majorant. -/
theorem sum_syndromes (s u v intact : Nat) (mass : List Bool → Nat)
    (slice : ∀ x ∈ cube s, v^(pop x)*mass x≤u^(pop x)*intact) :
    v^s*total mass (cube s) ≤ intact*(v+u)^s := by
  have bound := total_le (cube s) (fun x => v^s*mass x) (fun x => intact*bern u v x) (by
    intro x hx
    have k : pop x≤s := by
      have lim := total_le x Bool.toNat (fun _ => 1) (fun b _ => by cases b <;> decide)
      rw [total_const,Nat.one_mul,(cube_mem s x).mp hx] at lim
      exact lim
    have eq : s=pop x+(s-pop x) := by omega
    calc
      v^s*mass x = v^(s-pop x)*(v^(pop x)*mass x) := by
        conv => lhs; rw [eq,Nat.pow_add]
        ac_rfl
      _ ≤ v^(s-pop x)*(u^(pop x)*intact) := Nat.mul_le_mul_left _ (slice x hx)
      _ = intact*bern u v x := by rw [bern_powers,(cube_mem s x).mp hx]; ac_rfl)
  simpa only [total_mul,cube_binomial] using bound

end RobustLift.Positive
