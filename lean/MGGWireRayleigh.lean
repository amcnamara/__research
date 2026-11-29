import MGGWireArcs

/-! Integer transport of the published MGG quadratic form to the actual three-way wire energy. -/
namespace RobustLift.MGG

def normSq (s : Nat) (x : Nat → Int) := zsum (fun v => x v*x v) (vertices s)
def adjacency (s : Nat) (x : Nat → Int) := arcs s (fun v u => x v*x u)
def dirichlet (s : Nat) (x : Nat → Int) := positives s (fun v u => (x v-x u)*(x v-x u))

/-- Square of the unnormalized AFP theorem mgg_numerical_radius_aux on integer tests.
    An arc includes its label and direction even if its endpoints repeat. -/
def AFPSquaredRadius : Prop := ∀ s : Nat, 0<s → ∀ x : Nat → Int, zsum x (vertices s)=0 →
  let a := afpArcs s (fun v u => x v*x u)
  a*a≤50*(normSq s x*normSq s x)

private theorem positive_congr (s : Nat) (f g : Nat → Nat → Int) (h : ∀ v u, f v u=g v u) :
    positives s f=positives s g := by
  unfold positives
  apply zcongr; intro j _; apply zcongr; intro v _; apply h

private theorem positive_add (s : Nat) (f g : Nat → Nat → Int) :
    positives s (fun v u => f v u+g v u)=positives s f+positives s g := by
  simp only [positives,zadd]

private theorem positive_scale (s : Nat) (k : Int) (f : Nat → Nat → Int) :
    positives s (fun v u => k*f v u)=k*positives s f := by
  simp only [positives,zscale]

theorem dirichlet_identity (s : Nat) (hs : 0<s) (x : Nat → Int) :
    dirichlet s x+adjacency s x=8*normSq s x := by
  unfold dirichlet adjacency
  rw [arcs_as_forward _ hs,←positive_add]
  calc
    _ = positives s (fun v u => x v*x v+x u*x u) := by
      apply positive_congr; intro v u
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm]; omega
    _ = arcs s (fun v _ => x v*x v) := (arcs_as_forward _ hs _).symm
    _ = 8*normSq s x := by
      unfold arcs normSq
      rw [zconst]; rfl

private theorem square_nonneg (a : Int) : 0≤a*a := by
  by_cases h : 0≤a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem sum_nonneg (xs : List α) (f : α → Int) (hf : ∀ a, 0≤f a) : 0≤zsum f xs := by
  induction xs with
  | nil => simp [zsum]
  | cons a xs ih => exact Int.add_nonneg (hf a) ih

/-- The exact integer comparison has slack 14 at the squared constants. -/
theorem rational_radius (a b : Int) (hb : 0≤b) (h : a*a≤50*(b*b)) : 13*a≤92*b := by
  apply Decidable.byContradiction; intro bad
  have hy : 0≤92*b := by omega
  have strict := Int.mul_self_lt_mul_self hy (Int.lt_of_not_ge bad)
  have ha : (13*a)*(13*a)=169*(a*a) := by
    calc _ = (13*13)*(a*a) := by ac_rfl
         _ = _ := rfl
  have hb' : (92*b)*(92*b)=8464*(b*b) := by
    calc _ = (92*92)*(b*b) := by ac_rfl
         _ = _ := rfl
  rw [ha,hb'] at strict
  have := square_nonneg b
  omega

theorem integer_poincare (bound : AFPSquaredRadius) (s : Nat) (hs : 0<s)
    (x : Nat → Int) (centered : zsum x (vertices s)=0) : 12*normSq s x≤13*dirichlet s x := by
  have q := bound s hs x centered
  dsimp only at q
  rw [afp_arcs_eq _ hs] at q
  have nonnegative := sum_nonneg (vertices s) (fun v => x v*x v) (fun v => square_nonneg _)
  have ray := rational_radius (adjacency s x) (normSq s x) nonnegative q
  have form := dirichlet_identity s hs x
  omega

def value : Opinion → Int
  | none => 0
  | some false => -1
  | some true => 1

private theorem owned_square (a b : Opinion) :
    (ownedEnergy a b:Int)+(ownedEnergy b a:Int)=(value a-value b)*(value a-value b) := by
  cases a with
  | none => cases b with
            | none => decide
            | some y => cases y <;> decide
  | some x => cases b with
              | none => cases x <;> decide
              | some y => cases x <;> cases y <;> decide

theorem energy_is_dirichlet (s : Nat) (hs : 0<s) (t : Nat → Opinion) :
    (energy s t:Int)=dirichlet s (fun v => value (t v)) := by
  let f := fun v u => (ownedEnergy (t v) (t u):Int)
  have count : arcs s f=(energy s t:Int) := by
    unfold arcs energy f
    rw [zswap]
    simp only [znat]
  rw [←count,arcs_as_forward s hs f]
  exact positive_congr s _ _ (fun v u => owned_square (t v) (t u))

private theorem twice (a : Int) : a*2=a+a := by omega
private theorem four (a : Int) : a*4=a+a+a+a := by omega
private theorem left_twice (a : Int) : 2*a=a+a := by omega
private theorem left_four (a : Int) : 4*a=a+a+a+a := by omega
local macro "wire_poly" : tactic =>
  `(tactic| (simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;>
    (try simp only [twice,four,left_twice,left_four,Int.mul_add,Int.add_mul]) <;> omega))

private theorem tag_sum (xs : List Nat) (t : Nat → Opinion) (g : Opinion → Int) :
    zsum (fun v => g (t v)) xs =
      (countTag xs t (some false):Int)*g (some false)+
      (countTag xs t (some true):Int)*g (some true)+(countTag xs t none:Int)*g none := by
  induction xs with
  | nil => simp [zsum,countTag,total]
  | cons x xs ih =>
    simp only [zsum,ih,countTag,total,Int.natCast_add,Int.add_mul]
    cases h : t x with
    | none => simp [h]; omega
    | some b => cases b <;> simp [h] <;> omega

def centered (s : Nat) (x : Nat → Int) (v : Nat) := (s*s:Int)*x v-zsum x (vertices s)

theorem centered_zero (s : Nat) (x : Nat → Int) : zsum (centered s x) (vertices s)=0 := by
  change zsum (fun v => (s*s:Int)*x v+ -zsum x (vertices s)) (vertices s)=0
  rw [zadd,zscale,zconst]
  simp only [vertices,List.length_range,Int.natCast_mul,Int.mul_neg]; omega

private theorem centered_norm (s : Nat) (x : Nat → Int) :
    normSq s (centered s x)=(s*s:Int)*((s*s:Int)*normSq s x-zsum x (vertices s)*zsum x (vertices s)) := by
  let n : Int := (s:Int)*s
  let m := zsum x (vertices s)
  have point (v : Nat) : centered s x v*centered s x v =
      n*n*(x v*x v)+(-2*(n*m))*x v+m*m := by
    change (n*x v-m)*(n*x v-m)=_; wire_poly
  have summed := zcongr (vertices s) _ _ (fun v _ => point v)
  simp only [zadd,zscale,zconst,vertices,List.length_range,Int.natCast_mul] at summed
  calc
    _ = n*n*normSq s x+(-2*(n*m))*m+m*(n*m) := summed
    _ = n*(n*normSq s x-m*m) := by wire_poly

private theorem centered_dirichlet (s : Nat) (x : Nat → Int) :
    dirichlet s (centered s x)=((s*s:Int)*(s*s:Int))*dirichlet s x := by
  unfold dirichlet
  rw [←positive_scale]
  apply positive_congr; intro v u
  unfold centered
  have h (n a b m : Int) : n*a-m-(n*b-m)=n*(a-b) := by wire_poly
  rw [h]; ac_rfl

theorem three_way_norm (s : Nat) (t : Nat → Opinion) :
    let a : Int := countTag (vertices s) t (some false)
    let b : Int := countTag (vertices s) t (some true)
    let f : Int := countTag (vertices s) t none
    normSq s (centered s (fun v => value (t v)))=(s*s:Int)*(4*a*b+(a+b)*f) := by
  let a : Int := countTag (vertices s) t (some false)
  let b : Int := countTag (vertices s) t (some true)
  let f : Int := countTag (vertices s) t none
  let n : Int := (s:Int)*s
  let x := fun v => value (t v)
  have pop : n=a+b+f := by
    have eq := tag_sum (vertices s) t (fun _ => 1)
    simpa only [zconst,vertices,List.length_range,Int.natCast_mul,Int.mul_one] using eq
  have mean : zsum x (vertices s)=b-a := by
    have eq := tag_sum (vertices s) t value
    change zsum x _=a*(-1)+b*1+f*0 at eq
    rw [eq]; omega
  have squared : normSq s x=a+b := by
    have eq := tag_sum (vertices s) t (fun o => value o*value o)
    change normSq s x=a*((-1)*(-1))+b*(1*1)+f*(0*0) at eq
    rw [eq]; omega
  change normSq s (centered s x)=n*(4*a*b+(a+b)*f)
  rw [centered_norm,mean,squared]
  apply congrArg (fun k => n*k)
  change n*(a+b)-(b-a)*(b-a)=_
  rw [pop]; wire_poly

/-- The specific three-valued graph hypothesis consumed by the decoder follows from
    the external squared Rayleigh bound on general centered integer functions. -/
theorem gap_of_afp (bound : AFPSquaredRadius) : MGGGap := by
  intro s hs t
  let x := fun v => value (t v)
  let n : Int := (s:Int)*s
  let a : Int := countTag (vertices s) t (some false)
  let b : Int := countTag (vertices s) t (some true)
  let f : Int := countTag (vertices s) t none
  have ray := integer_poincare bound s hs (centered s x) (centered_zero s x)
  have variance := three_way_norm s t
  change normSq s (centered s x)=n*(4*a*b+(a+b)*f) at variance
  rw [variance,centered_dirichlet,←energy_is_dirichlet s hs t] at ray
  have pos : 0<n := Int.mul_pos (by omega : 0<(s:Int)) (by omega : 0<(s:Int))
  have cancel : 12*(4*a*b+(a+b)*f)≤13*n*(energy s t:Int) := by
    apply Int.le_of_mul_le_mul_left (h:=pos)
    calc
      _ = 12*(n*(4*a*b+(a+b)*f)) := by ac_rfl
      _ ≤ 13*((n*n)*(energy s t:Int)) := ray
      _ = _ := by ac_rfl
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int,Int.reduceOfNat] using cancel

end RobustLift.MGG
