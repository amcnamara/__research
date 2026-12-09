import Std.Tactic

/-! An actual Boolean decision tree from opposed witness fields on a Boolean interval.
The conflicting coordinate and its named output drops are hypotheses provided by the relation. -/
namespace BracketingCertificates

abbrev Input (n : Nat) := Fin n → Bool

def Below (x y : Input n) : Prop := ∀ i, x i = true → y i = true

def put (x : Input n) (i : Fin n) (b : Bool) : Input n :=
  fun j => if j = i then b else x j

inductive Tree (n : Nat) where
  | leaf (label : Bool)
  | query (i : Fin n) (no yes : Tree n)

def Tree.value (z : Input n) : Tree n → Bool
  | .leaf b => b
  | .query i no yes => if z i then yes.value z else no.value z

def Tree.height : Tree n → Nat
  | .leaf _ => 0
  | .query _ no yes => max no.height yes.height + 1

def Fits (f : Input n → Bool) (x y : Input n) (t : Tree n) : Prop :=
  ∀ z, Below x z → Below z y → t.value z = f z

def Drop (w : Input n → Nat → Bool) (x y : Input n) : Prop :=
  ∃ j, w x j = true ∧ w y j = false

structure Reader (n : Nat) where
  f : Input n → Bool
  w : Input n → Nat → Bool
  level : Input n → Nat
  mono : ∀ x y, Below x y → f x = true → f y = true
  ordered : ∀ x y, Below x y → level x ≤ level y
  price : ∀ x y, Below x y → f x = f y → Drop w x y → level x < level y
  conflict : ∀ x y, Below x y → f x = false → f y = true →
    ∃ i, x i = false ∧ y i = true ∧
      (f (put x i true) = false → Drop w x (put x i true)) ∧
      (f (put y i false) = true → Drop w (put y i false) y)

private theorem put_up (x : Input n) (i : Fin n) : Below x (put x i true) := by
  intro j h
  by_cases eq : j = i <;> simp [put, eq, h]

private theorem put_down (x : Input n) (i : Fin n) : Below (put x i false) x := by
  intro j h
  by_cases eq : j = i <;> simp_all [put]

private theorem up_below {x y : Input n} {i} (h : Below x y) (hi : y i = true) :
    Below (put x i true) y := by
  intro j hj
  by_cases eq : j = i
  · simpa [eq] using hi
  · exact h j (by simpa [put, eq] using hj)

private theorem below_down {x y : Input n} {i} (h : Below x y) (hi : x i = false) :
    Below x (put y i false) := by
  intro j hj
  by_cases eq : j = i
  · subst j
    simp [hi] at hj
  · simpa [put, eq] using h j hj

private theorem all_true (a : Reader n) {x y : Input n} (hx : a.f x = true) :
    Fits a.f x y (.leaf true) := by
  intro z h _
  exact (a.mono x z h hx).symm

private theorem all_false (a : Reader n) {x y : Input n} (hy : a.f y = false) :
    Fits a.f x y (.leaf false) := by
  intro z _ h
  cases hz : a.f z with
  | false => rfl
  | true => have := a.mono z y h hz; simp_all

/-- The depth on an arbitrary interval is bounded by its available level difference plus
one final query. Both subtrees receive explicit updated endpoints. -/
theorem interval_tree (a : Reader n) (x y : Input n) (xy : Below x y) :
    ∃ t : Tree n, t.height ≤ a.level y - a.level x + 1 ∧ Fits a.f x y t := by
  suffices build : ∀ budget x y, Below x y → a.level y - a.level x ≤ budget →
      ∃ t : Tree n, t.height ≤ budget + 1 ∧ Fits a.f x y t by
    exact build _ x y xy (Nat.le_refl _)
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro x y xy bound
    cases hx : a.f x with
    | true => exact ⟨.leaf true, Nat.zero_le _, all_true a hx⟩
    | false =>
      cases hy : a.f y with
      | false => exact ⟨.leaf false, Nat.zero_le _, all_false a hy⟩
      | true =>
        obtain ⟨i,xi,yi,chargeUp,chargeDown⟩ := a.conflict x y xy hx hy
        have down := below_down (i:=i) xy xi
        have up := up_below (i:=i) xy yi
        have lower : ∃ t : Tree n, t.height ≤ budget ∧ Fits a.f x (put y i false) t := by
          cases flag : a.f (put y i false) with
          | false => exact ⟨.leaf false, Nat.zero_le _, all_false a flag⟩
          | true =>
            have strict := a.price _ _ (put_down y i) (flag.trans hy.symm) (chargeDown flag)
            have nonneg := a.ordered _ _ down
            have less : a.level (put y i false) - a.level x < budget := by omega
            obtain ⟨t,ht,hfit⟩ := ih _ less _ _ down (Nat.le_refl _)
            exact ⟨t,by omega,hfit⟩
        have upper : ∃ t : Tree n, t.height ≤ budget ∧ Fits a.f (put x i true) y t := by
          cases flag : a.f (put x i true) with
          | true => exact ⟨.leaf true, Nat.zero_le _, all_true a flag⟩
          | false =>
            have strict := a.price _ _ (put_up x i) (hx.trans flag.symm) (chargeUp flag)
            have nonneg := a.ordered _ _ up
            have less : a.level y - a.level (put x i true) < budget := by omega
            obtain ⟨t,ht,hfit⟩ := ih _ less _ _ up (Nat.le_refl _)
            exact ⟨t,by omega,hfit⟩
        obtain ⟨no,hn,fn⟩ := lower
        obtain ⟨yes,hy',fy⟩ := upper
        refine ⟨.query i no yes, ?_, ?_⟩
        · dsimp [Tree.height]; omega
        · intro z xz zy
          cases hz : z i with
          | false => simpa [Tree.value,hz] using fn z xz (below_down zy hz)
          | true => simpa [Tree.value,hz] using fy z (up_below xz hz) zy

/-- If changing tags also spends a level, the decision tree needs no extra query
beyond the level difference on a mixed interval. -/
theorem paid_interval_tree (a : Reader n) (x y : Input n) (xy : Below x y)
    (hx : a.f x = false) (hy : a.f y = true)
    (boundary : ∀ l h, Below l h → a.f l = false → a.f h = true → a.level l < a.level h) :
    ∃ t : Tree n, t.height ≤ a.level y - a.level x ∧ Fits a.f x y t := by
  let adjusted : Input n → Nat := fun z => if a.f z then a.level z else a.level z + 1
  have ordered : ∀ l h, Below l h → adjusted l ≤ adjusted h := by
    intro l h lh
    have old := a.ordered l h lh
    cases fl : a.f l <;> cases fh : a.f h <;> simp [adjusted,fl,fh]
    · exact old
    · have := boundary l h lh fl fh; omega
    · exact Nat.le_succ_of_le old
    · exact old
  have price : ∀ l h, Below l h → a.f l = a.f h → Drop a.w l h → adjusted l < adjusted h := by
    intro l h lh same drop
    have old := a.price l h lh same drop
    cases fl : a.f l <;> simp_all [adjusted]
  let b : Reader n := { a with level := adjusted, ordered := ordered, price := price }
  obtain ⟨t,cost,ok⟩ := interval_tree b x y xy
  change t.height ≤ adjusted y - adjusted x + 1 at cost
  simp [adjusted,hx,hy] at cost
  have strict := boundary x y xy hx hy
  exact ⟨t,by omega,ok⟩

def bottom : Input n := fun _ => false
def top : Input n := fun _ => true

private theorem from_bottom (z : Input n) : Below bottom z := by
  intro _ h
  contradiction

private theorem to_top (z : Input n) : Below z top := by
  intro _ _
  rfl

def Evasive (f : Input n → Bool) : Prop :=
  ∀ t : Tree n, (∀ z, t.value z = f z) → n ≤ t.height

/-- A full-depth decision predicate and q-bit witness levels require at least n levels. -/
theorem necessary_capacity (a : Reader n) (q : Nat) (hard : Evasive a.f)
    (bounded : ∀ z, a.level z < 2 ^ q) : n ≤ 2 ^ q := by
  obtain ⟨t,ht,ok⟩ := interval_tree a bottom top (to_top _)
  have exactOnCube := hard t (fun z => ok z (from_bottom _) (to_top _))
  have cap := bounded top
  omega

/-- A required drop at the sign crossing requires strictly more than n levels. -/
theorem paid_necessary_capacity (a : Reader n) (q : Nat) (hard : Evasive a.f)
    (bounded : ∀ z, a.level z < 2 ^ q) (lo : a.f bottom = false) (hi : a.f top = true)
    (boundary : ∀ l h, Below l h → a.f l = false → a.f h = true → a.level l < a.level h) :
    n < 2 ^ q := by
  obtain ⟨t,ht,ok⟩ := paid_interval_tree a bottom top (to_top _) lo hi boundary
  have exactOnCube := hard t (fun z => ok z (from_bottom _) (to_top _))
  have cap := bounded top
  omega

#print axioms interval_tree
#print axioms paid_interval_tree
#print axioms necessary_capacity
#print axioms paid_necessary_capacity
end BracketingCertificates
