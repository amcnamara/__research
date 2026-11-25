import PhysicalPnp.WiringBooleanScalarDepth

/-! An executable optimal-depth circuit on four times a power of two input
ports. The bottom group sums four flags. At each later node the two child
values are squared once and combined as `a² − 2b²`. The same stored second
square supplies both copies in the addition. -/

namespace PhysicalPnp.WiringBooleanScalar.Depth.Balanced

private theorem formed (v : Fin n → α) : (Vector.ofFn v).get = v := by
  funext i
  change (Vector.ofFn v)[i.val] = v i
  rw [Vector.getElem_ofFn]

private theorem mapped (v : Vector α n) (f : α → β) :
    (v.map f).get = fun i => f (v.get i) := by
  funext i
  change (v.map f)[i.val] = f v[i.val]
  rw [Vector.getElem_map]

def child (j : Fin b) (right : Bool) : Fin (2*b) :=
  ⟨2*j.val+right.toNat, by
    have := j.isLt
    cases right with
    | false => change 2*j.val+0 < 2*b; omega
    | true => change 2*j.val+1 < 2*b; omega⟩

private theorem children (i : Fin (2*b)) : ∃ j flag, child j flag=i := by
  let j : Fin b := ⟨i.val/2, by have := i.isLt; omega⟩
  refine ⟨j, decide (i.val%2=1), Fin.ext ?_⟩
  by_cases h : i.val%2=1 <;> simp [child,j,h] <;> omega

private def quartet (i : Fin b) : Expr (Fin b × Fin 4) :=
  .add (.add (.add (.wire (i,0)) (.wire (i,1))) (.wire (i,2))) (.wire (i,3))

private def next (b : ℕ) : Layer (2*b) b where
  count := 2*b
  factors := Vector.ofFn (fun i => (.wire i,.wire i))
  outputs := Vector.ofFn (fun i =>
    let right := Expr.wire (Sum.inr (child i true))
    .sub (.wire (.inr (child i false))) (.add right right))

private theorem next_get (v : Vector Field5 (2*b)) (i : Fin b) :
    ((next b).run id v).get i =
      let l := v.get (child i false)
      let r := v.get (child i true)
      l*l-(r*r+r*r) := by
  rw [Layer.get]
  simp only [next, formed, Expr.run, Sum.elim_inr]

private theorem pair_zero : ∀ l r : Field5, l*l-(r*r+r*r)=0 ↔ l=0 ∧ r=0 := by decide

private theorem next_zero (v : Vector Field5 (2*b)) :
    (∀ i,((next b).run id v).get i=0) ↔ ∀ i,v.get i=0 := by
  simp only [next_get, pair_zero]
  constructor
  · intro each i
    obtain ⟨j,flag,rfl⟩ := children i
    cases flag
    · exact (each j).1
    · exact (each j).2
  · exact fun all j => ⟨all _,all _⟩

private theorem next_additions (b : ℕ) : (next b).additions = 2*b := by
  simp [Layer.additions,next,formed,Expr.additions,Nat.mul_comm]

def leaves : ℕ → ℕ → ℕ
  | 0, b => b
  | k+1, b => leaves k (2*b)

theorem leaves_eq (k b : ℕ) : leaves k b = 2^k*b := by
  induction k generalizing b with
  | zero => simp [leaves]
  | succ k ih => rw [leaves, ih, pow_succ]; ring

abbrev Input (k b : ℕ) := Fin (leaves k b) × Fin 4

/-- A forest of `b` output trees, each with exactly `k` product layers. -/
def forest : (k b : ℕ) → Circuit (Input k b) k b
  | 0, b => .initial (Vector.ofFn (@quartet b))
  | k+1, b => .step (forest k (2*b)) (next b)

private theorem four_zero : ∀s : Fin 4 → Bool,
    bit (s 0)+bit (s 1)+bit (s 2)+bit (s 3)=0 ↔ ∀ j,s j=false := by decide

theorem forest_zero (k b : ℕ) (s : Input k b → Bool) :
    (∀ i,((forest k b).run id (fun u => bit (s u))).get i=0) ↔ ∀ u,s u=false := by
  induction k generalizing b with
  | zero =>
    simp only [forest,Circuit.run,mapped,formed,quartet,Expr.run]
    constructor
    · rintro all ⟨i,j⟩
      exact (four_zero (fun j => s (i,j))).mp (all i) j
    · intro all i
      exact (four_zero (fun j => s (i,j))).mpr (fun j => all (i,j))
  | succ k ih =>
    rw [forest,Circuit.run,next_zero]
    exact ih (2*b) s

/-- Each internal node computes two squares. Its second square is read twice. -/
theorem product_count (k b : ℕ) : (forest k b).multiplications+2*b = 2*(2^k*b) := by
  induction k generalizing b with
  | zero => simp [forest,Circuit.multiplications]
  | succ k ih =>
    have prior := ih (2*b)
    simp only [forest,Circuit.multiplications,next,pow_succ]
    calc
      (forest k (2*b)).multiplications+2*b+2*b
          = (forest k (2*b)).multiplications+2*(2*b) := by omega
      _ = _ := prior.trans (by ring)

theorem addition_count (k b : ℕ) : (forest k b).additions+2*b = 5*(2^k*b) := by
  induction k generalizing b with
  | zero =>
    simp only [forest,Circuit.additions,formed,quartet,Expr.additions,
      Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,pow_zero,one_mul]
    omega
  | succ k ih =>
    have prior := ih (2*b)
    rw [forest,Circuit.additions,next_additions,pow_succ]
    calc
      (forest k (2*b)).additions+2*b+2*b = (forest k (2*b)).additions+2*(2*b) := by omega
      _ = _ := prior.trans (by ring)

theorem exact (k : ℕ) (s : Input k 1 → Bool) :
    ((forest k 1).run id (fun i => bit (s i))).get 0=0 ↔ ∀ i,s i=false := by
  simpa only [Fin.forall_fin_one] using forest_zero k 1 s

theorem input_count (k : ℕ) : Fintype.card (Input k 1) = 4*2^k := by
  simp [Input,leaves_eq,Nat.mul_comm]

/-- Any circuit which correctly calibrates a single output on these ports
uses at least the number of multiplicative layers of the executable forest. -/
theorem optimal (k : ℕ) (p : Circuit (Input k 1) d n) (j : Fin n)
    (calibrated : ∀ s : Input k 1 → Bool,
      (p.run id (fun i => bit (s i))).get j = 0 ↔ ∀ i,s i=false) : k ≤ d := by
  have h := p.lower j calibrated
  rw [input_count] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)

end PhysicalPnp.WiringBooleanScalar.Depth.Balanced
