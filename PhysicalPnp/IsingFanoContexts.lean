import PhysicalPnp.IsingFano

/-! A genuine joint experiment for any two of the seven Fano lines, using twelve
equiprobable outcomes. Both sets of four signs are read from the very same outcome. -/
namespace PhysicalPnp.IsingFanoContexts

open IsingFano
open QuadraticPhase (sign)
open IsingParityWitness (moment)

abbrev Address := Bool × Fin 4
abbrev Seed := Fin 3 × Bool × Bool

def side (l t : Line) (b : Bool) := if b then t else l

def reading (l t : Line) (i : Address) : Reading := (side l t i.1,i.2)

private def anchor (l t : Line) : Fin 3 :=
  ((List.finRange 3).find? (fun i => (List.finRange 3).any (fun j => point l i==point t j))).getD 0

/-- Swap the two positions of the common point. Coincident lines give the identity. -/
def alignment (l t : Line) : Fin 3 ≃ Fin 3 := Equiv.swap (anchor l t) (anchor t l)

private theorem synchronize : ∀ (l t : Line) (i j : Fin 3), point l i=point t j → alignment l t i=j := by
  decide +kernel

def position (l t : Line) (b : Bool) : Fin 3 ≃ Fin 3 := if b then alignment l t else Equiv.refl _

def chosen (l t : Line) (b : Bool) (z : Fin 3) := point (side l t b) (position l t b z)

private theorem locate (l t : Line) (a b : Bool) (z j : Fin 3)
    (h : chosen l t a z=point (side l t b) j) : position l t b z=j := by
  cases a <;> cases b
  · exact distinct _ h
  · exact synchronize l t _ _ h
  · exact (alignment l t).injective (synchronize l t _ _ h.symm).symm
  · exact distinct _ h

def linked (l t : Line) (z : Fin 3) := decide (chosen l t false z=chosen l t true z)

private def coin (same b : Bool) (q : Bool × Bool) := if b && !same then q.2 else q.1

/-- Both signs of each column are included. True is encoded by the integer sign −1. -/
def column (z : Fin 3) (b : Bool) (k : Fin 4) := b ^^ decide (hadamard k z = -1)

def draw (l t : Line) (q : Seed) (i : Address) :=
  column (position l t i.1 q.1) (coin (linked l t q.1) i.1 q.2) i.2

def mass (_ : Seed) : ℚ := 1/12

theorem nonnegative (q : Seed) : 0≤mass q := by norm_num [mass]
theorem normalized : ∑ q : Seed,mass q=1 := by norm_num [mass,Seed]

private theorem column_sign : ∀ (z : Fin 3) (b : Bool) (k : Fin 4),
    sign (column z b k)=hadamard k z*sign b := by decide +kernel

private theorem coins : ∀ same a b : Bool,
    (∑ q : Bool × Bool,sign (coin same a q)*sign (coin same b q)) =
      if same || (a==b) then 4 else 0 := by decide +kernel

private theorem link_eq (l t : Line) (a b : Bool) (z : Fin 3) :
    (linked l t z || (a==b)) = decide (chosen l t a z=chosen l t b z) := by
  cases a <;> cases b <;> simp [linked,eq_comm]

private theorem at_point (l : Line) (k : Fin 4) (z : Fin 3) :
    coeff (l,k) (point l z)=hadamard k z := by
  simp [coeff,(distinct l).eq_iff]

private theorem coeff_chosen (l t : Line) (a b : Bool) (z : Fin 3) (k : Fin 4) :
    coeff (side l t b,k) (chosen l t a z)=
      if chosen l t a z=chosen l t b z then hadamard k (position l t b z) else 0 := by
  by_cases e : chosen l t a z=chosen l t b z
  · rw [if_pos e,e]
    exact at_point _ _ _
  · have no (j : Fin 3) : point (side l t b) j≠chosen l t a z := by
      intro h
      have jh := locate l t a b z j h.symm
      exact e (by simpa [chosen,jh] using h.symm)
    simp [coeff,no,e]

private theorem expand_dot (l : Line) (k : Fin 4) (f : Point → ℤ) :
    (∑ p,coeff (l,k) p*f p)=∑ i,hadamard k i*f (point l i) := by
  simp only [coeff,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem point_dot (l t : Line) (u v : Address) :
    (∑ p, coeff (reading l t u) p*coeff (reading l t v) p) =
      ∑ z,hadamard u.2 (position l t u.1 z)*
        (if chosen l t u.1 z=chosen l t v.1 z then hadamard v.2 (position l t v.1 z) else 0) := by
  rw [reading,expand_dot,← (position l t u.1).sum_comp
    (fun i => hadamard u.2 i*coeff (reading l t v) (point (side l t u.1) i))]
  apply Finset.sum_congr rfl
  intro z _
  rw [← coeff_chosen]
  rfl

private theorem integer_moment (l t : Line) (u v : Address) :
    (∑ q : Seed,sign (draw l t q u)*sign (draw l t q v)) =
      4 * ∑ p,coeff (reading l t u) p * coeff (reading l t v) p := by
  rw [Fintype.sum_prod_type,point_dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let A := hadamard u.2 (position l t u.1 z)
  let B := hadamard v.2 (position l t v.1 z)
  have total := coins (linked l t z) u.1 v.1
  rw [link_eq] at total
  calc _ = A*B*∑ q : Bool × Bool,sign (coin (linked l t z) u.1 q)*sign (coin (linked l t z) v.1 q) := by
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro q _
         simp only [draw,column_sign,A,B]
         ring
       _ = _ := by
         rw [total]
         by_cases same : chosen l t u.1 z=chosen l t v.1 z <;> simp [same,A,B]; ring

/-- All 64 ordered pair moments on the joint eight readings match the corresponding Gram entries. -/
theorem two_line_moment (l t : Line) (u v : Address) :
    moment mass (draw l t) u v = gram (reading l t u) (reading l t v) := by
  have h : (∑ q : Seed,(sign (draw l t q u):ℚ)*(sign (draw l t q v):ℚ)) =
      4*(∑ p,coeff (reading l t u) p*coeff (reading l t v) p:ℤ) := by exact_mod_cast integer_moment l t u v
  unfold moment
  simp only [mass,mul_assoc,← Finset.mul_sum]
  rw [h,gram]
  ring


/-- The six signed columns are distinct four-spin words. -/
theorem distinct_columns : Function.Injective (fun u : Fin 3 × Bool => column u.1 u.2) := by
  intro u v
  exact (by decide +kernel : ∀ a b : Fin 3 × Bool,column a.1 a.2=column b.1 b.2 → a=b) u v

private theorem fair_coin : ∀ (same a b : Bool),
    (∑ q : Bool × Bool,if coin same a q=b then (1/12:ℚ) else 0)=1/6 := by decide +kernel

private theorem signed_slot (l t : Line) (s : Bool) (z : Fin 3) (b : Bool) :
    (∑ q : Seed, if position l t s q.1=z ∧ coin (linked l t q.1) s q.2=b then mass q else 0)=1/6 := by
  have row (j : Fin 3) :
      (∑ q : Bool × Bool,if position l t s j=z ∧ coin (linked l t j) s q=b then (1/12:ℚ) else 0) =
        if position l t s j=z then 1/6 else 0 := by
    by_cases h : position l t s j=z
    · simpa [h] using fair_coin (linked l t j) s b
    · simp [h]
  rw [Fintype.sum_prod_type]
  simp only [mass,row,(position l t s).sum_comp (fun j => if j=z then (1/6:ℚ) else 0)]
  simp

/-- The four-spin marginal assigns probability 1/6 to each signed column and zero
to every other four-spin word, on either selected line. -/
theorem four_spin_marginal (l t : Line) (s : Bool) (x : Fin 4 → Bool) :
    (∑ q : Seed,if (fun k => draw l t q (s,k))=x then mass q else 0)=
      if ∃ u : Fin 3 × Bool,column u.1 u.2=x then 1/6 else 0 := by
  by_cases has : ∃ u : Fin 3 × Bool,column u.1 u.2=x
  · rw [if_pos has]
    obtain ⟨⟨z,b⟩,rfl⟩ := has
    have word (q : Seed) : (fun k => draw l t q (s,k))=column z b ↔
        position l t s q.1=z ∧ coin (linked l t q.1) s q.2=b := by
      change column (position l t s q.1) (coin (linked l t q.1) s q.2)=column z b ↔ _
      constructor
      · intro h
        exact Prod.mk.inj (distinct_columns (a₁ := (position l t s q.1,coin (linked l t q.1) s q.2)) (a₂ := (z,b)) h)
      · rintro ⟨h,g⟩
        rw [h,g]
    simp only [word,signed_slot]
  · rw [if_neg has]
    apply Finset.sum_eq_zero
    intro q _
    exact if_neg (fun h => has ⟨(position l t s q.1,coin (linked l t q.1) s q.2),h⟩)

theorem coincident (l : Line) (q : Seed) (k : Fin 4) : draw l l q (false,k)=draw l l q (true,k) := by
  simp [draw,position,alignment,linked,chosen,side,coin]


/-- The probability of each of the 256 possible eight-spin records. -/
def joint (l t : Line) (x : Address → Bool) : ℚ := ∑ q : Seed,if draw l t q=x then mass q else 0

theorem joint_nonnegative (l t : Line) (x : Address → Bool) : 0≤joint l t x :=
  Finset.sum_nonneg fun q _ => by split <;> first | exact nonnegative q | rfl

theorem integral (l t : Line) (f : (Address → Bool) → ℚ) :
    (∑ x,joint l t x*f x)=∑ q : Seed,mass q*f (draw l t q) := by
  simp only [joint,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem joint_normalized (l t : Line) : ∑ x,joint l t x=1 := by
  simpa using (integral l t (fun _ => 1)).trans (by simpa using normalized)

theorem joint_moment (l t : Line) (u v : Address) :
    moment (joint l t) id u v=gram (reading l t u) (reading l t v) := by
  have integ := integral l t (fun x => (sign (x u):ℚ)*(sign (x v):ℚ))
  unfold moment
  simp only [id_eq,mul_assoc]
  rw [integ]
  simpa [moment,mul_assoc] using two_line_moment l t u v

theorem joint_four_spin (l t : Line) (s : Bool) (x : Fin 4 → Bool) :
    (∑ y : Address → Bool,if (fun k => y (s,k))=x then joint l t y else 0)=
      if ∃ u : Fin 3 × Bool,column u.1 u.2=x then 1/6 else 0 := by
  have integ := integral l t (fun y => if (fun k => y (s,k))=x then (1:ℚ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at integ
  exact integ.trans (four_spin_marginal l t s x)

end PhysicalPnp.IsingFanoContexts
