import PhysicalPnp.IsingFanoContexts

/-! A local joint law for any three Fano lines. A verified palette assigns three distinct
colors to the points in each selected line. A common color and three fair bits then determine
all twelve observations. The choice of law can depend on the selected triple. -/
namespace PhysicalPnp.IsingFanoThree

open IsingFano
open IsingParityWitness (moment)
open IsingFanoContexts (column)
open QuadraticPhase (sign)

abbrev Color := Fin 3

/-- For pivot h=1,…,7 the first coloring is constant on each pair {p,p XOR h} outside
{0,h}. The second gives h color zero and uses colors one and two on the two members
of every such pair. The first serves lines avoiding h, the second serves lines through h. -/
def palette : Fin 14 → Point → Color := ![
  ![0,0,0,1,1,2,2], ![0,1,2,1,2,1,2],
  ![0,0,0,1,2,1,2], ![1,0,2,1,1,2,2],
  ![0,0,0,1,2,2,1], ![1,2,0,1,1,2,2],
  ![0,1,2,0,0,1,2], ![1,1,1,0,2,2,2],
  ![0,1,2,0,0,2,1], ![1,1,1,2,0,2,2],
  ![0,1,2,1,2,0,0], ![1,1,1,2,2,0,2],
  ![0,1,2,2,1,0,0], ![1,1,1,2,2,2,0]]

def rainbow (f : Fin 3 → Color) := (f 0 != f 1) && (f 0 != f 2) && (f 1 != f 2)

def covers (k : Fin 14) (a b c : Line) :=
  rainbow (palette k ∘ point a) && rainbow (palette k ∘ point b) && rainbow (palette k ∘ point c)

def first (a b c : Line) : Fin 14 := ((List.finRange 14).find? (fun k => covers k a b c)).getD 0

set_option maxHeartbeats 2000000 in
theorem palette_covers : ∀ a b c : Line,covers (first a b c) a b c=true := by decide +kernel

/-- A compatible coloring suffices for every selected line in a family. -/
structure Coloring (I : Type) where
  line : I → Line
  color : Point → Color
  proper : ∀ i,rainbow (color ∘ point (line i))=true

def forThree (L : Fin 3 → Line) : Coloring (Fin 3) where
  line := L
  color := palette (first (L 0) (L 1) (L 2))
  proper i := by
    have h := palette_covers (L 0) (L 1) (L 2)
    simp only [covers,Bool.and_eq_true] at h
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2

private def locate (f : Fin 3 → Color) (z : Color) : Fin 3 := if f 0=z then 0 else if f 1=z then 1 else 2

private theorem inverse : ∀ f : Fin 3 → Color, rainbow f=true →
    (∀ z,f (locate f z)=z) ∧ (∀ j,locate f (f j)=j) := by decide +kernel

def slot (C : Coloring I) (s : I) : Color ≃ Fin 3 where
  toFun := locate (C.color ∘ point (C.line s))
  invFun := C.color ∘ point (C.line s)
  left_inv := (inverse _ (C.proper s)).1
  right_inv := (inverse _ (C.proper s)).2

def chosen (C : Coloring I) (s : I) (z : Color) := point (C.line s) (slot C s z)

theorem chosen_color (C : Coloring I) (s : I) (z : Color) : C.color (chosen C s z)=z :=
  (slot C s).symm_apply_apply z

private theorem synchronize (C : Coloring I) (a b : I) (z : Color) (j : Fin 3)
    (h : chosen C a z=point (C.line b) j) : slot C b z=j := by
  have e : (slot C b).symm j=z := by
    change C.color (point (C.line b) j)=z
    rw [← h,chosen_color]
  rw [← e,Equiv.apply_symm_apply]

/-- The seven nonzero Walsh characters of three fair bits are pairwise independent signs. -/
def pointBit (p : Point) (s : Fin 8) : Bool :=
  ((p.val+1).testBit 0 && s.val.testBit 0) ^^
    ((p.val+1).testBit 1 && s.val.testBit 1) ^^ ((p.val+1).testBit 2 && s.val.testBit 2)

theorem orthogonal : ∀ p q : Point, (∑ s : Fin 8,sign (pointBit p s)*sign (pointBit q s)) =
    if p=q then 8 else 0 := by decide +kernel

abbrev Seed := Color × Fin 8

def reading (C : Coloring I) (u : I × Fin 4) : Reading := (C.line u.1,u.2)
def draw (C : Coloring I) (q : Seed) (u : I × Fin 4) :=
  column (slot C u.1 q.1) (pointBit (chosen C u.1 q.1) q.2) u.2

def mass (_ : Seed) : ℚ := 1/24
theorem nonnegative (q : Seed) : 0≤mass q := by norm_num [mass]
theorem normalized : ∑ q : Seed,mass q=1 := by norm_num [mass,Seed,Color]

private theorem column_sign : ∀ (z : Fin 3) (b : Bool) (k : Fin 4),
    sign (column z b k)=hadamard k z*sign b := by decide +kernel

private theorem coeff_chosen (C : Coloring I) (a b : I) (z : Color) (k : Fin 4) :
    coeff (C.line b,k) (chosen C a z)=
      if chosen C a z=chosen C b z then hadamard k (slot C b z) else 0 := by
  by_cases e : chosen C a z=chosen C b z
  · rw [if_pos e,e]
    simp [coeff,chosen,(distinct (C.line b)).eq_iff]
  · have no (j : Fin 3) : point (C.line b) j≠chosen C a z := by
      intro h
      have jh := synchronize C a b z j h.symm
      exact e (by simpa [chosen,jh] using h.symm)
    simp [coeff,no,e]

private theorem expand_dot (l : Line) (k : Fin 4) (f : Point → ℤ) :
    (∑ p,coeff (l,k) p*f p)=∑ i,hadamard k i*f (point l i) := by
  simp only [coeff,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem point_dot (C : Coloring I) (u v : I × Fin 4) :
    (∑ p, coeff (reading C u) p*coeff (reading C v) p) =
      ∑ z,hadamard u.2 (slot C u.1 z)*
        (if chosen C u.1 z=chosen C v.1 z then hadamard v.2 (slot C v.1 z) else 0) := by
  rw [reading,expand_dot,← (slot C u.1).sum_comp
    (fun i => hadamard u.2 i*coeff (reading C v) (point (C.line u.1) i))]
  apply Finset.sum_congr rfl
  intro z _
  rw [← coeff_chosen]
  rfl

private theorem integer_moment (C : Coloring I) (u v : I × Fin 4) :
    (∑ q : Seed,sign (draw C q u)*sign (draw C q v)) =
      8*∑ p,coeff (reading C u) p*coeff (reading C v) p := by
  rw [Fintype.sum_prod_type,point_dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let A := hadamard u.2 (slot C u.1 z)
  let B := hadamard v.2 (slot C v.1 z)
  calc _ = A*B*∑ s : Fin 8,sign (pointBit (chosen C u.1 z) s)*sign (pointBit (chosen C v.1 z) s) := by
         rw [Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro q _
         simp only [draw,column_sign,A,B]
         ring
       _ = _ := by
         rw [orthogonal]
         split <;> simp [A,B]; ring

theorem colored_moment (C : Coloring I) (u v : I × Fin 4) :
    moment mass (draw C) u v = gram (reading C u) (reading C v) := by
  have h : (∑ q : Seed,(sign (draw C q u):ℚ)*(sign (draw C q v):ℚ)) =
      8*(∑ p,coeff (reading C u) p*coeff (reading C v) p:ℤ) := by exact_mod_cast integer_moment C u v
  unfold moment
  simp only [mass,mul_assoc,← Finset.mul_sum]
  rw [h,gram]
  ring


private theorem fair_bit : ∀ (p : Point) (b : Bool),
    (∑ q : Fin 8,if pointBit p q=b then (1/24:ℚ) else 0)=1/6 := by decide +kernel

private theorem signed_slot (C : Coloring I) (a : I) (z : Fin 3) (b : Bool) :
    (∑ q : Seed,if slot C a q.1=z ∧ pointBit (chosen C a q.1) q.2=b then mass q else 0)=1/6 := by
  have row (j : Color) :
      (∑ q : Fin 8,if slot C a j=z ∧ pointBit (chosen C a j) q=b then (1/24:ℚ) else 0) =
        if slot C a j=z then 1/6 else 0 := by
    by_cases h : slot C a j=z
    · simpa [h] using fair_bit (chosen C a j) b
    · simp [h]
  rw [Fintype.sum_prod_type]
  simp only [mass,row,(slot C a).sum_comp (fun j => if j=z then (1/6:ℚ) else 0)]
  simp

theorem colored_four_spin (C : Coloring I) (a : I) (x : Fin 4 → Bool) :
    (∑ q : Seed,if (fun k => draw C q (a,k))=x then mass q else 0)=
      if ∃ u : Fin 3 × Bool,column u.1 u.2=x then 1/6 else 0 := by
  by_cases has : ∃ u : Fin 3 × Bool,column u.1 u.2=x
  · rw [if_pos has]
    obtain ⟨⟨z,b⟩,rfl⟩ := has
    have word (q : Seed) : (fun k => draw C q (a,k))=column z b ↔
        slot C a q.1=z ∧ pointBit (chosen C a q.1) q.2=b := by
      change column (slot C a q.1) (pointBit (chosen C a q.1) q.2)=column z b ↔ _
      constructor
      · intro h
        exact Prod.mk.inj (IsingFanoContexts.distinct_columns
          (a₁ := (slot C a q.1,pointBit (chosen C a q.1) q.2)) (a₂ := (z,b)) h)
      · rintro ⟨h,g⟩; rw [h,g]
    simp only [word,signed_slot]
  · rw [if_neg has]
    apply Finset.sum_eq_zero
    intro q _
    exact if_neg (fun h => has ⟨(slot C a q.1,pointBit (chosen C a q.1) q.2),h⟩)

theorem repeat_draw (C : Coloring I) {i j : I} (h : C.line i=C.line j) (q : Seed) (k : Fin 4) :
    draw C q (i,k)=draw C q (j,k) := by simp [draw,chosen,slot,h]

abbrev Address := Fin 3 × Fin 4

/-- Push forward the 24 equally probable seeds to the 4096 twelve-spin records. -/
def joint (L : Fin 3 → Line) (x : Address → Bool) : ℚ :=
  ∑ q : Seed,if draw (forThree L) q=x then mass q else 0

theorem joint_nonnegative (L : Fin 3 → Line) (x : Address → Bool) : 0≤joint L x :=
  Finset.sum_nonneg fun q _ => by split <;> first | exact nonnegative q | rfl

theorem integral (L : Fin 3 → Line) (f : (Address → Bool) → ℚ) :
    (∑ x,joint L x*f x)=∑ q : Seed,mass q*f (draw (forThree L) q) := by
  simp only [joint,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem joint_normalized (L : Fin 3 → Line) : ∑ x,joint L x=1 := by
  simpa using (integral L (fun _ => 1)).trans (by simpa using normalized)

/-- Every one of the 144 ordered pair moments of the same twelve-spin law agrees
with the prescribed entry for the two logical readings. -/
theorem joint_moment (L : Fin 3 → Line) (u v : Address) :
    moment (joint L) id u v=gram (L u.1,u.2) (L v.1,v.2) := by
  have integ := integral L (fun x => (sign (x u):ℚ)*(sign (x v):ℚ))
  unfold moment
  simp only [id_eq,mul_assoc]
  rw [integ]
  simpa [moment,mul_assoc,reading,forThree] using colored_moment (forThree L) u v

theorem joint_four_spin (L : Fin 3 → Line) (a : Fin 3) (x : Fin 4 → Bool) :
    (∑ y : Address → Bool,if (fun k => y (a,k))=x then joint L y else 0)=
      if ∃ u : Fin 3 × Bool,column u.1 u.2=x then 1/6 else 0 := by
  have integ := integral L (fun y => if (fun k => y (a,k))=x then (1:ℚ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at integ
  exact integ.trans (colored_four_spin (forThree L) a x)

/-- The law is chosen separately for each triple. Line choices may repeat. -/
theorem three_lines (L : Fin 3 → Line) :
    ∃ p : (Address → Bool) → ℚ, (∀ x,0≤p x) ∧ ∑ x,p x=1 ∧
      ∀ u v : Address,moment p id u v=gram (L u.1,u.2) (L v.1,v.2) :=
  ⟨joint L,joint_nonnegative L,joint_normalized L,joint_moment L⟩

end PhysicalPnp.IsingFanoThree
