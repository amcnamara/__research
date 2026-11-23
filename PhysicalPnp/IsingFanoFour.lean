import PhysicalPnp.IsingFano

/-! Lines 0, 1 and 2 form the pencil through point 0. Line 3 meets them at
points 1, 3 and 5. Their sixteen spin readings already obstruct the Fano
Gram matrix on a common sample space. -/

namespace PhysicalPnp.IsingFanoFour

open IsingFano (Reading Point Line point hadamard coeff gram)
open IsingParityWitness (moment signed form expectation)
open QuadraticPhase (sign)

abbrev Address := Fin 4 × Fin 4

def line (l : Fin 4) : Line := ⟨l.val,by omega⟩
def reading (s : Address) : Reading := (line s.1,s.2)
def matrix (s t : Address) : ℝ := (gram (reading s) (reading t) : ℝ)

theorem reading_injective : Function.Injective reading := by
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  exact Prod.ext (Fin.ext (congrArg (fun q : Line => q.val) h₁)) h₂

theorem reading_count : (Finset.univ.image reading).card=16 := by
  simp [Finset.card_image_of_injective _ reading_injective,Address]

def projection (c : Address→ℤ) (p : Point) := ∑ u, c u * coeff (reading u) p

/-- A charge on the selected readings projects onto seven point coordinates. -/
theorem gram_form (c : Address→ℤ) : 3*form c matrix=∑ p : Point,((projection c p:ℤ):ℝ)^2 := by
  let f (i j : Address) (p : Point) := (c i:ℝ)*coeff (reading i) p*((c j:ℝ)*coeff (reading j) p)
  have scaled (i j : Address) : 3*matrix i j=∑ p,(coeff (reading i) p:ℝ)*coeff (reading j) p := by
    unfold matrix
    exact_mod_cast IsingFano.scaled (reading i) (reading j)
  have entry (i j : Address) : 3*((c i:ℝ)*matrix i j*c j)=∑ p, f i j p := by
    rw [show 3*((c i:ℝ)*matrix i j*c j)=(c i:ℝ)*(3*matrix i j)*c j by ring,
      scaled,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [f]
    ring
  calc _ = ∑ i,∑ j,∑ p,f i j p := by simp only [form,Finset.mul_sum,entry]
       _ = ∑ i,∑ p,∑ j,f i j p := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
       _ = ∑ p,∑ i,∑ j,f i j p := Finset.sum_comm
       _ = _ := by
         apply Finset.sum_congr rfl
         intro p _
         simp only [projection,Int.cast_sum,Int.cast_mul,sq,Finset.sum_mul_sum,f]

def atLine (l : Fin 4) (h : Fin 4→ℤ) (s : Address) := if s.1=l then h s.2 else 0
def total (l : Fin 4) := atLine l (fun _ => 1)
def component (l : Fin 4) (j : Fin 3) := atLine l (fun k => hadamard k j)

private theorem line_dot (l : Fin 4) (h : Fin 4→ℤ) (w : Address→ℤ) :
    (∑ s,atLine l h s*w s)=∑ k,h k*w (l,k) := by
  rw [Fintype.sum_prod_type]
  simp only [atLine,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem total_projection (l : Fin 4) (p : Point) : projection (total l) p=0 := by
  rw [total,projection,line_dot]
  simpa only [one_mul] using IsingFano.sum_coeff (line l) p

theorem component_projection (l : Fin 4) (j : Fin 3) (p : Point) :
    projection (component l j) p=if point (line l) j=p then 4 else 0 := by
  rw [component,projection,line_dot]
  exact IsingFano.extract_coeff _ _ _

def blockSum (x : Address→Bool) (l : Fin 4) := ∑ k,sign (x (l,k))
def extracted (x : Address→Bool) (l : Fin 4) (j : Fin 3) := ∑ k,hadamard k j*sign (x (l,k))

private theorem total_read (x : Address→Bool) (l : Fin 4) : signed (total l) x=blockSum x l := by
  rw [signed,total,line_dot]
  simp [blockSum]

private theorem component_read (x : Address→Bool) (l : Fin 4) (j : Fin 3) :
    signed (component l j) x=extracted x l j := by rw [signed,component,line_dot]; rfl

section Law

variable {S : Type*} [Fintype S] {p : S→ℝ} {draw : S→Address→Bool}

theorem mass_one (law : moment p draw=matrix) : ∑ s,p s=1 := by
  let i : Address := (0,0)
  have eq := congrFun (congrFun law i) i
  have term (s : S) : p s*(sign (draw s i):ℝ)*(sign (draw s i):ℝ)=p s := by
    cases b : draw s i <;> simp [sign,b]
  simpa only [moment,term,matrix,IsingFano.diagonal,Rat.cast_one] using eq

private theorem support_null (pos : ∀ s,0≤p s) (law : moment p draw=matrix)
    (c : Address→ℤ) (null : ∀ j,projection c j=0) {s : S} (active : 0<p s) : signed c (draw s)=0 := by
  have form_zero := gram_form c
  simp only [null,Int.cast_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero] at form_zero
  have zero : (∑ t,p t*((signed c (draw t):ℤ):ℝ)^2)=0 := by
    rw [← expectation,law]
    linarith only [form_zero]
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (pos t) (sq_nonneg _))).mp zero s
    (Finset.mem_univ s)
  exact_mod_cast (sq_eq_zero_iff.mp ((mul_eq_zero.mp term).resolve_left active.ne'))

/-- At every positive-weight sample each line has two signs of either kind,
and the extracted coordinate agrees at every shared occurrence of a point. -/
theorem on_support (pos : ∀ s,0≤p s) (law : moment p draw=matrix) {s : S} (active : 0<p s) :
    (∀ l,blockSum (draw s) l=0) ∧ ∀ l t i j,point (line l) i=point (line t) j →
      extracted (draw s) l i=extracted (draw s) t j := by
  constructor
  · intro l
    rw [← total_read]
    exact support_null pos law _ (total_projection l) active
  · intro l t i j same
    let c (u : Address) := component l i u-component t j u
    have null (q : Point) : projection c q=0 := by
      simp only [projection,c,sub_mul,Finset.sum_sub_distrib]
      change projection (component l i) q-projection (component t j) q=0
      rw [component_projection,component_projection,same,sub_self]
    have eq := support_null pos law c null active
    simp only [signed,c,sub_mul,Finset.sum_sub_distrib] at eq
    exact (component_read _ _ _).symm.trans ((sub_eq_zero.mp eq).trans (component_read _ _ _))

private theorem block_shape : ∀ v : Fin 4→Bool, (∑ k,sign (v k))=0 →
    (∃ j : Fin 3,(∑ k,hadamard k j*sign (v k))≠0) ∧
    (∀ i j : Fin 3,(∑ k,hadamard k i*sign (v k))≠0 → i≠j → (∑ k,hadamard k j*sign (v k))=0) ∧
    (∀ j : Fin 3,(∑ k,hadamard k j*sign (v k))^2=if (∑ k,hadamard k j*sign (v k))≠0 then 16 else 0) := by
  decide +kernel

/-- If the pencil selected its common point, it would exclude all three
positions on line 3. Every balanced block selects exactly one position. -/
theorem common_absent (x : Address→Bool) (balanced : ∀ l,blockSum x l=0)
    (same : ∀ l t i j,point (line l) i=point (line t) j → extracted x l i=extracted x t j) :
    extracted x 0 0=0 := by
  by_contra common
  have pencil (l : Fin 3) : extracted x l.castSucc 1=0 := by
    have shared := same l.castSucc 0 0 0 (by fin_cases l <;> decide)
    exact (block_shape (fun k => x (l.castSucc,k)) (balanced l.castSucc)).2.1 0 1
      (fun outside => common (shared.symm.trans outside)) (by decide)
  obtain ⟨j,selected⟩ := (block_shape (fun k => x (3,k)) (balanced 3)).1
  exact selected ((same 3 j.castSucc j 1 (by fin_cases j <;> decide)).trans (pencil j))

theorem common_square (law : moment p draw=matrix) :
    3*(∑ s,p s*((extracted (draw s) 0 0:ℤ):ℝ)^2)=16 := by
  have identity := gram_form (component 0 0)
  rw [← law,expectation] at identity
  simp only [component_read,component_projection] at identity
  calc _ = _ := identity
       _ = (16:ℝ) := by
         simp only [apply_ite Int.cast,Int.cast_ofNat,Int.cast_zero,ite_pow,zero_pow (by decide : 2≠0)]
         norm_num [Finset.sum_ite_eq]

theorem common_probability (pos : ∀ s,0≤p s) (law : moment p draw=matrix) :
    (∑ s,if extracted (draw s) 0 0≠0 then p s else 0)=1/3 := by
  have term (s : S) : p s*((extracted (draw s) 0 0:ℤ):ℝ)^2 =
      16*(if extracted (draw s) 0 0≠0 then p s else 0) := by
    rcases (pos s).eq_or_lt with zero|positive
    · simp [←zero]
    · have valid := (on_support pos law positive).1 0
      have sqr := (block_shape (fun k => draw s (0,k)) valid).2.2 0
      change (extracted (draw s) 0 0)^2=_ at sqr
      by_cases selected : extracted (draw s) 0 0≠0
      · rw [if_pos selected]
        have sq_real : ((extracted (draw s) 0 0:ℤ):ℝ)^2=16 := by exact_mod_cast (sqr.trans (if_pos selected))
        rw [sq_real,mul_comm]
      · simp_all
  have test := common_square law
  simp only [term,← Finset.mul_sum] at test
  linarith only [test]

/-- The prescribed diagonal entries already fix total mass. Nonnegativity
alone, together with the sixteen-spin pair table, gives the contradiction. -/
theorem no_joint (p : S→ℝ) (draw : S→Address→Bool) (pos : ∀ s,0≤p s) : moment p draw≠matrix := by
  intro law
  have absent : (∑ s,if extracted (draw s) 0 0≠0 then p s else 0)=0 := by
    apply Finset.sum_eq_zero
    intro s _
    rcases (pos s).eq_or_lt with zero|positive
    · simp [←zero]
    · obtain ⟨blocks,glue⟩ := on_support pos law positive
      simp [common_absent (draw s) blocks glue]
  linarith only [absent,common_probability pos law]

end Law
end PhysicalPnp.IsingFanoFour
