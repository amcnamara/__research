import PhysicalPnp.TernaryGridProduct

/-! A reduced polynomial supported at a single point of the ternary grid
has exactly two choices of nonvanishing exponent at every coordinate,
independent of the point or its choice of affine coordinates. -/
namespace PhysicalPnp.TernaryGridPolynomial

/-- At zero the admissible exponents are 0,2. Elsewhere they are 1,2. -/
def choice (v : Scalar) (b : Bool) : Fin 3 := if b then 2 else if v=0 then 0 else 1

private theorem nonzero_dual : ∀(v : Scalar) (p : Fin 3),
    dual p v ≠ 0 ↔ ∃ b : Bool, choice v b=p := by decide +kernel

private theorem distinct : ∀ (v : Scalar), Function.Injective (choice v) := by
  intro v a b
  have test : ∀(w : Scalar) (i j : Bool), choice w i=choice w j → i=j := by decide +kernel
  exact test v a b

def supported (a : Point d) (b : Fin d→Bool) : Key d := Vector.ofFn fun i=>choice (a i) (b i)

theorem supported_injective (a : Point d) : Function.Injective (supported a) := by
  intro b c same
  funext i
  apply distinct (a i)
  simpa [supported,Vector.get] using congrArg (fun k : Key d=>k.get i) same

theorem singleton_coeff (t : Table d) (a : Point d) (c : Scalar)
    (pulse : ∀x, value t x=if x=a then c else 0) (e : Key d) :
    coeff t e = weight e a*c := by
  rw [←recover]
  simp [pulse,mul_ite]

theorem singleton_support (t : Table d) (a : Point d) (c : Scalar) (nz : c≠0)
    (pulse : ∀x, value t x=if x=a then c else 0) (e : Key d) :
    coeff t e≠0 ↔ ∃b : Fin d→Bool, supported a b=e := by
  rw [singleton_coeff t a c pulse e,mul_ne_zero_iff, and_iff_left nz]
  simp only [weight,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,nonzero_dual]
  constructor
  · intro h
    choose b hb using h
    exact ⟨b,Vector.ext fun i hi=>by simpa [supported,Vector.get] using hb ⟨i,hi⟩⟩
  · rintro ⟨b,rfl⟩ i
    exact ⟨b i,by simp [supported,Vector.get]⟩

theorem coefficient_seen (t : Table d) (e : Key d) (nonzero : coeff t e≠0) :
    e∈t.map Prod.fst := by
  induction t with
  | nil => simp [coeff,sumWith] at nonzero
  | cons term tail ih =>
    obtain ⟨k,c⟩:=term
    by_cases equal : e=k
    · subst k; simp
    · have tailNonzero : coeff tail e≠0 := by simpa [coeff,sumWith,equal] using nonzero
      exact List.mem_cons_of_mem _ (ih tailNonzero)

theorem singleton_size (t : Table d) (a : Point d) (c : Scalar) (nz : c≠0)
    (pulse : ∀x, value t x=if x=a then c else 0) :
    2^d ≤ t.length := by
  let keys := Finset.univ.image (supported a)
  have size : keys.card=2^d := by simp [keys,Finset.card_image_of_injective _ (supported_injective a)]
  have subset : keys⊆(t.map Prod.fst).toFinset := by
    intro e mem
    obtain ⟨b,_,eq⟩:=Finset.mem_image.mp mem
    exact List.mem_toFinset.mpr (coefficient_seen t e ((singleton_support t a c nz pulse e).mpr ⟨b,eq⟩))
  calc
    _ = keys.card := size.symm
    _ ≤ _ := Finset.card_le_card subset
    _ ≤ (t.map Prod.fst).length := List.toFinset_card_le _
    _ = _ := List.length_map _

/-- The bound survives even arbitrary bijective reparameterization of the
ternary grid. It counts entries only in an expanded reduced-monomial table. -/
theorem after_bijection (f : Point d → Scalar) (a : Point d) (c : Scalar) (nz : c≠0)
    (pulse : ∀x, f x=if x=a then c else 0) (chart : Point d ≃ Point d) (t : Table d)
    (rep : ∀x, value t x=f (chart x)) : 2^d ≤ t.length := by
  apply singleton_size t (chart.symm a) c nz
  intro x
  rw [rep,pulse]
  simp [chart.apply_eq_iff_eq_symm_apply]

end PhysicalPnp.TernaryGridPolynomial
