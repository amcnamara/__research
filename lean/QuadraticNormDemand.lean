import Std

namespace QuadraticNormDemand

/-- The character estimate on the quadratic extension has already lost
the Q subfield values and paired up conjugates in the remaining sum. -/
theorem margin (Q B A Z : Nat) (width : 2*B + Q = Q*Q) (size : 32*A = Q)
    (large : 256 ≤ Q) (fourier : Q*Q ≤ 30*Z + Q + 14*(A*Q)) :
    B < 30*Z := by
  have step : 32*(A*Q) = Q*Q := by rw [← Nat.mul_assoc, size]
  have bound : 256*Q ≤ Q*Q := Nat.mul_le_mul_right Q large
  omega

/-- A smaller, shortened control with a different set of addresses. -/
theorem scaled (Z : Nat) (fourier : 256*256 ≤ 30*Z + 256 + 14*(15*256)) :
    40+312 < Z := by omega

/-- Example of the opposite direction of the same estimate over the base field.
A nonempty combination gives a polynomial with 64 times the weight in roots. -/
theorem support (R t : Nat) (positive : 0 < R) (nonzero : 0 < t)
    (weil : R*R ≤ (64*t-1)*R) : R < 64*t := by
  have a : R ≤ 64*t-1 := Nat.le_of_mul_le_mul_right weil positive
  omega

/-- Pass from field size to actual check support in the total length. -/
theorem exponent (R d c B t : Nat) (size : d^c ≤ R*R)
    (columns : B ≤ (R*R)^2) (check : R < 64*t) :
    (d*B)^c < (64*t)^(4*c+2) := by
  calc
    (d*B)^c = d^c * B^c := Nat.mul_pow _ _ _
    _ ≤ (R*R)*((R*R)^2)^c := Nat.mul_le_mul size (Nat.pow_le_pow_left columns c)
    _ = R^(4*c+2) := by
      rw [Nat.pow_add, Nat.mul_comm _ (R^2), ← Nat.pow_two, ← Nat.pow_mul,
        ← Nat.pow_mul, ← Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_left check (by omega)

/-- Independent of the labels on either prime. The declared reserve may contain
every coordinate where either correction is supported. -/
theorem survives {I : Type} (indices : List I) (hole reserve : I → Bool)
    (more : (indices.filter reserve).length < (indices.filter hole).length) :
    ∃ i ∈ indices, hole i = true ∧ reserve i = false := by
  induction indices with
  | nil => simp at more
  | cons i rest ih =>
    by_cases a : hole i = true ∧ reserve i = false
    · exact ⟨i,by simp,a⟩
    have less : (rest.filter reserve).length < (rest.filter hole).length := by
      cases h : hole i <;> cases r : reserve i <;>
        simp [List.filter_cons,h,r] at more a <;> omega
    obtain ⟨j,hj,property⟩ := ih less
    exact ⟨j,List.mem_cons_of_mem i hj,property⟩

/-- The input to this implication can be any affine cosets. The only place
where the old values are used is at a purported joint hole. -/
theorem project {D I : Type} (sites : List I) (old : D → Prop)
    (test reserve : D → I → Bool) (newHole : D → I → Prop)
    (many : ∀ j, (sites.filter (reserve j)).length < (sites.filter (test j)).length)
    (agree : ∀ j, old j → ∀ i ∈ sites, test j i = true → reserve j i = false → newHole j i)
    (cover : ∀ j, ∀ i ∈ sites, ¬ newHole j i) : ∀ j, ¬ old j := by
  intro j h
  obtain ⟨i,hi,ht,hr⟩ := survives sites _ _ (many j)
  exact cover j i hi (agree j h i hi ht hr)

/-- A public rate for either old rank, with one difference fewer on each
of the first h blocks. -/
theorem rate (d h w A : Nat) (small : h ≤ d) (space : A < w) :
    h + h*(A+(w-A-1)) + (d-h)*(A+(w-A)) = d*w := by
  have a : A + (w-A-1) = w-1 := by omega
  have b : A + (w-A) = w := by omega
  have e : h + h*(w-1) = h*w := by
    conv => lhs; lhs; rw [← Nat.mul_one h]
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [a,b,e,← Nat.add_mul]
  congr 1
  omega

#print axioms margin
#print axioms scaled
#print axioms support
#print axioms exponent
#print axioms survives
#print axioms project
#print axioms rate
end QuadraticNormDemand
