import PhysicalPnp.LocalReferenceSpin
import PhysicalPnp.ReferencePrecision

/-! A single degree-one thermometer on a bounded-degree three-spin factor graph.
The probability itself is central and its modular odds decide the raw verifier. -/

namespace PhysicalPnp.SparseReferenceReadout

open LocalReferenceSpin HotReadout ReferenceReadout

variable {d : ℕ}

private instance (f : Formula d) (b : Bool) : Nonempty (Sector f b) := ⟨⟨fun _ => b,rfl⟩⟩

def pinned (f : Formula d) (b : Bool) (s : Sector f b) := LocalReferenceSpin.energy f s.val

def groundEquiv (f : Formula d) (b : Bool) : {s : Sector f b // pinned f b s=0} ≃ GroundAt f b where
  toFun s := ⟨s.val.val,s.property,s.val.property⟩
  invFun s := ⟨⟨s.val,s.property.2⟩,s.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def population (f : Formula d) (w k : ℕ) :=
  occupancy (pinned f false) (pinned f true) (fugacity (radix w k (cap f)))

def read (f : Formula d) (w k : ℕ) := decode (radix w k (cap f)-1) (odds (population f w k))

private theorem qlarge (w k C : ℕ) : 1<radix w k C := by
  unfold radix; apply one_lt_pow₀ (by decide); unfold bits; omega

theorem count (f : Formula d) (w k : ℕ) :
    read f w k = Fintype.card (ParsimoniousCNF.Models f) % (radix w k (cap f)-1) := by
  have ref := (Fintype.card_congr (groundEquiv f false)).trans (ground_false f)
  have result := read_sectors (pinned f false) (pinned f true) (qlarge w k (cap f))
    (fun s => energy_le f s.val) (fun s => energy_le f s.val) ref
  simpa only [read, population, Fintype.card_congr (groundEquiv f true),ground_true] using result

theorem population_band (f : Formula d) (w k : ℕ) :
    population f w k ∈ Set.Icc (1/3:ℚ) (2/3) :=
  occupancy_band (pinned f false) (pinned f true) (fun s => energy_le f s.val)
    (fun s => energy_le f s.val) (sector_sizes f) w k

private def split (f : Formula d) : (Σ b : Bool, Sector f b) ≃ (Spin f → Bool) where
  toFun s := s.2.val
  invFun s := ⟨s (reference f),s,rfl⟩
  left_inv := by rintro ⟨b,s,h⟩; subst b; rfl
  right_inv _ := rfl

theorem sector_sum (f : Formula d) : Fintype.card (Sector f false) + Fintype.card (Sector f true) =
    2 ^ Fintype.card (Spin f) := by
  have h := Fintype.card_congr (split f)
  simp only [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fun,Fintype.card_bool] at h
  exact (Nat.add_comm _ _).trans h

def recordBits (f : Formula d) (w k : ℕ) := Fintype.card (Spin f) + bits w k (cap f)*cap f

theorem denominator_bound (f : Formula d) (w k : ℕ) :
    (population f w k).den ≤ 2^recordBits f w k := by
  have h := ReferencePrecision.denominator (pinned f false) (pinned f true) (qlarge w k (cap f))
    (fun s => energy_le f s.val) (fun s => energy_le f s.val)
  simpa only [population,sector_sum,radix,← pow_mul,← pow_add,recordBits] using h

theorem record_size (f : Formula d) (w k : ℕ) :
    let spins := 2*d+2*f.length+2*literalCount f+2
    let terms := 2*d+3*f.length+2*literalCount f+1
    recordBits f w k = spins+(w+k+terms+2)*terms := by
  simp only [recordBits,spin_count,factor_count,bits]

/-- A polynomial on the original word bounds the number of bits needed for either
sector's normalization exponent and the reduced marginal denominator exponent. -/
theorem verifier_budget (V : Machine) (x : Word) (s p : Polynomial ℕ) (k : ℕ) :
    let n := x.length
    let f := ParsimoniousCNF.verifierCNF V x (s.eval n) (p.eval n)
    let clock := p+p+1
    let v := HistoryCNF.variablePolynomial (HistoryCNF.siteCount V) s clock
    let r := ParsimoniousCNF.recordPolynomial (HistoryCNF.siteCount V) s clock
    let spins := 2*v+4*r+2
    let terms := 2*v+5*r+1
    recordBits f (s.eval n) k ≤ (spins+(s+Polynomial.C k+terms+2)*terms).eval n := by
  dsimp only
  let clock := p+p+1
  let f := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let v := HistoryCNF.variablePolynomial (HistoryCNF.siteCount V) s clock
  let r := ParsimoniousCNF.recordPolynomial (HistoryCNF.siteCount V) s clock
  have hc : clock.eval x.length = p.eval x.length+p.eval x.length+1 := by simp [clock]
  obtain ⟨clauses,literals,_⟩ := ParsimoniousCNF.polynomial_size V.device (HistoryCNF.siteIndex V) x s clock
  rw [hc] at clauses literals
  change f.length ≤ r.eval x.length at clauses
  change literalCount f ≤ r.eval x.length at literals
  have sizeV : v.eval x.length =
      HistoryCNF.variableCount (HistoryCNF.siteCount V) (s.eval x.length) (p.eval x.length+p.eval x.length+1) := by
    simp [v,HistoryCNF.variablePolynomial,HistoryCNF.variableCount,hc]
  have spin : Fintype.card (Spin f) ≤ 2*v.eval x.length + 4*r.eval x.length+2 := by
    rw [spin_count,sizeV]; omega
  have term : cap f ≤ 2*v.eval x.length+5*r.eval x.length+1 := by
    rw [factor_count,sizeV]; omega
  have b : bits (s.eval x.length) k (cap f) ≤ s.eval x.length+k+(2*v.eval x.length+5*r.eval x.length+1)+2 := by
    unfold bits; omega
  simpa only [recordBits,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_C,
    Polynomial.eval_one] using Nat.add_le_add spin (Nat.mul_le_mul b term)

theorem verifier_count (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t) :
    read (ParsimoniousCNF.verifierCNF V x w t) w k = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  rw [count,ParsimoniousCNF.model_count V x w t total,Nat.mod_eq_of_lt]
  have le := Fintype.card_subtype_le
    (fun c : Thermal.Certificate w => (V.run (V.initial x (Thermal.word c)) t).control = .halt true)
  have size := Thermal.certificate_count w
  have large := radix_large w k (cap (ParsimoniousCNF.verifierCNF V x w t))
  change Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ _ at le
  omega

def language (V : Machine) (s p : Polynomial ℕ) (k : ℕ) : Language := fun x =>
  let w := s.eval x.length
  decide (0 < read (ParsimoniousCNF.verifierCNF V x w (p.eval x.length)) w k)

theorem p_equals_np_iff_degree_one (k : ℕ) :
    PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p k) := by
  have eq (V : Machine) (s p : Polynomial ℕ)
      (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p k = ReferenceReadout.language V s p k := by
    funext x
    simp only [language,ReferenceReadout.language,verifier_count V x _ _ k (h x),
      ReferenceReadout.verifier_count V x _ _ k (h x)]
  rw [p_equals_np_iff_reference k]
  exact ⟨fun solve V s p h => (eq V s p h).symm ▸ solve V s p h,
    fun solve V s p h => eq V s p h ▸ solve V s p h⟩

end PhysicalPnp.SparseReferenceReadout
