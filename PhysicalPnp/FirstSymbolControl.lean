import PhysicalPnp.RotationReadout

/-! A constant-time raw decision and its fixed-temperature reference-spin readout.
Each allowed certificate accepts exactly when the input begins with true. -/

namespace PhysicalPnp.FirstSymbolControl

def language : Language
  | [] => false
  | b :: _ => b

/-- A single live state and the original tape alphabet suffice. On the empty
word the initial symbol is the delimiter, even when a certificate is present. -/
def verifier : Machine where
  extraStates := 0
  workSymbols := 0
  transition _ symbol :=
    let answer := match symbol with
      | .inl (.bit b) => b
      | _ => false
    ⟨.stay,.halt answer,symbol⟩

theorem one_step (x certificate : Word) :
    (verifier.run (verifier.initial x certificate) 1).control = .halt (language x) := by
  cases x <;> rfl

theorem inP : InP language := by
  exact ⟨verifier,1,fun x => by simpa only [Polynomial.eval_one] using one_step x []⟩

theorem total (x : Word) (w : ℕ) : Thermal.TotalAt verifier x w 1 :=
  fun certificate _ => ⟨language x,one_step x certificate⟩

theorem certificate_count (x : Word) (w : ℕ) :
    Fintype.card (Thermal.AcceptingCertificates verifier x w 1) =
      if language x then 2^(w+1)-1 else 0 := by
  rw [Fintype.card_subtype]
  have size := Thermal.certificate_count w
  cases h : language x <;> simp [one_step,h] at size ⊢
  omega

/-- The uniformly compiled fixed-bath decision on every raw word, with the
input length as witness bound and the constant polynomial one as deadline. -/
theorem fixed_bath_language : FixedBathVerifier.language verifier Polynomial.X 1 = language := by
  funext x
  have correct (w t : ℕ) (ht : t=1) : decide (0 < FixedBathVerifier.read
      (ParsimoniousCNF.verifierCNF verifier x w t) w) = language x := by
    subst t
    rw [FixedBathVerifier.verifier_count verifier x w 1 (total _ _),certificate_count]
    have growth : 1 < (2:ℕ)^(w+1) := one_lt_pow₀ (by decide) (by omega)
    cases language x <;> simp [growth]
  exact correct _ _ (by simp)

def input (b : Bool) (k : ℕ) : Word := b :: List.replicate k false

theorem input_length (b : Bool) (k : ℕ) : (input b k).length=k+1 := by simp [input]

def formula (b : Bool) (k : ℕ) := ParsimoniousCNF.verifierCNF verifier (input b k) (k+1) 1

/-- The encoded CNFs have all bounded certificates as models on one input and
no models on the other, counting all auxiliary records. -/
theorem models (b : Bool) (k : ℕ) : Fintype.card (ParsimoniousCNF.Models (formula b k)) =
    if b then 2^(k+1+1)-1 else 0 := by
  exact (ParsimoniousCNF.model_count verifier (input b k) (k+1) 1 (total _ _)).trans (certificate_count ..)

theorem read (b : Bool) (k : ℕ) : FixedBathVerifier.read (formula b k) (k+1) =
    if b then 2^(k+1+1)-1 else 0 :=
  (FixedBathVerifier.verifier_count verifier (input b k) (k+1) 1 (total _ _)).trans (certificate_count ..)

theorem read_positive (b : Bool) (k : ℕ) : 0 < FixedBathVerifier.read (formula b k) (k+1) ↔ b=true := by
  rw [read]
  have growth : 1 < (2:ℕ)^(k+1+1) := one_lt_pow₀ (by decide) (by omega)
  cases b <;> simp [growth]

section

open private top pin source from PhysicalPnp.HistoryCNF
open private named from PhysicalPnp.ParsimoniousCNF

private theorem pin_lengths {w k d : ℕ} (e : S ≃ Fin k) (load : Mark → S) (j : Fin (2*d+1))
    (x y : Word) (len : x.length=y.length) (pos : ℤ) :
    (pin e load j (source x w pos)).map List.length = (pin e load j (source y w pos)).map List.length := by
  by_cases neg : pos < 0
  · simp [source,pin,neg]
  by_cases data : pos.toNat < y.length+1
  · simp [source,pin,neg,len,data]
  by_cases cert : pos.toNat-(y.length+1)<w <;> simp [source,pin,neg,len,data,cert]

private theorem top_lengths (D : LocalDevice) (e : D.State ≃ Fin k) (x y : Word)
    (len : x.length=y.length) (w d : ℕ) :
    (top D e x w d).map List.length = (top D e y w d).map List.length := by
  simp only [top,LocalCNF.each,List.map_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  exact pin_lengths _ _ j _ _ len _

private theorem relabel_lengths (F : Std.Sat.CNF α) (g : α → β) :
    (F.relabel g).map List.length = F.map List.length := by
  simp [Std.Sat.CNF.relabel,Std.Sat.CNF.Clause.relabel,List.map_map,Function.comp_def]

/-- Holding the input length and verifier fixed leaves every clause width
unchanged. A different fixed tape symbol changes which literal is pinned. -/
theorem verifier_shape (V : Machine) (x y : Word) (len : x.length=y.length) (w t : ℕ) :
    (ParsimoniousCNF.verifierCNF V x w t).map List.length =
      (ParsimoniousCNF.verifierCNF V y w t).map List.length := by
  simp only [ParsimoniousCNF.verifierCNF,ParsimoniousCNF.encode,relabel_lengths,named,
    HistoryCNF.named,List.map_append,top_lengths _ _ _ _ len]

end

theorem same_geometry (k : ℕ) :
    PlanarVerifierReadout.rows (formula true k)=PlanarVerifierReadout.rows (formula false k) ∧
    PlanarVerifierReadout.columns (formula true k)=PlanarVerifierReadout.columns (formula false k) := by
  have shape := verifier_shape verifier (input true k) (input false k) (by simp [input_length]) (k+1) 1
  change (formula true k).map List.length = (formula false k).map List.length at shape
  have clauses := congrArg List.length shape
  simp only [List.length_map] at clauses
  have occurrences : LocalReferenceSpin.literalCount (formula true k) =
      LocalReferenceSpin.literalCount (formula false k) := congrArg List.sum shape
  simp only [PlanarVerifierReadout.rows,PlanarVerifierReadout.columns,LocalReferenceSpin.spin_count,
    LocalReferenceSpin.factor_count,clauses,occurrences,and_self]

/-- Each CNF receives the wire length selected by the verifier apparatus. -/
def rate (b : Bool) (k : ℕ) : ℚ :=
  FixedBathVerifier.population (formula b k)
    (FixedBathVerifier.length (k+1) (PlanarVerifierReadout.maxEnergy (formula b k)))

/-- The public geometry and wire length coincide, so the same exact rational
decoder distinguishes the two equilibrium populations. -/
theorem rates_ne (k : ℕ) : rate true k ≠ rate false k := by
  intro eq
  have geo := same_geometry k
  have cap : PlanarVerifierReadout.maxEnergy (formula true k)=PlanarVerifierReadout.maxEnergy (formula false k) := by
    simp only [PlanarVerifierReadout.maxEnergy,geo.1,geo.2]
  have reads : FixedBathVerifier.read (formula true k) (k+1)=FixedBathVerifier.read (formula false k) (k+1) := by
    change ReferenceReadout.decode _ (ReferenceReadout.odds (rate true k)) =
      ReferenceReadout.decode _ (ReferenceReadout.odds (rate false k))
    rw [eq,cap]
  rw [read,read] at reads
  have growth : 1 < (2:ℕ)^(k+1+1) := one_lt_pow₀ (by decide) (by omega)
  simp at reads
  omega

/-- A common decision tree has access to independent unpinned leaf outcomes
and its own randomness. It may depend on the common public input length. -/
theorem shot_budget (k : ℕ) {t : ℕ} (test : Precision.ShotTest t)
    (yes : 2/3 ≤ test.accept (rate true k)) (no : test.accept (rate false k) ≤ 1/3) :
    9^((input true k).length+1) ≤ t :=
  input_length true k ▸ PlanarLeafNoise.calibrated_budget (formula true k) (formula false k) (k+1) test yes no

/-- The same two raw words under the reversible rotation interface. -/
theorem rotation_budget {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : ℕ) (P : LeafRotation.Program ι) (v : LeafRotation.Register ι) (unit : ‖v‖=1)
    (t : ℕ) (U : LeafRotation.Register ι →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ QuantumReadout.yesProbability S (U (LeafRotation.run P (rate true k) v t)))
    (no : QuantumReadout.yesProbability S (U (LeafRotation.run P (rate false k) v t)) ≤ 1/3) :
    3^((k+1)+2) ≤ 6*t :=
  LeafRotation.calibrated_budget (formula true k) (formula false k) (k+1) P v unit t U S yes no

theorem ten_bit_shots {t : ℕ} (test : Precision.ShotTest t)
    (yes : 2/3 ≤ test.accept (rate true 9)) (no : test.accept (rate false 9) ≤ 1/3) :
    31381059609 ≤ t := shot_budget 9 test yes no

theorem ten_bit_calls {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : LeafRotation.Program ι) (v : LeafRotation.Register ι) (unit : ‖v‖=1)
    (t : ℕ) (U : LeafRotation.Register ι →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ QuantumReadout.yesProbability S (U (LeafRotation.run P (rate true 9) v t)))
    (no : QuantumReadout.yesProbability S (U (LeafRotation.run P (rate false 9) v t)) ≤ 1/3) :
    88574 ≤ t := by
  have h := rotation_budget 9 P v unit t U S yes no
  norm_num at h
  omega

/-- Calibration with both actual candidate populations gives a one-sided
single-qubit test whose cost is bounded in terms of their actual separation. -/
theorem known_pair (k : ℕ) :
    let p : ℝ := rate true k
    let r : ℝ := rate false k
    let t := RotationReadout.queries p r
    (t:ℝ) < Real.pi/(3*|p-r|)+1 ∧
      3/4 ≤ QuantumReadout.yesProbability (RotationReadout.accepting r t)
        (LeafRotation.run RotationReadout.repeatForward p (RotationReadout.ket 0) t) ∧
      QuantumReadout.yesProbability (RotationReadout.accepting r t)
        (LeafRotation.run RotationReadout.repeatForward r (RotationReadout.ket 0) t) = 0 := by
  let n (b) := FixedBathVerifier.length (k+1) (PlanarVerifierReadout.maxEnergy (formula b k))
  have ne : ((rate true k:ℚ):ℝ) ≠ ((rate false k:ℚ):ℝ) := by exact_mod_cast rates_ne k
  exact RotationReadout.planar_pair (PlanarVerifierReadout.problem (formula true k)) (PlanarVerifierReadout.refRow _)
    (PlanarVerifierReadout.columns_pos _) (n true) (PlanarVerifierReadout.problem (formula false k))
    (PlanarVerifierReadout.refRow _) (PlanarVerifierReadout.columns_pos _) (n false) ne

end PhysicalPnp.FirstSymbolControl
