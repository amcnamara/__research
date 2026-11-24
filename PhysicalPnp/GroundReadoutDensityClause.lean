import PhysicalPnp.GroundReadoutDensity

/-! Reversible recoding preserves the number of legal visible words. A signed
ternary clause on distinct variables accepts seven eighths, giving a sharp
one-eighth uniform error against every recoded attractive-ground relation. -/
namespace PhysicalPnp.GroundReadoutDensity

noncomputable section

/-- Each listed site contributes the literal opposite to its forbidden value. -/
def clause (S : Finset (Fin n)) (bad x : Cube n) : Prop := ¬ agrees S bad x

theorem clause_iff (S : Finset (Fin n)) (bad x : Cube n) :
    clause S bad x ↔ ∃ i ∈ S, x i ≠ bad i := by classical simp [clause,agrees]

theorem clause_count (S : Finset (Fin n)) (bad : Cube n) :
    (rows (clause S bad)).card = 2^n - 2^(n-S.card) := by
  have eq : rows (clause S bad) = (rows (agrees S bad))ᶜ := by
    ext x
    simp [clause]
  rw [eq,Finset.card_compl,total,cylinder_card]

theorem ternary_count (S : Finset (Fin n)) (bad : Cube n) (three : S.card=3) :
    (rows (clause S bad)).card = 7*2^(n-3) := by
  have enough : 3 ≤ n := by simpa [three] using Finset.card_le_univ S
  have pow : 2^n = 8*2^(n-3) := split_power n 3 enough
  rw [clause_count,three,pow]
  omega

/-- The bijection acts on whole visible words and may be fully nonlinear. -/
def encoded (R : Cube n → Prop) (code : Cube n ≃ Cube n) (x : Cube n) := R (code x)

theorem encoded_count (R : Cube n → Prop) (code : Cube n ≃ Cube n) :
    (rows (encoded R code)).card = (rows R).card := by
  classical
  have image : (rows (encoded R code)).image code = rows R := by
    ext y
    simp only [Finset.mem_image,mem_rows]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact h
    · intro hy
      exact ⟨code.symm y,by simpa [encoded] using hy,code.apply_symm_apply _⟩
  rw [←image,Finset.card_image_of_injective _ code.injective]

def disagreements (F R : Cube n → Prop) := rows (fun x => ¬(F x ↔ R x))

private theorem count_loss (F R : Cube n → Prop) :
    (rows F).card - (rows R).card ≤ (disagreements F R).card := by
  classical
  apply (Finset.le_card_sdiff _ _).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hf,hr⟩ := Finset.mem_sdiff.mp hx
  exact (mem_rows ..).mpr (fun eq => hr ((mem_rows ..).mpr (eq.mp ((mem_rows ..).mp hf))))

private theorem swap_errors (F R : Cube n → Prop) : disagreements R F = disagreements F R := by
  ext x
  simp only [disagreements,mem_rows]
  tauto

/-- Only the cardinality of the target language and exact physical
representability of the competing relation are used. -/
theorem seven_eighths (F R : Cube n → Prop) (code : Cube n ≃ Cube n) (enough : 3 ≤ n)
    (count : (rows F).card = 7*2^(n-3)) (physical : Physical R) :
    2^(n-3) ≤ (disagreements F (encoded R code)).card := by
  classical
  have pow : 2^n = 8*2^(n-3) := split_power n 3 enough
  by_cases proper : ∃y, ¬R y
  · have bound := physical_gap R physical (by omega) proper
    have dif := count_loss F (encoded R code)
    rw [count,encoded_count] at dif
    omega
  · push_neg at proper
    have allRows : rows R = Finset.univ := by ext w; simp [proper]
    have dif := count_loss (encoded R code) F
    rw [count,encoded_count,allRows,Finset.card_univ,total,swap_errors] at dif
    omega

theorem ternary_errors (S : Finset (Fin n)) (bad : Cube n) (three : S.card=3)
    (R : Cube n → Prop) (physical : Physical R) (code : Cube n ≃ Cube n) :
    2^(n-3) ≤ (disagreements (clause S bad) (encoded R code)).card := by
  have enough : 3 ≤ n := by simpa [three] using Finset.card_le_univ S
  exact seven_eighths _ _ code enough (ternary_count S bad three) physical

def uniformError (F R : Cube n → Prop) : ℚ := ((disagreements F R).card : ℚ)/(2:ℚ)^n

theorem ternary_error_rate (S : Finset (Fin n)) (bad : Cube n) (three : S.card=3)
    (R : Cube n → Prop) (physical : Physical R) (code : Cube n ≃ Cube n) :
    1/8 ≤ uniformError (clause S bad) (encoded R code) := by
  have enough : 3 ≤ n := by simpa [three] using Finset.card_le_univ S
  have pow : (2:ℚ)^n = 8*2^(n-3) := by exact_mod_cast split_power n 3 enough
  have count : (2:ℚ)^(n-3) ≤ (disagreements (clause S bad) (encoded R code)).card := by
    exact_mod_cast ternary_errors S bad three R physical code
  unfold uniformError
  rw [le_div_iff₀ (by positivity),pow]
  linarith

theorem no_reversible_representation (S : Finset (Fin n)) (bad : Cube n) (three : S.card=3)
    (code : Cube n ≃ Cube n) :
    ¬ ∃ R : Cube n → Prop, Physical R ∧ ∀ x, clause S bad x ↔ R (code x) := by
  rintro ⟨R,physical,exactly⟩
  have empty : disagreements (clause S bad) (encoded R code) = ∅ := by
    ext x
    simp [disagreements,encoded,exactly]
  have cost := ternary_errors S bad three R physical code
  rw [empty,Finset.card_empty] at cost
  have pos : 0 < 2^(n-3) := by positivity
  omega

/-- The concrete signed CNF record has one literal at each addressed site. -/
def ternaryRecord (i j k : Fin n) (bad : Cube n) : Std.Sat.CNF.Clause (Fin n) :=
  [(i,!(bad i)),(j,!(bad j)),(k,!(bad k))]

theorem record_eval (i j k : Fin n) (bad x : Cube n) :
    (ternaryRecord i j k bad).eval x = true ↔ clause {i,j,k} bad x := by
  have complement : ∀ a b : Bool, (a = !b) ↔ a ≠ b := by decide
  simp [ternaryRecord,clause,agrees,Std.Sat.CNF.Clause.eval,complement]
  tauto

end
end PhysicalPnp.GroundReadoutDensity
