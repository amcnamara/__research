import ShortParityCriterion

/-! A shorter expansion radius for proper ternary systems, by deleting rows at odd sites. -/
namespace ShortParity

theorem bit_of_positive {a : Mask n} (h : 0 < weight a) : ∃ i, a i = true := by
  apply Classical.byContradiction
  intro none
  have eq : a = emptyMask := by
    funext i
    cases he : a i with
    | false => rfl
    | true => exact False.elim (none ⟨i, he⟩)
  simp [eq] at h

private theorem dot_witness {a b : Mask n} (h : dot a b = true) :
    ∃ i, a i = true ∧ b i = true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases head : a 0 = true ∧ b 0 = true
    · exact ⟨0, head⟩
    · have rest : dot (tailMask a) (tailMask b) = true := by
        cases ea : a 0 <;> cases eb : b 0 <;> simp_all [dot]
      obtain ⟨i, ha, hb⟩ := ih rest
      exact ⟨i.succ, ha, hb⟩

theorem weight_overlap (a b : Mask n) (i : Fin n) (ha : a i = true) (hb : b i = true) :
    weight (sx a b) + 2 ≤ weight a + weight b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change (if a 0 ^^ b 0 then 1 else 0) + weight (sx (tailMask a) (tailMask b)) + 2 ≤
      ((if a 0 then 1 else 0) + weight (tailMask a)) + ((if b 0 then 1 else 0) + weight (tailMask b))
    revert ha hb
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ha hb
      have := weight_sx (tailMask a) (tailMask b)
      simp [ha, hb]; omega
    · intro ha hb
      have := ih (tailMask a) (tailMask b) j ha hb
      cases a 0 <;> cases b 0 <;> simp <;> omega

theorem weight_remove {F : Mask r} (j : Fin r) (hj : F j = true) :
    weight (sx F (unitMask j)) + 1 = weight F := by
  have lo := weight_sx (sx F (unitMask j)) (unitMask j)
  have hi := weight_overlap F (unitMask j) j hj (by simp [unitMask])
  simp only [sx_twice, weight_unit] at lo hi
  omega

variable {r n d : Nat} {X : System r n}

private theorem delete_row (tern : ∀ j, weight (X.row j) = 3) (F : Mask r)
    (pos : 0 < weight F) (B : Nat) (floor : 2 ≤ B) (hb : weight (boundary X F) ≤ B) :
    ∃ H, weight H + 1 = weight F ∧ weight (boundary X H) ≤ B+1 := by
  by_cases empty : weight (boundary X F) = 0
  · obtain ⟨j, hj⟩ := bit_of_positive pos
    refine ⟨sx F (unitMask j), weight_remove j hj, ?_⟩
    rw [boundary_sx, boundary_unit]
    have := weight_sx (boundary X F) (X.row j)
    rw [empty, tern] at this; omega
  · obtain ⟨v, hv⟩ := bit_of_positive (a := boundary X F) (by omega)
    obtain ⟨j, hj, hvj⟩ := dot_witness (a := F) (b := fun i => X.row i v) hv
    refine ⟨sx F (unitMask j), weight_remove j hj, ?_⟩
    rw [boundary_sx, boundary_unit]
    have := weight_overlap (boundary X F) (X.row j) v hv hvj
    rw [tern] at this; omega

/-- Delete exactly q-k rows. Each deletion raises the running boundary allowance by one. -/
theorem trim_rows (tern : ∀ j, weight (X.row j) = 3) (F : Mask r)
    (k B : Nat) (size : k ≤ weight F) (floor : 2 ≤ B) (hb : weight (boundary X F) ≤ B) :
    ∃ G, weight G = k ∧ weight (boundary X G) ≤ B+(weight F-k) := by
  generalize diff : weight F-k = t
  induction t generalizing F B with
  | zero => exact ⟨F, by omega, by omega⟩
  | succ t ih =>
    obtain ⟨H, hs, he⟩ := delete_row tern F (by omega) B floor hb
    obtain ⟨G, hg, gb⟩ := ih H (B+1) (by omega) (by omega) he (by omega)
    exact ⟨G, hg, by omega⟩

def oddMask (a : Mask n) := dot a (fun _ => true)

private theorem odd_weight (a : Mask n) : weight a % 2 = (oddMask a).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (tailMask a)
    change ((if a 0 then 1 else 0) + weight (tailMask a)) % 2 =
      ((a 0 && true) ^^ oddMask (tailMask a)).toNat
    cases ea : a 0 <;> cases eb : oddMask (tailMask a) <;>
      rw [eb] at tail <;> simp only [Bool.toNat_false, Bool.toNat_true] at tail <;>
      simp [Nat.add_mod _ (weight (tailMask a)), tail]

private theorem odd_sx (a b : Mask n) : oddMask (sx a b) = (oddMask a ^^ oddMask b) := dot_sx _ _ _

private theorem odd_boundary (tern : ∀ j, weight (X.row j) = 3) (F : Mask r) :
    oddMask (boundary X F) = oddMask F := by
  generalize eq : weight F = q
  induction q using Nat.strongRecOn generalizing F with
  | ind q ih =>
    by_cases zero : q = 0
    · have he := empty_of_weight_zero (eq.trans zero)
      simp [he, oddMask]
    · obtain ⟨j, hj⟩ := bit_of_positive (a := F) (by omega)
      let H := sx F (unitMask j)
      have size : weight H + 1 = weight F := weight_remove j hj
      have back : sx H (unitMask j) = F := sx_twice _ _
      have step := ih (weight H) (by omega) H rfl
      have bback : sx (boundary X H) (X.row j) = boundary X F := by
        rw [← boundary_unit X j, ← boundary_sx, back]
      have oddRow : oddMask (X.row j) = true := by
        have w := odd_weight (X.row j)
        rw [tern] at w
        cases he : oddMask (X.row j) <;> simp_all
      calc
        oddMask (boundary X F) = (oddMask (boundary X H) ^^ oddMask (X.row j)) := by
          rw [← bback, odd_sx]
        _ = (oddMask H ^^ oddMask (unitMask j)) := by
          rw [step, oddRow]; simp [oddMask]
        _ = oddMask F := by rw [←odd_sx, back]

theorem boundary_parity (tern : ∀ j, weight (X.row j) = 3) (F : Mask r) :
    weight (boundary X F) % 2 = weight F % 2 := by
  rw [odd_weight, odd_weight F, odd_boundary tern]

def WeakThrough (X : System r n) (k : Nat) := ∀ F, weight F ≤ k → weight F ≤ 2*weight (boundary X F)
def StrictThrough (X : System r n) (k : Nat) :=
  ∀ F, F ≠ emptyMask → weight F ≤ k → weight F < 2*weight (boundary X F)

/-- Under weak growth, a saturated 4d-row representation on ≤2d sites has no
    one-row toggle whose endpoint still lies in the moment domain. -/
theorem saturated_toggle_leaves_domain (tern : ∀ j, weight (X.row j) = 3)
    (grow : Expansion X d) (hd : 0 < d) (F : Mask r) (sat : weight F = 4*d)
    (j : Fin r) : 2*d < weight (sx (boundary X F) (X.row j)) := by
  let G := sx F (unitMask j)
  have size : weight G ≤ weight F + 1 := by simpa [G] using weight_sx F (unitMask j)
  have lower : weight F ≤ weight G + 1 := by
    simpa [G] using weight_sx G (unitMask j)
  have oddF : oddMask F = false := by
    have parity := odd_weight F
    cases bit : oddMask F <;> simp_all <;> omega
  have oddG : weight G % 2 = 1 := by
    rw [odd_weight, show oddMask G = (oddMask F ^^ oddMask (unitMask j)) from odd_sx _ _, oddF]
    simp [oddMask]
  have par := boundary_parity tern G
  have bound := grow G (by omega)
  have eq : boundary X G = sx (boundary X F) (X.row j) := by
    simp only [G, boundary_sx, boundary_unit]
  rw [eq] at par bound
  omega

/-- For weak growth the radius floor(20d/3)+1 suffices when d is positive. -/
theorem weak_ternary_criterion (tern : ∀ j, weight (X.row j) = 3) (hd : 0 < d)
    (K : Nat) (radius : 20*d < 3*K) (grow : WeakThrough X K) : Criterion X d := by
  apply criterion_of_sizes (4*d) (fun _ hf => hf.1)
  intro H size Hb
  by_cases short : weight H ≤ K
  · exact grow H short
  · obtain ⟨G, gs, gb⟩ := trim_rows tern H K (2*d) (by omega) (by omega) Hb
    have := grow G (by omega)
    omega

/-- Strict growth saves two rows per low-degree representative, including at either parity.
    The inequalities cover K = max(4d,ceil((20d-8)/3)). -/
theorem strict_ternary_criterion (tern : ∀ j, weight (X.row j) = 3) (hd : 0 < d)
    (K : Nat) (cap : 4*d ≤ K) (radius : 20*d ≤ 3*K+8) (grow : StrictThrough X K) :
    Criterion X d := by
  apply criterion_of_sizes (4*d-2)
  · intro S F low hf
    by_cases empty : F = emptyMask
    · simp [empty]
    · have sz := grow F empty (Nat.le_trans hf.1 cap)
      have par := boundary_parity tern F
      rw [hf.2] at sz par
      omega
  · intro H size Hb
    by_cases empty : H = emptyMask
    · simp [empty]
    · by_cases short : weight H ≤ K
      · exact Nat.le_of_lt (grow H empty short)
      · obtain ⟨G, gs, gb⟩ := trim_rows tern H K (2*d) (by omega) (by omega) Hb
        have nonempty : G ≠ emptyMask := by
          intro e; rw [e, weight_empty] at gs; omega
        have := grow G nonempty (by omega)
        omega

#print axioms trim_rows
#print axioms saturated_toggle_leaves_domain
#print axioms weak_ternary_criterion
#print axioms strict_ternary_criterion

end ShortParity
