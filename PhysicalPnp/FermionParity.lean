import PhysicalPnp.FermionParityKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A one-particle dual-rail interface for matching parity. Hidden graph
vertices and arbitrary nonplanar wiring preserve the characteristic-two
matchgate identities. The four-mode identity tests leakage and copying. -/

namespace PhysicalPnp.FermionParity

abbrev Four := Bool ⊕ Bool
abbrev Six := Bool ⊕ Four

def quad (a b c d : Bool) : Bits Four := put a b (fun i => if i then d else c)
def code (u v : Bool) : Bits Four := quad u (!u) v (!v)

private theorem quad_flips (a b c d : Bool) :
    flip (quad a b c d) (.inl false) = quad (!a) b c d ∧
    flip (quad a b c d) (.inl true) = quad a (!b) c d ∧
    flip (quad a b c d) (.inr false) = quad a b (!c) d ∧
    flip (quad a b c d) (.inr true) = quad a b c (!d) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> rcases i with i|i <;> cases i <;> rfl

/-- The four complementary products in the even sector of the identity. -/
theorem four_term {f : Signature Four} (hf : Wick f) :
    f (quad false false false false) * f (quad true true true true) +
    f (quad false false true true) * f (quad true true false false) +
    f (code false false) * f (code true true) +
    f (code false true) * f (code true false) = 0 := by
  have h := hf (quad false false false true) (quad true true true false)
  obtain ⟨a,b,c,d⟩ := quad_flips false false false true
  obtain ⟨e,g,k,l⟩ := quad_flips true true true false
  simp only [pairing, Fintype.sum_sum_type, Fintype.sum_bool, a,b,c,d,e,g,k,l] at h
  change (_ * _ + _ * _) + (_ * _ + _ * _) = 0 at h
  dsimp [code] at *
  simp only [Bool.not_true, Bool.not_false] at h ⊢
  linear_combination h

/-- With one particle in each pair, the two legal components encode one bit. -/
def NoLeak (f : Signature Four) := ∀ a b c d, a=b ∨ c=d → f (quad a b c d) = 0

abbrev Table := Matrix (Fin 2) (Fin 2) F
def table (f : Signature Four) : Table := fun i j => f (code (i == 1) (j == 1))

theorem rank_one {f : Signature Four} (hf : Wick f) (hc : NoLeak f) : (table f).det = 0 := by
  have h := four_term hf
  rw [hc false false false false (Or.inl rfl), hc false false true true (Or.inl rfl)] at h
  rw [Matrix.det_fin_two, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  simpa [table] using h

/-- The projector that transmits legal occupations and removes the illegal
ones would insert a code check at an internal wire. It violates Wick. -/
def codeProjector : Signature Four := fun x =>
  if x = code false false ∨ x = code true true then 1 else 0

theorem no_code_projector : ¬ Wick codeProjector := by
  intro h
  have fail := four_term h
  revert fail
  decide

/-- Both legal inputs have zero coefficient on every illegal output. -/
def CleanInputs (g : Signature Six) := ∀ b, NoLeak (slice g b (!b))

theorem feed_clean {g : Signature Six} (hg : CleanInputs g) (a b : F) : NoLeak (feed a b g) := by
  intro i j k l h
  have h0 := hg false i j k l h
  have h1 := hg true i j k l h
  simp only [Bool.not_false, Bool.not_true] at h0 h1
  simp only [feed, h0, h1, mul_zero, add_zero]

/-- Every linear combination of the two valid-input output tables is singular,
even after independent changes of the two output bases. All input directions
are covered, including directions expressed in any invertible input basis. -/
theorem changed_basis_rank {g : Signature Six} (hg : Wick g) (hc : CleanInputs g)
    (a b : F) (left right : Table) : (left * table (feed a b g) * right).det = 0 := by
  rw [Matrix.det_mul, Matrix.det_mul, rank_one (feed_wick a b hg) (feed_clean hc a b)]
  simp

def copyEntry (k : Fin 2) : Table := fun i j => if i=k ∧ j=k then 1 else 0

/-- No independent changes of the input and two output logical bases can give
the two standard COPY output tables on a leakage-free input subspace. -/
theorem no_basis_copy {g : Signature Six} (hg : Wick g) (hc : CleanInputs g)
    (a b c d : F) (left right : Table) :
    ¬ (left * table (feed a b g) * right = copyEntry 0 ∧
       left * table (feed c d g) * right = copyEntry 1) := by
  rintro ⟨h0, h1⟩
  have hadd : table (feed (a+c) (b+d) g) = table (feed a b g) + table (feed c d g) := by
    ext i j
    simp only [table, feed, Matrix.add_apply]
    ring
  have h := changed_basis_rank hg hc (a+c) (b+d) left right
  rw [hadd, Matrix.mul_add, Matrix.add_mul, h0, h1, Matrix.det_fin_two] at h
  simp [copyEntry] at h

def Copies (g : Signature Six) := ∀ i a b c d, g (put i (!i) (quad a b c d)) =
  if a=i ∧ b=(!i) ∧ c=i ∧ d=(!i) then 1 else 0

private theorem copy_clean {g : Signature Six} (h : Copies g) : CleanInputs g := by
  intro i a b c d he
  rw [slice, h]
  split
  · rename_i eqs
    rcases eqs with ⟨rfl, rfl, rfl, rfl⟩
    cases c <;> simp at he
  · rfl

/-- A legal input in either basis state must copy to two legal output bits.
The sum of the two input basis states would give a rank-two output table. -/
theorem no_copy {g : Signature Six} (hg : Wick g) : ¬ Copies g := by
  intro h
  have fail := rank_one (feed_wick 1 1 hg) (feed_clean (copy_clean h) 1 1)
  have h0 := h false
  have h1 := h true
  simp only [Bool.not_false, Bool.not_true] at h0 h1
  rw [Matrix.det_fin_two] at fail
  simp [table, feed, slice, code, h0, h1] at fail

/-- First input pair is the target, second is the control. Outputs are control
and updated target. Illegal target/control pairs need no specified behavior. -/
def Cnot (g : Signature (Bool ⊕ Six)) :=
  ∀ t i a b c d, g (put t (!t) (put i (!i) (quad a b c d))) =
    if a=i ∧ b=(!i) ∧ c=(xor i t) ∧ d=(!(xor i t)) then 1 else 0

theorem no_cnot {g : Signature (Bool ⊕ Six)} (hg : Wick g) : ¬ Cnot g := by
  intro h
  apply no_copy (slice_wick hg false true)
  intro i a b c d
  simpa [slice] using h false i a b c d

theorem graph_no_copy (degrees : List ℕ) (m : ℕ) (wiring : Sockets degrees ≃ Paired Six m)
    (w : Fin m → F) : ¬ Copies (graph degrees m wiring w) :=
  no_copy (graph_wick degrees m wiring w)

/-- Two degree-two vertices joined by one internal edge form an ordinary
equality wire. Two such wires can cross in an unrestricted wiring. -/
def swapMiddle : Four ≃ Four := Equiv.swap (.inl true) (.inr false)

def wire : Signature Bool := close 1 (relabel swapMiddle (tensor vertex vertex))

theorem wire_wick : Wick wire := close_wick 1
  (relabel_wick swapMiddle (tensor_wick (vertex_wick Bool) (vertex_wick Bool)))

def crossing : Signature Four := relabel swapMiddle (tensor wire wire)

theorem crossing_wick : Wick crossing := relabel_wick swapMiddle (tensor_wick wire_wick wire_wick)

theorem crossing_table : ∀ a b c d, crossing (quad a b c d) =
    if a=c ∧ b=d then 1 else 0 := by decide

/-- Group the six exposed sockets as (a₀,b₂), (a₁,b₀), (a₂,b₁). -/
def cycleWiring : Six ≃ Six where
  toFun
    | .inl false => .inl false
    | .inl true => .inr (.inr true)
    | .inr (.inl false) => .inr (.inl false)
    | .inr (.inl true) => .inl true
    | .inr (.inr false) => .inr (.inr false)
    | .inr (.inr true) => .inr (.inl true)
  invFun
    | .inl false => .inl false
    | .inl true => .inr (.inl true)
    | .inr (.inl false) => .inr (.inl false)
    | .inr (.inl true) => .inr (.inr true)
    | .inr (.inr false) => .inr (.inr false)
    | .inr (.inr true) => .inl true
  left_inv := by rintro (b|b|b) <;> cases b <;> rfl
  right_inv := by rintro (b|b|b) <;> cases b <;> rfl

def cycle : Signature Six := relabel cycleWiring (tensor vertex (tensor vertex vertex))

theorem cycle_wick : Wick cycle := relabel_wick cycleWiring
  (tensor_wick (vertex_wick Bool) (tensor_wick (vertex_wick Bool) (vertex_wick Bool)))

/-- Every entry tested on three legal bits agrees with COPY. -/
theorem cycle_code_table : ∀ i j k, cycle (put i (!i) (code j k)) =
    if i=j ∧ j=k then 1 else 0 := by decide

/-- One legal input also has a unit entry on the illegal output (11,00). -/
theorem cycle_leaks : cycle (put true false (quad true true false false)) = 1 := by decide

/-- Splitting and merging the projected COPY would preserve the input. Ordinary
wiring includes the leaking assignments, which cancel the desired bit. -/
theorem cycle_join_full : ∀ i j : Bool, (∑ y : Bits Four,
    cycle (put i (!i) y) * cycle (put j (!j) y)) = 0 := by decide

theorem cycle_join_code : ∀ i j : Bool, (∑ k : Bool × Bool,
    cycle (put i (!i) (code k.1 k.2)) * cycle (put j (!j) (code k.1 k.2))) =
    if i=j then 1 else 0 := by decide

section Determinant

variable {α : Type*} [Fintype α] [DecidableEq α]

private def permWeight (A : Matrix α α F) (s : Equiv.Perm α) : F := ∏ i, A (s i) i

omit [DecidableEq α] in
private theorem weight_inv (A : Matrix α α F) (hs : ∀ i j, A i j = A j i) (s : Equiv.Perm α) :
    permWeight A s⁻¹ = permWeight A s := by
  unfold permWeight
  rw [← Equiv.prod_comp s (fun j => A (s⁻¹ j) j)]
  simp only [Equiv.Perm.inv_apply_self]
  exact Finset.prod_congr rfl (fun i _ => hs i (s i))

/-- Symmetric binary matrices retain only self-inverse permutation terms. -/
theorem det_involutions (A : Matrix α α F) (hs : ∀ i j, A i j = A j i) :
    A.det = ∑ s : Equiv.Perm α, if s⁻¹=s then ∏ i, A (s i) i else 0 := by
  let junk (s : Equiv.Perm α) : F := if s⁻¹=s then 0 else permWeight A s
  have cancel : ∑ s, junk s = 0 := by
    apply Finset.sum_ninvolution (fun s : Equiv.Perm α => s⁻¹)
    · intro s
      by_cases h : s⁻¹=s
      · simp [junk, h]
      · simp [junk, h, Ne.symm h, weight_inv A hs, ← two_mul, show (2:F)=0 by decide]
    · intro s h same
      exact h (if_pos same)
    · exact fun _ => Finset.mem_univ _
    · exact inv_inv
  calc
    _ = ∑ s, permWeight A s := by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro s _
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hp|hp <;>
        simp [hp, ZMod.neg_eq_self_mod_two, permWeight]
    _ = (∑ s : Equiv.Perm α, if s⁻¹=s then ∏ i, A (s i) i else 0) + ∑ s, junk s := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s⁻¹=s <;> simp [junk, permWeight, h]
    _ = _ := by rw [cancel, add_zero]

/-- A matching pairs every vertex with a distinct adjacent partner.
Self-inverse permutations count each unordered matching exactly once. -/
def matchings (A : Matrix α α F) : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun s => s⁻¹=s ∧ ∀ i, s i ≠ i ∧ A (s i) i = 1)

theorem det_matching_parity (A : Matrix α α F) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) : A.det = ((matchings A).card : F) := by
  rw [det_involutions A hs]
  simp only [matchings, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : s⁻¹=s
  · by_cases he : ∀ i, A (s i) i = 1
    · have hm (i) : s i ≠ i ∧ A (s i) i = 1 := by
        refine ⟨?_, he i⟩
        intro fixed
        have bit := he i
        rw [fixed, hd] at bit
        exact zero_ne_one bit
      simp [hi, he, hm]
    · have hbad : ¬ ∀ i, s i ≠ i ∧ A (s i) i = 1 := fun h => he (fun i => (h i).2)
      obtain ⟨i, bad⟩ := not_forall.mp he
      have zero : A (s i) i = 0 := by
        have two : ∀ a : F, a ≠ 1 → a=0 := by decide
        exact two _ bad
      have hz : (∏ j, A (s j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) zero
      simp [hi, hbad, hz]
  · simp [hi]

end Determinant

end PhysicalPnp.FermionParity
