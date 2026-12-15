import ExtractPrefix

/-! A deterministic way of adding redundant witness bits. For any small
set each word has an address unused by the others. The bound uses only
integer divisibility in a consecutive interval. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


theorem interval_dvd (a k D : ℕ) (h : ∀ i, i ≤ k → a+i ∣ D) :
    a.ascFactorial (k+1) ∣ D * k.factorial := by
  induction k generalizing a with
  | zero => simpa [Nat.ascFactorial_succ] using h 0 le_rfl
  | succ k ih =>
    have hl := Nat.mul_dvd_mul_left (a+(k+1)) (ih a (fun i hi => h i (by omega)))
    have hr := Nat.mul_dvd_mul_left a (ih (a+1) (by
      intro i hi
      rw [add_assoc,add_comm 1]
      exact h _ (by omega)))
    rw [Nat.succ_ascFactorial] at hr
    have hd := Nat.dvd_sub hl hr
    rw [← Nat.sub_mul,Nat.add_sub_cancel_left] at hd
    rw [Nat.ascFactorial_succ,Nat.factorial_succ,mul_left_comm D]
    exact hd

theorem interval_ge (a k : ℕ) (ha : k < a) :
    2^k * k.factorial ≤ a.ascFactorial (k+1) := by
  induction k with
  | zero => simpa [Nat.ascFactorial_succ] using ha
  | succ k ih =>
    rw [Nat.ascFactorial_succ,pow_succ,Nat.factorial_succ]
    have eq : 2^k * 2 * ((k+1) * k.factorial) = 2*(k+1) * (2^k * k.factorial) := by ring
    rw [eq]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem escapes (D k : ℕ) (hd : 0 < D) (hs : D < 2^k) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 2*k+1 ∧ ¬ a ∣ D := by
  by_contra! no
  have he := interval_dvd (k+1) k D fun i hi => no (k+1+i) (by omega) (by omega)
  have hb := (interval_ge (k+1) k (by omega)).trans
    (Nat.le_of_dvd (Nat.mul_pos hd (Nat.factorial_pos k)) he)
  exact (not_le.mpr hs) (Nat.le_of_mul_le_mul_right hb (Nat.factorial_pos _))

variable {A J L W : Type} {n K : ℕ}

theorem unique_residue (B : Finset W) (hc : B.card ≤ K)
    (v : W → ℕ) (bound : ∀ x ∈ B, v x < 2^n) (inj : Set.InjOn v B)
    (x : W) (hx : x ∈ B) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 2*(n*K+1)+1 ∧ ∀ y ∈ B, v y % a = v x % a → y = x := by
  classical
  let f := fun y => (v y - v x) + (v x - v y)
  let D := ∏ y ∈ B.erase x, f y
  have hD : 0 < D := prod_pos fun y hy => by
    have hne : v y ≠ v x := fun e => (mem_erase.mp hy).1 (inj (mem_erase.mp hy).2 hx e)
    unfold f
    omega
  have hl : D < 2^(n*K+1) := by
    have hm : D ≤ ∏ _y ∈ B.erase x, 2^n := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro y hy
      have := bound y (mem_erase.mp hy).2
      have := bound x hx
      unfold f
      omega
    rw [prod_const,← pow_mul] at hm
    have ha := Nat.mul_le_mul_left n ((card_erase_le (a := x)).trans hc)
    exact lt_of_le_of_lt (hm.trans (Nat.pow_le_pow_right (by decide : 2 > 0) ha))
      (by rw [pow_succ]; have : 0 < 2^(n*K) := (by positivity); omega)
  obtain ⟨a,ha,hh,nd⟩ := escapes D _ hD hl
  refine ⟨a,ha,hh,?_⟩
  intro y hy he
  refine Classical.byContradiction fun hne => ?_
  refine nd (dvd_trans ?_ (dvd_prod_of_mem f (mem_erase.mpr ⟨hne,hy⟩)))
  unfold f
  rcases le_total (v x) (v y) with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact (Nat.modEq_iff_dvd' h).mp he.symm
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp he

/-- Slot none is a marker independent of the data bits. -/
def payload (w : Word L) : Word (Option L)
  | none => 1
  | some i => w i

def Exposes (E : W → Word J) (project : W → Word L) (loc : A → Option L → J)
    (X : Finset W) (K : ℕ) : Prop :=
  ∀ B ⊆ X, B.card ≤ K → ∀ x ∈ B, ∃ d, ∀ y ∈ B, ∀ i,
    E y (loc d i) = (by classical exact if y = x then payload (project y) i else 0)

abbrev Addr (n K : ℕ) := Fin (2*(n*K+1)+1) × Fin (2*(n*K+1)+1)

def extra (n K : ℕ) (v : ℕ) (w : Word L) (d : Addr n K) (i : Option L) : Bit :=
  if v % (d.1.val+1) = d.2.val then payload w i else 0

theorem expose_by_residues (E : W → Word J) (project : W → Word L)
    (loc : Addr n K → Option L → J) (X : Finset W)
    (v : W → ℕ) (bound : ∀ x ∈ X, v x < 2^n) (inj : Set.InjOn v X)
    (reads : ∀ x ∈ X, ∀ d i, E x (loc d i) = extra n K (v x) (project x) d i) :
    Exposes E project loc X K := by
  classical
  intro B sub hc x hx
  obtain ⟨a,ha,hl,iso⟩ := unique_residue B hc v (fun y hy => bound y (sub hy))
    (inj.mono (show (↑B : Set W) ⊆ X from sub)) x hx
  refine ⟨(⟨a-1,by omega⟩,⟨v x % a,lt_of_lt_of_le (Nat.mod_lt _ ha) hl⟩),?_⟩
  intro y hy i
  rw [reads y (sub hy)]
  dsimp only [extra]
  rw [Nat.sub_add_cancel ha]
  split
  · rename_i he
    rw [iso y hy he]
    simp
  · rename_i he
    have ne : y ≠ x := by rintro rfl; exact he rfl
    simp [ne]

#print axioms expose_by_residues

end
end PublicExtraction
