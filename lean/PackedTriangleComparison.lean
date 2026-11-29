import PauliBankTriangleGeometry

/-! Compare nonnegative homogeneous coefficients by one exact integer evaluation on a
Kronecker grid. The coefficient sums and the radix bound are checked separately. -/
namespace PauliBank

private theorem cast_pos_toNat (a : Int) (h : 0≤a) : (a:ℝ) = (a.toNat:ℝ) := by
  exact_mod_cast (Int.toNat_of_nonneg h).symm

namespace Row

def mass : {n : Nat} → Row n → Nat
  | 0, .base a => a.toNat
  | _+1, .next a r => a.toNat + mass r

def pack (b : Nat) : {n : Nat} → Row n → Nat
  | 0, .base a => a.toNat
  | _+1, .next a r => a.toNat + b*pack b r

theorem eval_pack (b : Nat) {n : Nat} (r : Row n) (h : positive r = true) :
    eval b 1 r = (pack b r : ℝ) := by
  induction r with
  | base a => have ha : 0≤a := by simpa [positive] using h
              exact cast_pos_toNat a ha
  | next a r ih =>
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [eval,pack,ih h.2,cast_pos_toNat a h.1]

theorem pack_one {n : Nat} (r : Row n) : pack 1 r = mass r := by
  induction r with
  | base a => rfl
  | next a r ih => simp [pack,mass,ih]

theorem pack_small {n b : Nat} (r : Row n) (h : mass r < b) : pack b r < b^(n+1) := by
  induction r with
  | base a => simpa [pack,mass] using h
  | @next n a r ih =>
    simp only [mass] at h
    have ht := ih (by omega : mass r < b)
    have mult := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ht)
    simp only [pack,pow_succ,Nat.mul_succ,Nat.succ_eq_add_one] at *
    nlinarith [show a.toNat < b by omega]

def digitCheck (b : Nat) : Nat → Nat → Nat → Bool
  | 0, p, q => decide (p % b ≤ q % b)
  | n+1, p, q => decide (p % b ≤ q % b) && digitCheck b n (p/b) (q/b)

private theorem dig {a b : Nat} (ha : a<b) (t : Nat) :
    (a + b*t)%b = a ∧ (a+b*t)/b = t := by
  have hb : 0<b := by omega
  simp [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb,Nat.mod_eq_of_lt ha,
    Nat.div_eq_of_lt ha]

theorem compare_digits {n b : Nat} (p q : Row n) (hp : positive p=true) (hq : positive q=true)
    (sp : mass p < b) (sq : mass q < b) (top₁ top₂ : Nat)
    (test : digitCheck b n (pack b p + b^(n+1)*top₁) (pack b q + b^(n+1)*top₂) = true)
    {y z : ℝ} (hy : 0≤y) (hz : 0≤z) : eval y z p ≤ eval y z q := by
  induction p generalizing top₁ top₂ with
  | base a =>
    cases q with
    | base d =>
      simp only [positive,decide_eq_true_eq] at hp hq
      simp only [mass] at sp sq
      simp only [digitCheck,pack,Nat.zero_add,pow_one,(dig sp _).1,(dig sq _).1,decide_eq_true_eq] at test
      change (a:ℝ) ≤ (d:ℝ)
      exact_mod_cast (show a≤d by omega)
  | @next n a p ih =>
    cases q with
    | next d q =>
      simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp hq
      simp only [mass] at sp sq
      have sa : a.toNat<b := by omega
      have sd : d.toNat<b := by omega
      have split (v k t : Nat) :
          (v+b*k)+b^(n+1+1)*t = v+b*(k+b^(n+1)*t) := by ring
      simp only [digitCheck,pack,split,(dig sa _).1,(dig sd _).1,
        (dig sa _).2,(dig sd _).2,Bool.and_eq_true,decide_eq_true_eq] at test
      have head : (a:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show a≤d by omega)
      exact add_le_add (mul_le_mul_of_nonneg_right head (pow_nonneg hz _))
        (mul_le_mul_of_nonneg_left (ih q hp.2 hq.2 (by omega) (by omega) top₁ top₂ test.2) hy)

end Row

namespace Triangle

def mass : {n : Nat} → Triangle n → Nat
  | 0, .base a => a.toNat
  | _+1, .next r p => Row.mass r + mass p

def pack (b stride : Nat) : {n : Nat} → Triangle n → Nat
  | 0, .base a => a.toNat
  | _+1, .next r p => Row.pack b r + b^stride * pack b stride p

theorem eval_pack (b stride : Nat) {n : Nat} (p : Triangle n) (h : positive p=true) :
    eval ((b:ℝ)^stride) b 1 p = (pack b stride p:ℝ) := by
  induction p with
  | base a => have ha : 0≤a := by simpa [positive] using h
              exact cast_pos_toNat a ha
  | next r p ih =>
    simp only [positive,Bool.and_eq_true] at h
    simp [eval,pack,Row.eval_pack _ _ h.1,ih h.2]

theorem pack_one (stride : Nat) {n : Nat} (p : Triangle n) : pack 1 stride p = mass p := by
  induction p with
  | base a => rfl
  | next r p ih => simp [pack,mass,Row.pack_one,ih]

theorem eval_mass {n : Nat} (p : Triangle n) (h : positive p=true) :
    eval 1 1 1 p = (mass p:ℝ) := by simpa [pack_one] using eval_pack 1 1 p h

def digitCheck (b stride : Nat) : Nat → Nat → Nat → Bool
  | 0, p, q => decide (p % b ≤ q % b)
  | n+1, p, q => Row.digitCheck b (n+1) p q && digitCheck b stride n (p/b^stride) (q/b^stride)

theorem compare_digits {n b stride : Nat} (hsize : n+1 ≤ stride) (p q : Triangle n)
    (hp : positive p=true) (hq : positive q=true) (sp : mass p < b) (sq : mass q < b)
    (test : digitCheck b stride n (pack b stride p) (pack b stride q) = true)
    {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : eval x y z p ≤ eval x y z q := by
  induction p with
  | base a =>
    cases q with
    | base d =>
      simp only [positive,decide_eq_true_eq] at hp hq
      simp only [mass] at sp sq
      simp only [digitCheck,pack,Nat.mod_eq_of_lt sp,Nat.mod_eq_of_lt sq,decide_eq_true_eq] at test
      change (a:ℝ) ≤ (d:ℝ)
      exact_mod_cast (show a≤d by omega)
  | @next n r p ih =>
    cases q with
    | next s q =>
      simp only [positive,Bool.and_eq_true] at hp hq
      simp only [mass] at sp sq
      have hr : Row.mass r < b := by omega
      have hs : Row.mass s < b := by omega
      have hb : 0<b := by omega
      have hstep : 0<b^stride := pow_pos hb _
      have power : b^stride = b^(n+2) * b^(stride-(n+2)) := by
        rw [←pow_add, Nat.add_sub_of_le hsize]
      have bound (v : Row (n+1)) (small : Row.mass v < b) :
          Row.pack b v < b^stride := lt_of_lt_of_le (Row.pack_small v small)
            (Nat.pow_le_pow_right hb hsize)
      simp only [digitCheck,pack,Bool.and_eq_true] at test
      have top := test.1
      rw [power] at top
      simp only [Nat.mul_assoc] at top
      have inner := test.2
      simp only [Nat.add_mul_div_left _ _ hstep,Nat.div_eq_of_lt (bound r hr),
        Nat.div_eq_of_lt (bound s hs),Nat.zero_add] at inner
      exact add_le_add (Row.compare_digits r s hp.1 hq.1 hr hs _ _ top hy hz)
        (mul_le_mul_of_nonneg_left (ih (by omega) q hp.2 hq.2 (by omega) (by omega) inner) hx)

end Triangle
end PauliBank
