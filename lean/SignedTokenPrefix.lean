import Std

/- A constant XOR has even variation on every two leaves of any one
   row. The converse is unnecessary. Positions are zero based. -/
namespace SignedTokenPrefix

def cut (r k t x : Nat) : Prop := r = t ∧ x < k
def hit (u i t x : Nat) : Prop := u = t ∧ x = i

def balanced (n : Nat) (a b c : Nat → Nat → Prop) : Prop :=
  ∀ t x y, x < n → y < n →
    ((a t x ↔ a t y) ↔ ((b t x ↔ b t y) ↔ (c t x ↔ c t y)))

private theorem same {p q : Prop} : (p ↔ q) ↔ ((p ∧ q) ∨ (¬p ∧ ¬q)) := by
  by_cases a : p <;> by_cases b : q <;> simp [a, b]

private theorem cancels {p q : Prop} (h : p ↔ (q ↔ p)) : q := by
  by_cases a : p <;> simpa [a] using h

theorem step {r k u i s l n : Nat}
    (lo : 3 ≤ k) (hi : k < n) (ok : i < n) (fresh : u = r → i < k)
    (h : balanced n (cut r k) (hit u i) (cut s l)) :
    u = r ∧ i+1 = k ∧ s = r ∧ l+1 = k := by
  have neq : ¬ (s = r ∧ l = k) := by
    rintro ⟨rfl,rfl⟩
    have a := (cancels (h u i 0 ok (by omega))).mp ⟨rfl,rfl⟩
    have b := (cancels (h u i 1 ok (by omega))).mp ⟨rfl,rfl⟩
    unfold hit at a b
    omega
  have endPair := h r (k-1) k (by omega) hi
  have different : ¬ (hit u i r (k-1) ↔ hit u i r k) := by
    intro h0
    have h1 : cut s l r (k-1) ↔ cut s l r k := by
      unfold cut
      constructor <;> omega
    have h2 := endPair.mpr ⟨fun _ => h1, fun _ => h0⟩
    exact Nat.lt_irrefl _ (h2.mp ⟨rfl,by omega⟩).2
  simp only [hit,same] at different
  have step1 : u = r ∧ i+1 = k := by omega
  have nextPair := h r (k-2) (k-1) (by omega) (by omega)
  have dis : ¬ (cut s l r (k-2) ↔ cut s l r (k-1)) := by
    intro he
    have hc := nextPair.mp ⟨fun _ => ⟨rfl,by omega⟩,fun _ => ⟨rfl,by omega⟩⟩
    have hm := (hc.mpr he).mpr ⟨step1.1,by omega⟩
    have hw := hm.2
    omega
  simp only [cut,same] at dis
  exact ⟨step1.1,step1.2,by omega,by omega⟩

theorem finish {r u i v j n : Nat} (bound : 5 ≤ n)
    (h : balanced n (cut r 2) (hit u i) (hit v j)) :
    u = r ∧ v = r ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  have mem (x : Nat) (hx : x < 2) : (u = r ∧ x = i) ∨ (v = r ∧ x = j) := by
    by_cases a : u = r ∧ x = i
    · exact Or.inl a
    by_cases b : v = r ∧ x = j
    · exact Or.inr b
    have leave (y : Nat) (low : 2 ≤ y) (high : y < n) : y = i ∨ y = j := by
      by_cases e : y = i
      · exact Or.inl e
      by_cases f : y = j
      · exact Or.inr f
      have eq := (h r x y (by omega) high).mpr (by simp [hit,a,b,e,f])
      have bad := (eq.mp ⟨rfl,hx⟩).2
      omega
    have e := leave 2 (by decide) (by omega)
    have f := leave 3 (by decide) (by omega)
    have g := leave 4 (by decide) (by omega)
    omega
  have a := mem 0 (by decide)
  have b := mem 1 (by decide)
  omega

#print axioms step
#print axioms finish

end SignedTokenPrefix
