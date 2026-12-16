import SafeFindBalance

namespace SafeFind.Strip

def loadAt (a : ℕ) (f : Labels) (i : ℕ) :=
  if decide (i < area a) then sumOut (here a i) f else sumIn a (here a (i-area a)) f

def bill (a : ℕ) (f : Labels) (p : ℕ → Bool) (i : ℕ) :=
  modulus a - (p i).toNat + loadAt a f i

def settle (a : ℕ) (f : Labels) (p : ℕ → Bool) (i : ℕ) :=
  accept (modulus a) (bill a f p i)

variable {a l i j : ℕ} {f : Labels} {p : ℕ → Bool}

theorem total_load (ha : 0<a) (sf : Small a f) :
    modulus a ∣ totalOn (sites a) (loadAt a f) := by
  have h (i : ℕ) (hi : i<area a) : loadAt a f i = sumOut (here a i) f :=
    if_pos (decide_eq_true hi)
  have j (i : ℕ) (_ : i<area a) : loadAt a f (area a+i) = sumIn a (here a i) f := by
    simp [loadAt]
  unfold sites totalOn
  rw [Nat.two_mul,List.range_add,List.map_append,List.sum_append,List.map_map]
  change modulus a ∣ totalOn (area a) (loadAt a f) +
    totalOn (area a) (fun i => loadAt a f (area a+i))
  rw [congr_total h,congr_total j]
  exact balanced ha sf

theorem load_limit (ha : 0<a) (sf : Small a f) (_hi : i<sites a) :
    loadAt a f i ≤ 9*modulus a := by
  unfold loadAt
  split
  · next hx =>
    have hp := inside_here ha (decide_eq_true_eq.mp hx)
    exact small_total (n:=9) (sf _ hp)
  · exact small_total (n:=9) (fun _ _ => Nat.sub_le _ _)

theorem bill_limit (ha : 0<a) (sf : Small a f) (hi : i<sites a) :
    bill a f p i ≤ 10*modulus a := by
  have := load_limit ha sf hi
  unfold bill
  omega

theorem all_unpaid (ha : 0<a) (sf : Small a f)
    (ok : ∀ i, i<sites a → settle a f p i = true) (hi : i<sites a) :
    p i = false := by
  let m := modulus a
  let n := sites a
  let r := fun j => bill a f p j % m + (p j).toNat
  let q := fun j => m * (bill a f p j / m)
  have bound (j : ℕ) (hj : j<n) : r j ≤ 9 := by
    have e : bill a f p j % m ≤ 8 :=
      (exact_fold (big ha) (bill_limit ha sf hj)).mp (ok _ hj)
    have := Bool.toNat_le (p j)
    unfold r
    omega
  have t := small_total bound
  rw [Nat.mul_comm] at t
  have small : totalOn n r < m := lt_of_le_of_lt t (radix_ok _).1
  have eq (j : ℕ) (_ : j<n) : r j + q j = m + loadAt a f j := by
    have b : 9 < m := big ha
    have w := Bool.toNat_le (p j)
    have e := Nat.mod_add_div (bill a f p j) m
    have apart : bill a f p j = m - (p j).toNat + loadAt a f j := rfl
    unfold r q
    omega
  have h := congr_total eq
  rw [total_add n r q,total_add n (fun _ => m) (loadAt a f),total_const] at h
  have d : m ∣ totalOn n r := by
    rw [Nat.dvd_add_iff_left (show m ∣ totalOn n q from
      multiples (fun _ _ => dvd_mul_right _ _)),h]
    exact Nat.dvd_add (dvd_mul_left ..) (total_load ha sf)
  have z := no_total (Nat.eq_zero_of_dvd_of_lt d small) hi
  exact Bool.toNat_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left z)

theorem idle (ha : 0<a) (i : ℕ) :
    settle a (fun _ _ => 0) (fun _ => false) i = true := by
  unfold settle bill loadAt
  simp only [sumOut,sumIn,Bool.toNat_false,Nat.sub_zero,List.map_const',List.length_range,
    List.sum_replicate, show ∀ i : ℕ, (9:ℕ) • i = 9*i from fun _ => rfl,Nat.mul_zero]
  split
  · rw [Nat.add_zero]
    exact multiple_ok (big ha) (by omega) (Nat.dvd_refl _)
  · exact multiple_ok (big ha) (by omega) ⟨10,by omega⟩

def awake (l j i : ℕ) := rem i (2*l) == 2*j

theorem early (ha : 0<a) (side : 2*l ≤ a) (hj : j<l) (hi : i<sites a) :
    awake l j i = true ∨ settle a (flow a (2*j)) (fun _ => true) i = true := by
  by_cases hx : i < area a
  · have hp := inside_here ha hx
    by_cases root : (here a i).1=0 ∧ (here a i).2 = 2*j
    · left
      have w := site_here a i
      rw [site,root.1,root.2,Nat.mul_zero,Nat.zero_add] at w
      rw [awake,rem,←w,Nat.mod_eq_of_lt (by omega),beq_self_eq_true]
    · right
      rw [settle,bill,loadAt,if_pos (decide_eq_true hx)]
      exact sent_ok hp (by omega) root
  · right
    rw [settle,bill,loadAt,if_neg (mt decide_eq_true_eq.mp hx)]
    unfold sites at hi
    exact received_ok (inside_here ha (by omega))

#print axioms all_unpaid
#print axioms early
end SafeFind.Strip
