import SafeFindProbe

namespace SafeFind.Strip

variable {a h l j i : ℕ} {b c : Ban} {w : Word}

theorem zero_release (d : Layout h a l) (hj : j<l) (len : w.length = names a) :
    fires (rails w) (releaseKey j) ↔ off w (2*j)=false ∧ off w (2*j+1)=false := by
  have sj : 2*j+1 < sites a := by have := d.fits.trans d.square.le; omega
  have bound : 4*j+2 < w.length := by
    have := constant_bound a
    have := name_limit a
    omega
  simp only [fires,releaseKey,off,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  rw [first_pos (by omega),first_pos bound]
  change _ ↔ bit w (4*j)=false ∧ bit w (4*j+2)=false
  simp

theorem clean_iff (d : Layout h a l) (len : w.length = names a) :
    (∀ j, j<l → fires (rails w) (releaseKey j)) ↔ clear w l :=
  forall_congr' fun _ => forall_congr' fun hj => zero_release d hj len

theorem target_reading (hi : i<sites a) (len : w.length = names a) (k : ℕ) :
    fires (rails w) (targetKey a i k) ↔
      (bit (target a w) i).toNat + (bit w (startT a i+1)).toNat = k := by
  have lim := target_bound hi
  rw [target_read hi]
  simp only [fires,targetKey]
  rw [first_pos (by omega),first_pos (by omega)]

private theorem two_bits (x y u v : Bool) :
    ((if u == v then x.toNat + y.toNat else y.toNat + (!x).toNat) = if v then 2 else 0) ↔
      (x,y) = (u,v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem forbid (h : Valid (sites a) b.1) (len : w.length = names a) :
    fires (rails w) (banKey a (names a) b) ↔ observe (target a w) b.1 = b.2 := by
  obtain ⟨lt,hi⟩ := h
  have u : startT a b.1.1 < w.length := by have := target_bound (lt.trans hi); omega
  have v : startT a b.1.2 < w.length := by have := target_bound hi; omega
  rw [observe,target_read hi,target_read (lt.trans hi)]
  have eq := two_bits (bit w (startT a b.1.1)) (bit w (startT a b.1.2)) b.2.1 b.2.2
  unfold banKey
  dsimp only
  split
  · next e =>
    rw [if_pos e] at eq
    simp only [fires,first_pos u,first_pos v]
    exact eq
  · next e =>
    rw [if_neg e] at eq
    simp only [fires,first_pos v,←len,dual_read u]
    exact eq

theorem distinct_bans (hb : Valid (sites a) b.1) (hc : Valid (sites a) c.1)
    (e : banKey a (names a) b = banKey a (names a) c) : b=c := by
  obtain ⟨⟨i,j⟩,u,v⟩ := b
  obtain ⟨⟨k,r⟩,x,y⟩ := c
  simp only [Valid] at hb hc
  have := target_bound hb.2
  have := target_bound hc.2
  simp only [startT] at *
  cases u <;> cases v <;> cases x <;> cases y <;>
    simp [banKey,startT] at e ⊢ <;> omega

theorem distinct_release (d : Layout h a l) (hj : j<l) (b : Ban) :
    (releaseKey j).1 ≠ (banKey a (names a) b).1 := by
  have := d.fits.trans d.square.le
  simp only [releaseKey,banKey,startT]
  split <;> dsimp only <;> omega

theorem distinct_target (hb : Valid (sites a) b.1) (i k : ℕ) :
    (targetKey a i k).1 ≠ (banKey a (names a) b).1 ∨
    (targetKey a i k).2.1 ≠ (banKey a (names a) b).2.1 := by
  obtain ⟨lt,h⟩ := hb
  have := target_bound h
  simp only [targetKey,banKey,startT] at *
  split <;> dsimp only <;> omega

#print axioms observed_at
#print axioms forbid
end SafeFind.Strip
