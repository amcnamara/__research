import SafeFindNames

namespace SafeFind.Strip

variable {a i j e : ℕ} {w : Word}

theorem ribbon_value (w : Word) (a e : ℕ) (v : Bool) :
    number w (constant a) (ribbon a e v) =
      if v then tally (fun j => bit w (labelName a e j)) (radix a)
      else modulus a - tally (fun j => bit w (labelName a e j)) (radix a) := by
  let f := fun j => bit w (labelName a e j)
  have h (j : ℕ) (hj : j < radix a) :
      sense w (constant a) (ribbon a e v) j = (f j == v) := by
    rw [sense,ribbon,pin_map hj]
    rfl
  rw [number,ribbon_size]
  cases v with
  | true =>
    refine tally_eq ?_
    exact fun j hj => by simpa [f] using h j hj
  | false =>
    have t := tally_complement f (radix a)
    rw [← (radix_ok a).2] at t
    change _ = modulus a - tally f (radix a)
    have eq : modulus a - tally f (radix a) = tally (fun i => ! f i) (radix a) := by omega
    rw [eq]
    exact tally_eq (fun j hj => by simpa using h j hj)

theorem ports_value (w : Word) (ha : 0<a) (hi : i < sites a) :
    ((portsAt a i).map (number w (constant a))).sum = loadAt a (labels w a) i := by
  rw [portsAt,List.map_map,ordered ha hi]
  unfold loadAt
  split
  · next hp =>
    apply congr_total (n:=9)
    intro k _
    simp only [Function.comp_apply,hp,leftEnd,ite_true,ribbon_value]
    rfl
  · next hp =>
    apply congr_total (n:=9)
    intro k _
    simp only [Function.comp_apply,leftEnd,if_neg hp,ribbon_value]
    rfl

theorem initial_value (ha : 0<a) (one : bit w (constant a) = true) (i : ℕ) :
    number w (constant a) (initial a i) = modulus a - (paid w a i).toNat := by
  let u := sense w (constant a) (initial a i)
  have pos := radix_min ha
  have lim (j : ℕ) (hj : j<radix a+4) :
      u j = if j==0 then !paid w a i else decide (j < radix a) := by
    dsimp only [u,sense,initial]
    rw [pin_map hj]
    split
    · rw [down_read]; rfl
    · simp [read,one]
  have zero : tally u (radix a+4) = tally u (radix a) := by
    apply pad_tally _ (by omega)
    intro j h hj
    rw [lim j hj,if_neg (by simpa using (show j ≠ 0 by omega)),decide_eq_false (Nat.not_lt_of_ge h)]
  have debt : tally (fun j => !u j) (radix a) = (paid w a i).toNat := by
    rw [pad_tally (r:=1) _ (by omega)]
    · simp only [tally,lim 0 (by omega),beq_self_eq_true,ite_true,Bool.not_not,
        Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    · intro j hj hj'
      rw [lim j (by omega),if_neg (by simpa using (show j ≠ 0 by omega)),
        decide_eq_true hj',Bool.not_true]
  have h := tally_complement u (radix a)
  rw [debt,←(radix_ok a).2] at h
  rw [number,width_initial]
  change tally u _ = _
  omega

theorem site_value (ha : 0<a) (hi : i<sites a) (one : bit w (constant a)=true) :
    number w (constant a) (initial a i) + ((portsAt a i).map (number w (constant a))).sum =
      bill a (labels w a) (paid w a) i := by
  rw [initial_value ha one,ports_value w ha hi]
  rfl

end SafeFind.Strip
