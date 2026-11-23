import PhysicalPnp.ParityGuard

/-! The guarded rows are parities of explicit supports on one extra spin.
A public integer offset converts their weighted mismatches into the original
objective. Positivity bounds both binary magnitudes and unit multiplicities. -/
namespace PhysicalPnp.ParityGuard

open CubicEncoding (sign)
open ClauseWalsh (parity)

def liftSupport (s : Finset (Fin n)) := s.map (Fin.succEmb n)

def support (rows : I→Finset (Fin n)) : Cell I → Finset (Fin (n+1))
  | none => {0}
  | some (false,i) => liftSupport (rows i)
  | some (true,i) => insert 0 (liftSupport (rows i))

@[simp] theorem zero_not_lift (s : Finset (Fin n)) : 0∉liftSupport s := by
  simp [liftSupport,Finset.mem_map,Fin.succ_ne_zero]

theorem lift_parity (s : Finset (Fin n)) (v : Fin (n+1)→Bool) :
    parity (liftSupport s) v=parity s (Fin.tail v) := by
  simp [parity,liftSupport,Finset.filter_map,Fin.tail,Function.comp_def]

theorem support_read (rows : I→Finset (Fin n)) (v : Fin (n+1)→Bool) (e : Cell I) :
    parity (support rows e) v=outcome (fun i=>parity (rows i) (Fin.tail v)) (v 0) e := by
  cases e with
  | none => exact ClauseWalsh.parity_singleton 0 v
  | some e =>
    rcases e with ⟨b,i⟩; cases b
    · exact lift_parity _ _
    · rw [support,ClauseWalsh.parity_insert _ _ (zero_not_lift _)]; simp [outcome,lift_parity]

theorem support_width (rows : I→Finset (Fin n)) (W : ℕ) (width : ∀i,(rows i).card≤W) (e : Cell I) :
    (support rows e).card≤W+1 := by
  cases e with
  | none => simp [support]
  | some e =>
    rcases e with ⟨b,i⟩
    cases b <;> simp [support,liftSupport] <;> have := width i <;> omega

theorem weight_sum [Fintype I] (c : I→ℤ) (M : ℕ) :
    (∑e,weight c M e)=1+3*(Fintype.card I:ℤ)*padding M+∑i,c i := by
  rw [cell_sum]
  simp only [guard,base,guarded,weight,guardCoefficient,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem sum_bound [Fintype I] (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ)) :
    (∑e,weight c M e) ≤ 1+4*(Fintype.card I:ℤ)*padding M := by
  have hi : (∑i,c i)≤(Fintype.card I:ℤ)*padding M := by
    have h := Finset.sum_le_sum (s:=(Finset.univ : Finset I))
      (fun i _=>(abs_le.mp (bound i)).2.trans (show (M:ℤ)≤padding M by unfold padding; omega))
    simpa using h
  rw [weight_sum]
  exact (add_le_add_left hi _).trans_eq (by ring)

def magnitude [Fintype I] (c : I→ℤ) (M : ℕ) (e : Cell I) := (weight c M e).toNat

theorem cast_magnitude [Fintype I] (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ)) (e : Cell I) :
    (magnitude c M e:ℤ)=weight c M e := Int.toNat_of_nonneg (weight_pos c M bound e).le

theorem magnitude_pos [Fintype I] (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ)) (e : Cell I) :
    0<magnitude c M e := by
  have a := weight_pos c M bound e
  rw [←cast_magnitude c M bound e] at a
  exact_mod_cast a

theorem total_magnitude [Fintype I] (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ)) :
    (∑e,magnitude c M e)≤1+4*Fintype.card I*(M+1) := by
  have h := sum_bound c M bound
  simp only [←cast_magnitude c M bound,padding] at h
  exact_mod_cast h

def repair [Fintype I] (c : I→ℤ) (M : ℕ) (q : I→Bool) (g : Bool) : ℕ :=
  ∑e,if outcome q g e then 0 else magnitude c M e

def publicOffset [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) :=
  offset+guardCoefficient I M-∑e,weight c M e

theorem repair_exact [Fintype I] (offset : ℤ) (c : I→ℤ) (M : ℕ) (bound : ∀i,|c i|≤(M:ℤ))
    (q : I→Bool) (g : Bool) : energy offset c M q g=publicOffset offset c M+2*(repair c M q g:ℤ) := by
  have each (e : Cell I) : weight c M e*sign (outcome q g e)=
      2*((if outcome q g e then 0 else magnitude c M e:ℕ):ℤ)-weight c M e := by
    cases h : outcome q g e <;> simp [h,sign,cast_magnitude c M bound]
    ring
  simp only [energy,each,publicOffset,repair,Nat.cast_sum,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

end PhysicalPnp.ParityGuard
