import PhysicalPnp.WiringResidueConnected

/-! Leaving k-h copies unobserved extracts an exact factor 5^(k-h) in
integer readings of the positive file. A single marked site in each of
the h observed copies attains that divisibility on the connected board. -/
namespace PhysicalPnp.WiringResidue

def weighted {R : Type} [CommSemiring R] (W : Wiring (Fin k×Fin d))
    (S : Finset (Fin k)) (f : (S→Bits (Fin d))→R) : R :=
  ∑ x : Model W,f (fun i j=>x.val (i.val,j))

theorem weighted_factor {R : Type} [CommSemiring R] (W : Wiring (Fin k×Fin d)) (b : Bool)
    (E : (Fin k→Model (base b)) ≃ Model W) (atSite : Fin k→Model (base b)→Bits (Fin d))
    (pointwise : ∀x i j,(E x).val (i,j)=atSite i (x i) j)
    (S : Finset (Fin k)) (f : (S→Bits (Fin d))→R) :
    weighted W S f=
      (∑ y : S→Model (base b), f (fun i=>atSite i.val (y i)))*
        (if b then 5 else 0 : R)^(k-S.card) := by
  let A:=Model (base b)
  let T:={i : Fin k // i∉S}
  let divide:=Equiv.piEquivPiSubtypeProd (fun i:Fin k=>i∈S) (fun _=>A)
  let g (y:S→A):=f (fun i=>atSite i.val (y i))
  have separated : weighted W S f=∑ y : (S→A)×(T→A),g y.1 := by
    rw [weighted,←E.sum_comp]
    simp_rw [pointwise]
    exact divide.sum_comp (fun y=>g y.1)
  have num : Fintype.card T=k-S.card:=by
    change Fintype.card {i : Fin k // i∉S}=_
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  have c : (Fintype.card A:R)=if b then 5 else 0:=by
    change (models (base b):R)=_
    rw [local_count]
    cases b <;> simp
  rw [separated,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,num,Nat.cast_pow,c,←Finset.mul_sum]
  exact mul_comm ..

theorem joined_divisible (S : Finset (Fin k)) (f : (S→Bits (Fin 13))→ℤ) :
    (5:ℤ)^(k-S.card) ∣ weighted (Connected.wiring k true) S f := by
  rw [weighted_factor _ true (Connected.settingEquiv k true) (fun _ a=>Connected.liftBit a.val) (fun _ _ _=>rfl)]
  exact dvd_mul_left ..

def pinned (S : Finset (Fin k)) (w : S→Bits (Fin 13)) : ℕ :=
  ∏ i:S,if w i (Connected.old 4) then 1 else 0

theorem joined_pins (S : Finset (Fin k)) :
    weighted (Connected.wiring k true) S (pinned S) = 5^(k-S.card) := by
  rw [weighted_factor _ true (Connected.settingEquiv k true) (fun _ a=>Connected.liftBit a.val) (fun _ _ _=>rfl)]
  simp only [pinned,Connected.old_lift,if_true]
  rw [←Fintype.prod_sum (fun (_:S) (a:Model (base true))=>if a.val 4 then (1:ℕ) else 0)]
  have one_ : (∑u : Model (base true),if u.val 4 then 1 else 0 : ℕ)=1 := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact (Fintype.card_subtype _).symm.trans one_marked
  simp [one_]

theorem joined_no (k : ℕ) (pos : 0<k) (S : Finset (Fin k)) (f : (S→Bits (Fin 13))→ℕ) :
    weighted (Connected.wiring k false) S f=0 := by
  have zero : models (Connected.wiring k false)=0:=by simpa [pos.ne'] using Connected.count k false
  have empty : IsEmpty (Model (Connected.wiring k false)) := Fintype.card_eq_zero_iff.mp zero
  exact Finset.sum_of_isEmpty ..

/-- A modulus of up to k−h base-five digits erases every integer reading
of h observed blocks. The ordinary marks show the next digit is sufficient. -/
theorem joined_silent (S : Finset (Fin k)) (f : (S→Bits (Fin 13))→ℤ) (r : ℕ)
    (short : r≤k-S.card) : weighted (Connected.wiring k true) S f % (5:ℤ)^r=0 :=
  Int.emod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow _ short) (joined_divisible S f))

theorem pin_modulus_exact (S : Finset (Fin k)) (r : ℕ) :
    weighted (Connected.wiring k true) S (pinned S) % 5^r=0 ↔ r≤k-S.card := by
  rw [joined_pins,←Nat.dvd_iff_mod_eq_zero,Nat.pow_dvd_pow_iff_le_right (by decide : 1<(5:ℕ))]

end PhysicalPnp.WiringResidue
