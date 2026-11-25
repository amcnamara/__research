import PhysicalPnp.SharingCircle

/-! At a circumference divisible by three the last three copy addresses
can be cycled while preserving every site's distinct use count. Two
resulting windows contradict the period forced by the unchanged arc. -/

namespace PhysicalPnp.SharingCircle

def seam (m : ℕ) : Order (m+3) :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin m)).sumCongr (rot 3)).trans finSumFinEquiv)

def twisted (m : ℕ) : Order (m+3) := (seam m).trans (straight (m+3))

private theorem seam_head (i : Fin m) : seam m (Fin.castAdd 3 i)=Fin.castAdd 3 i := by
  change seam m (finSumFinEquiv (Sum.inl i))=_
  simp [seam]

private theorem seam_tail (i : Fin 3) : seam m (Fin.natAdd m i)=Fin.natAdd m (rot 3 i) := by
  change seam m (finSumFinEquiv (Sum.inr i))=_
  simp [seam]

private def atPos (x : Fin (m+3)→Bool) (t : ℕ) : ℕ :=
  if h:t<m+3 then (x ⟨t,h⟩).toNat else 0

private theorem inside (a : Fin (m+3)→Bool) (ok : Reduced (rot (m+3)) (twisted m) a) (t : ℕ) (ht : t<m) :
    atPos a t + atPos a (t+1) + atPos a (t+2)=1 := by
  let i : Fin m:=⟨t,ht⟩
  have eq:=ok (Fin.castAdd 3 i)
  have s₀ : rot (m+3) (Fin.castAdd 3 i)=⟨t+1,by omega⟩:=finRotate_of_lt (by dsimp [i]; omega)
  have s₁ : rot (m+3) ⟨t+1,by omega⟩=⟨t+2,by omega⟩:=finRotate_of_lt (by omega)
  change (a (Fin.castAdd 3 i)).toNat+(a (rot (m+3) (Fin.castAdd 3 i))).toNat+
    (a (rot (m+3) (rot (m+3) (seam m (Fin.castAdd 3 i))))).toNat=1 at eq
  rw [seam_head,s₀,s₁] at eq
  simpa [atPos,show t<m+3 by omega,show t+1<m+3 by omega,show t+2<m+3 by omega,i] using eq

private theorem periodic_arc (a : Fin (m+3)→Bool) (ok : Reduced (rot (m+3)) (twisted m) a) (t : ℕ)
    (hu : t≤m+1) : atPos a t=atPos a (t%3) := by
  induction t using Nat.strong_induction_on with
  | h t ih=>
    by_cases short:t<3
    · rw [Nat.mod_eq_of_lt short]
    have h₁:=inside a ok (t-3) (by omega)
    have h₂:=inside a ok (t-3+1) (by omega)
    have earlier:=ih (t-3) (by omega) (by omega)
    rw [show t-3+1+1=t-3+2 by omega,show t-3+1+2=t by omega] at h₂
    rw [show (t-3)%3=t%3 by omega] at earlier
    omega

theorem twist_impossible (r : ℕ) (a : Fin (3*r+3)→Bool) :
    ¬Reduced (rot (3*r+3)) (twisted (3*r)) a := by
  let m:=3*r
  change ¬Reduced (rot (m+3)) (twisted m) a
  intro ok
  let u (j : Fin 3) := Fin.natAdd m j
  have u0 : rot (m+3) (u 0)=u 1 := finRotate_of_lt (by dsimp [u]; omega)
  have u1 : rot (m+3) (u 1)=u 2 := finRotate_of_lt (by dsimp [u]; omega)
  have u2 : rot (m+3) (u 2)=0:=finRotate_last
  have c0 : seam m (u 0)=u 1:=(seam_tail (m:=m) 0)
  have c1 : seam m (u 1)=u 2:=(seam_tail (m:=m) 1)
  have first:=ok (u 0)
  have second:=ok (u 1)
  change (a (u 0)).toNat+(a (rot (m+3) (u 0))).toNat+(a (rot (m+3) (rot (m+3) (seam m (u 0))))).toNat=1 at first
  change (a (u 1)).toNat+(a (rot (m+3) (u 1))).toNat+(a (rot (m+3) (rot (m+3) (seam m (u 1))))).toNat=1 at second
  rw [c0,u0,u1,u2] at first
  rw [c1,u1,u2,rot,finRotate_apply_zero] at second
  have p₀:=periodic_arc a ok m (by omega)
  have p₁:=periodic_arc a ok (m+1) (by omega)
  have mod0 : m%3=0:=by dsimp [m]; omega
  have mod1 : (m+1)%3=1:=by dsimp [m]; omega
  rw [mod0] at p₀
  rw [mod1] at p₁
  have a0 : (a (u 0)).toNat=(a 0).toNat := by simpa [atPos,u,m] using p₀
  have a1 : (a (u 1)).toNat=(a 1).toNat := by simpa [atPos,u,m] using p₁
  omega

def matched (r : ℕ) (yes : Bool) : Word :=
  word (rot (3*r+3)) (if yes then straight (3*r+3) else twisted (3*r))

theorem matched_iff (r : ℕ) (yes : Bool) : HistoryCNF.BinarySAT (matched r yes) ↔ yes=true := by
  cases yes with
  | false=>simp [matched,word_iff,twist_impossible]
  | true=>simp [matched,circle_iff]

end PhysicalPnp.SharingCircle
