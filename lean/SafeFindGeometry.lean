import SafeFindPlates
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! Reindex each column as two sites in one cyclic strip. Long edges
step by k+1 and short edges by k before the exchange in Raw.couple. -/
namespace SafeFind.Raw
open Print

def axis (k i : ℕ) (upper : Bool) : ℕ :=
  1+(k+1)*i+(if upper then k else 0)

def numbered (n k : ℕ) (p : Fin n × Bool) : Fin (2*n) :=
  ⟨axis k p.1.val p.2 % (2*n), Nat.mod_lt _ (by have := p.1.isLt; omega)⟩

variable {n k i j : ℕ}

theorem lane (odd : k%2=1) (i : ℕ) (x : Bool) :
    axis k i x % 2=if x then 0 else 1 := by
  have e : (k+1)%2=0 := by omega
  cases x <;> simp [axis,Nat.add_mod,Nat.mul_mod,e,odd]

theorem one_order (odd : k%2=1)
    (cycle : (k+1)*k ≡ 2*k [MOD 2*n]) :
    Function.Bijective (numbered n k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Nat.mul_comm]⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : axis k i.val x ≡ axis k j.val y [MOD 2*n] := congrArg Fin.val h
  have separate := e.of_dvd (dvd_mul_right 2 n)
  unfold Nat.ModEq at separate
  rw [lane odd,lane odd] at separate
  have eq : x=y := by cases x <;> cases y <;> simp_all
  subst y
  have step : (k+1)*i.val ≡ (k+1)*j.val [MOD 2*n] :=
    Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.add_right_cancel' (if x then k else 0) e)
  have two (u : ℕ) : k*((k+1)*u) ≡ 2*k*u [MOD 2*n] := by
    rw [← Nat.mul_assoc,Nat.mul_comm k (k+1)]
    exact cycle.mul_right u
  have dup := (two i).symm.trans ((step.mul_left k).trans (two j))
  have twice := step.mul_left 2
  simp only [← Nat.mul_assoc,Nat.mul_add,Nat.add_mul,Nat.mul_one] at twice
  have same : i.val ≡ j.val [MOD n] :=
    Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (dup.add_left_cancel twice)
  unfold Nat.ModEq at same
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at same
  rw [Fin.ext same]

theorem axes (b m : ℕ) :
    let k := spacing b m
    let n := 3*k*m
    k%2=1 ∧ (k+1)*k ≡ 2*k [MOD 2*n] := by
  let d := Strip.quot (18*b+9+(6*m-1)) (6*m)
  let k := 1+6*m*d
  change k%2=1 ∧ (k+1)*k ≡ 2*k [MOD 2*(3*k*m)]
  have extra : 6*m*d = 2*(3*m*d) := by ring
  constructor
  · dsimp [k]; rw [extra]; omega
  · have plus : (k+1)*k = 2*k+2*(3*k*m)*d := by dsimp [k]; ring
    unfold Nat.ModEq
    rw [plus,Nat.add_mul_mod_self_left]

theorem numbered_all (b m : ℕ) :
    Function.Bijective (numbered (3*spacing b m*m) (spacing b m)) :=
  one_order (axes b m).1 (axes b m).2

theorem slide (odd : k%2=1) (h : j≤n) (i : ℕ) (b : Bool) :
    axis k (back n j i) b + (k+1)*j ≡ axis k i b [MOD 2*n] := by
  have le : (k+1)*(back n j i+j) ≡ (k+1)*i [MOD 2*n] := by
    unfold back
    split
    · rename_i hi
      have eve : 2 ∣ k+1 := ⟨(k+1)/2,by omega⟩
      have extra := Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul eve (dvd_refl n))
      rw [show n-j+i+j=n+i by omega, Nat.mul_add]
      simpa using extra.add_right ((k+1)*i)
    · rw [Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_add] at le
  unfold axis
  rw [show 1+(k+1)*back n j i+(if b then k else 0)+(k+1)*j =
      1+((k+1)*back n j i+(k+1)*j)+(if b then k else 0) by omega]
  exact (le.add_left 1).add_right _

theorem neighbours (b m : ℕ) (hm : 0<m) (i : ℕ) :
    let k := spacing b m
    let n := 3*k*m
    (∀ x, axis k (back n 1 i) x + (k+1) ≡ axis k i x [MOD 2*n]) ∧
    axis k i false + k ≡ axis k i true [MOD 2*n] ∧
    axis k (back n k i) true + k ≡ axis k i false [MOD 2*n] := by
  let k := spacing b m
  let n := 3*k*m
  have range : 1≤k := by have := (spacing_ok b m hm).1; unfold k; omega
  have width : k≤n := le_trans (by omega : k≤3*k) (Nat.le_mul_of_pos_right _ hm)
  have odd := (axes b m).1
  refine ⟨fun x => ?_,?_,?_⟩
  · simpa using slide odd (le_trans range width) i x
  · simp [axis]; exact Nat.ModEq.refl _
  · have h := slide odd width i false
    have q := ((axes b m).2.symm.add_left (axis k (back n k i) false)).trans h
    rw [show axis k (back n k i) false + 2*k = axis k (back n k i) true + k by
      simp [axis]; omega] at q
    exact q

#print axioms numbered_all
#print axioms neighbours
end SafeFind.Raw
