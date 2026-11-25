import PhysicalPnp.WiringCrossingDefect
import Mathlib.Data.Nat.Sqrt

/-! The square-annulus parity alternates on intervals of unbounded length.
A complementary duplicate inside each pair balances the two crossing
choices, while the original, unbounded word remains nonperiodic. -/
namespace PhysicalPnp.WiringCrossingDefect

def band (i : ℕ) := decide (i.sqrt%2=1)
def twist (i : ℕ) : Bool := band (i/2) ^^ decide (i%2=1)

@[simp] theorem twist_even (i : ℕ) : twist (2*i)=band i := by simp [twist]
@[simp] theorem twist_odd (i : ℕ) : twist (2*i+1)= !(band i) := by
  have half : (2*i+1)/2=i := by omega
  simp [twist,half]

theorem band_mismatch (B p : ℕ) (hp : 0<p) : ∃ i : ℕ, B ≤ i ∧ band i ≠ band (i+p) := by
  let q := B+p+1
  let i := q^2+(2*q+1-p)
  have enough : p≤2*q+1 := by dsimp [q]; omega
  have before : (2*q+1-p)≤q+q := by omega
  have jump : i+p=(q+1)^2 := by dsimp [i]; rw [Nat.add_assoc,Nat.sub_add_cancel enough]; ring
  have past : B≤q^2 := by exact le_trans (show B≤q by dsimp [q]; omega) (Nat.le_self_pow (by decide) _)
  refine ⟨i,by dsimp [i]; omega,?_⟩
  have hfirst : i.sqrt=q := Nat.sqrt_add_eq' q before
  have hnext : (i+p).sqrt=q+1 := by rw [jump,Nat.sqrt_eq']
  simp only [band,hfirst,hnext,ne_eq,decide_eq_decide]
  omega

/-- Every proposed period fails beyond every threshold. -/
theorem not_eventually_periodic (B p : ℕ) (hp : 0<p) :
    ∃ i : ℕ, B ≤ i ∧ twist i ≠ twist (i+p) := by
  by_contra! stable
  obtain ⟨i,hi,miss⟩ := band_mismatch B p hp
  have a := stable (2*i) (by omega)
  have b := stable (2*i+p) (by omega)
  have q : twist (2*i)=twist (2*(i+p)) := by rw [show 2*(i+p)=2*i+p+p by omega]; exact a.trans b
  exact miss (by simpa using q)

theorem many_twists (m : ℕ) (choice : Bool) :
    m/2 ≤ (Finset.univ.filter (fun c : Fin m=>twist c.val=choice)).card := by
  let pick (j : Fin (m/2)) : Fin m := ⟨if twist (2*j.val)=choice then 2*j.val else 2*j.val+1,by
    have := j.isLt; split <;> omega⟩
  have index (j : Fin (m/2)) : (pick j).val/2=j.val := by dsimp [pick]; split <;> omega
  have ok (j : Fin (m/2)) : twist (pick j).val=choice := by
    dsimp [pick]; split
    next h => exact h
    next h => rw [twist_even] at h; rw [twist_odd]; cases hb : band j.val <;> cases choice <;> simp_all
  calc
    m/2 = (Finset.univ : Finset (Fin (m/2))).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn pick (fun j _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok j⟩)
      (fun a _ b _ e=> Fin.ext (by rw [←index a,←index b,e]))

def side (j : ℕ) := 3*j+1
def cells (j : ℕ) := side j*side j
def down (j : ℕ) := WiringRectangular.stride (cells j) (side j)
def program (j : ℕ) (live : Bool) := copyMap (down j) (fun c=>twist c.val) live
def file (j : ℕ) (live : Bool) := SharingCircle.word (SharingCircle.rot (cells j*6)) (program j live)

theorem count_residue (j : ℕ) : cells j%3=1 := by simp [cells,side,Nat.mul_mod]
theorem file_iff (j : ℕ) (live : Bool) : HistoryCNF.BinarySAT (file j live) ↔ live=true :=
  raw (down j) _ (fun h=>by simpa [Nat.mod_eq_zero_of_dvd h] using count_residue j) live

theorem same_length (j : ℕ) : (file j false).length=(file j true).length := SharingCircle.same_length ..
theorem records (j : ℕ) (live : Bool) : LocalCNF.records (SharingCircle.coded (SharingCircle.rot (cells j*6)) (program j live))=
    39*(cells j*6) := SharingCircle.records ..
theorem size (j : ℕ) (live : Bool) : (file j live).length≤1+(2*((cells j*6)*4).size+3)*(39*(cells j*6)) :=
  SharingCircle.size ..

/-- The destination of lane zero alone reveals the crossing in its
numerical residue modulo three, in both members of the matched pair. -/
theorem reveal (p : SharingCircle.Order m) (mask : Fin m→Bool) (live : Bool) (c : Fin m) :
    decide ((copyMap p mask live (port c 0)).val%3=2)=mask c := by
  rw [copy_port]
  change decide (((table live (mask c) 0).val+6*(p c).val)%3=2)=mask c
  have eq (a k : ℕ) : (a+6*k)%3=a%3 := by omega
  rw [eq]
  cases live <;> cases mask c <;> decide

/-- A common raw port probe witnesses failure of every eventual period on
both verdicts, on every sufficiently large member of the growing family. -/
theorem port_period_fails (start period : ℕ) (positive : 0<period) :
    ∃ i : ℕ, start ≤ i ∧ ∃ J : ℕ, ∀ j ≥ J, ∃ h : i+period<cells j, ∀ b : Bool,
      decide ((program j b (port ⟨i,by omega⟩ 0)).val%3=2) ≠
      decide ((program j b (port ⟨i+period,h⟩ 0)).val%3=2) := by
  obtain ⟨i,early,bad⟩ := not_eventually_periodic start period positive
  refine ⟨i,early,i+period+1,?_⟩
  intro j hj
  have linear : j ≤ side j := by dsimp [side];omega
  have square : side j ≤ cells j := by
    change side j ≤ side j*side j
    exact Nat.le_mul_of_pos_right _ (by simp [side])
  have h : i+period<cells j := by omega
  refine ⟨h,?_⟩
  intro b
  simpa only [program,reveal] using bad

private theorem local_defects : ∀live s (d : Fin 3),
    3 ≤ ∑l : Lane,if (table live s l).val%3=(l.val+d.val)%3 then 0 else 1 := by decide

theorem displaced (p : SharingCircle.Order m) (mask : Fin m→Bool) (live : Bool) (d : Fin 3) :
    3*m ≤ (Finset.univ.filter (fun i : Fin (m*6) => (copyMap p mask live i).val%3 ≠ (i.val+d.val)%3)).card := by
  have localBound (c : Fin m) : 3≤ ∑l : Lane, if (copyMap p mask live (port c l)).val%3=((port c l).val+d.val)%3 then 0 else 1 := by
    simp_rw [copy_port]
    simp only [port,finProdFinEquiv_apply_val]
    have left (a k : ℕ) : (a+6*k)%3=a%3 := by omega
    have right (a k : ℕ) : (a+6*k+d.val)%3=(a+d.val)%3 := by omega
    simpa only [left,right] using local_defects live (mask c) d
  have total := Finset.sum_le_sum (fun c (_ : c∈(Finset.univ : Finset (Fin m)))=>localBound c)
  let f (i : Fin (m*6)) : ℕ := if (copyMap p mask live i).val%3=(i.val+d.val)%3 then 0 else 1
  change (∑_ : Fin m,3) ≤ ∑c : Fin m,∑l : Lane,f (finProdFinEquiv (c,l)) at total
  have eq : (∑c : Fin m,∑l : Lane,f (finProdFinEquiv (c,l)))=∑i,f i := by
    rw [←Equiv.sum_comp finProdFinEquiv f,Fintype.sum_prod_type]
  rw [eq] at total
  simpa [f,Nat.mul_comm,Finset.card_filter,ite_not] using total

private theorem residue_fails : ∀live s (d : Fin 3),∃l : Lane,
    (decide (l.val%3=d.val)).toNat + (decide ((SharingCircle.rot 6 l).val%3=d.val)).toNat +
      (decide ((table live s l).val%3=d.val)).toNat ≠ 1 := by decide

theorem no_single_residue (p : SharingCircle.Order m) (mask : Fin m→Bool) (live : Bool) (pos : 0<m) (d : Fin 3) :
    ¬SharingCircle.Reduced (SharingCircle.rot (m*6)) (copyMap p mask live)
      (fun i=>decide (i.val%3=d.val)) := by
  intro ok
  let c : Fin m := ⟨0,pos⟩
  obtain ⟨l,bad⟩ := residue_fails live (mask c) d
  have eq (i : Fin (m*6)) : i.val%3=(lane i).val%3 := by change _=i.val%6%3; omega
  have atRow := ok (port c l)
  simp only [eq,lane_rot,copy_port,lane_port] at atRow
  exact bad atRow

end PhysicalPnp.WiringCrossingDefect
