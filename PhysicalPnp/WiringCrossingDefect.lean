import PhysicalPnp.WiringRectangularBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin

/-! Six data lanes per coarse cell. A local crossing exchanges the two
copy destinations at source lanes 0 and 2. The same certificate applies
even when every cell independently chooses its crossing. -/
namespace PhysicalPnp.WiringCrossingDefect
open SharingCircle (Order Reduced rot)

abbrev Lane := Fin 6

def port (c : Fin m) (l : Lane) : Fin (m*6) := finProdFinEquiv (c,l)
def block (i : Fin (m*6)) : Fin m := (finProdFinEquiv.symm i).1
def lane (i : Fin (m*6)) : Lane := (finProdFinEquiv.symm i).2

@[simp] theorem block_port (c : Fin m) (l : Lane) : block (port c l)=c := by simp [block,port]
@[simp] theorem lane_port (c : Fin m) (l : Lane) : lane (port c l)=l := by simp [lane,port]
@[simp] theorem port_parts (i : Fin (m*6)) : port (block i) (lane i)=i := finProdFinEquiv.apply_symm_apply i

def uncrossed : Order 6 where
  toFun := ![1,2,5,0,4,3]
  invFun := ![3,0,1,5,4,2]
  left_inv := by decide
  right_inv := by decide

def table (live crossed : Bool) : Order 6 :=
  (if crossed then Equiv.swap 0 2 else Equiv.refl _).trans
    ((if live then Equiv.swap 1 4 else Equiv.refl _).trans uncrossed)

def copyMap (down : Order m) (mask : Fin m→Bool) (live : Bool) : Order (m*6) := finProdFinEquiv.symm.trans
  ((Equiv.prodCongrRight (fun c=>table live (mask c))).trans ((down.prodCongr (Equiv.refl Lane)).trans finProdFinEquiv))

@[simp] theorem copy_port (down : Order m) (mask : Fin m→Bool) (live : Bool) (c : Fin m) (l : Lane) :
    copyMap down mask live (port c l)=port (down c) (table live (mask c) l) := by
  simp [port,copyMap]

theorem lane_copy (down : Order m) (mask : Fin m→Bool) (live : Bool) (i : Fin (m*6)) :
    lane (copyMap down mask live i)=table live (mask (block i)) (lane i) := by
  conv_lhs => rw [←port_parts i,copy_port,lane_port]

theorem lane_rot (i : Fin (m*6)) : lane (rot (m*6) i)=rot 6 (lane i) := by
  have step (k : ℕ) (v : Fin k) : (rot k v).val=(v.val+1)%k := by
    simpa [WiringRectangular.stride] using WiringRectangular.stride_val k 1 v
  apply Fin.ext
  change (rot (m*6) i).val%6=(rot 6 (lane i)).val
  rw [step,step,Nat.mod_mod_of_dvd _ (dvd_mul_left 6 m)]
  change (i.val+1)%6=(i.val%6+1)%6
  omega

theorem lane_prev (i : Fin (m*6)) : lane ((rot (m*6)).symm i)=(rot 6).symm (lane i) := by
  apply (rot 6).injective
  rw [←lane_rot,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def selected (l : Lane) : Bool := decide (l=0 ∨ l=2)
def charge : Lane→ZMod 3 := ![0,0,0,1,1,2]

theorem local_model : ∀s i,(selected i).toNat+(selected (rot 6 i)).toNat+(selected (table true s i)).toNat=1 := by decide
theorem local_balance : ∀s j,charge j+charge ((rot 6).symm j)+charge ((table false s).symm j)=0 := by decide
theorem local_sum : ∑l : Lane,charge l=1 := by decide

theorem positive (down : Order m) (mask : Fin m→Bool) :
    Reduced (rot (m*6)) (copyMap down mask true) (selected ∘ lane) := by
  intro i
  simp only [Function.comp_apply,lane_rot,lane_copy]
  apply local_model

private theorem inverse_charge (down : Order m) (mask : Fin m→Bool) (i : Fin (m*6)) :
    charge (lane i)+charge (lane ((rot (m*6)).symm i))+charge (lane ((copyMap down mask false).symm i))=0 := by
  let u := (copyMap down mask false).symm i
  have here : lane i=table false (mask (block u)) (lane u) := by
    simpa [u] using lane_copy down mask false u
  have undo : (table false (mask (block u))).symm (lane i)=lane u := by
    rw [here,Equiv.symm_apply_apply]
  simpa only [lane_prev,undo,u] using local_balance (mask (block u)) (lane i)

private theorem total_charge (m : ℕ) : ∑i : Fin (m*6),charge (lane i)=(m : ZMod 3) := by
  rw [←finProdFinEquiv.sum_comp (fun i : Fin (m*6)=>charge (lane i)),Fintype.sum_prod_type]
  simp only [show ∀c : Fin m,∀l : Lane,lane (finProdFinEquiv (c,l))=l from lane_port,local_sum]
  simp

/-- Weighted sum of the actual row equations. Every data coefficient
cancels in the field, independently of the local crossing choices. -/
theorem divisor (down : Order m) (mask : Fin m→Bool) (x : Fin (m*6)→Bool)
    (ok : Reduced (rot (m*6)) (copyMap down mask false) x) : 3∣m := by
  let e := rot (m*6)
  let p := copyMap down mask false
  let w (i : Fin (m*6)) := charge (lane i)
  let a (i : Fin (m*6)) : ZMod 3 := (x i).toNat
  have linear (i : Fin (m*6)) : a i+a (e i)+a (p i)=1 := by
    simpa [a,e,p] using congrArg (fun v : ℕ=>(v:ZMod 3)) (ok i)
  have shifted (h : Order (m*6)) : (∑i,w i*a (h i))=∑i,w (h.symm i)*a i := by
    simpa using Equiv.sum_comp h (fun i=>w (h.symm i)*a i)
  have cancel (i : Fin (m*6)) : (w i+w (e.symm i)+w (p.symm i))*a i=0 := by
    rw [show w i+w (e.symm i)+w (p.symm i)=0 from inverse_charge down mask i,zero_mul]
  have vanish : (m : ZMod 3)=0 := calc
    (m : ZMod 3) = ∑i,w i := (total_charge m).symm
    _ = ∑i,w i*(a i+a (e i)+a (p i)) := Finset.sum_congr rfl (fun i _=>by rw [linear i,mul_one])
    _ = (∑i,w i*a i)+(∑i,w (e.symm i)*a i)+(∑i,w (p.symm i)*a i) := by
      simp only [mul_add,Finset.sum_add_distrib,shifted]
    _ = ∑i,(w i+w (e.symm i)+w (p.symm i))*a i := by simp only [add_mul,Finset.sum_add_distrib]
    _ = 0 := by simp only [cancel,Finset.sum_const_zero]
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp vanish

theorem raw (down : Order m) (mask : Fin m→Bool) (nonzero : ¬3∣m) (b : Bool) :
    HistoryCNF.BinarySAT (SharingCircle.word (rot (m*6)) (copyMap down mask b)) ↔ b=true := by
  rw [SharingCircle.word_iff]
  cases b
  · exact ⟨fun ⟨x,h⟩=>(nonzero (divisor down mask x h)).elim,by simp⟩
  · exact ⟨fun _=>rfl,fun _=>⟨_,positive down mask⟩⟩

end PhysicalPnp.WiringCrossingDefect
