import PhysicalPnp.WiringCrossingDefectFamily

/-! A second six-lane wiring stays affinely feasible in every field on the
negative input. A weighted sum of exactly the same equations contradicts
their feasibility over the nine-element residue ring. -/
namespace PhysicalPnp.WiringNinePhase

open SharingCircle (Order Reduced rot)
open WiringCrossingDefect (Lane port block lane lane_port lane_rot lane_prev port_parts)

private def base : Order 6 where
  toFun := ![0,1,2,5,3,4]
  invFun := ![0,1,2,4,5,3]
  left_inv := by decide
  right_inv := by decide

def table (live crossed : Bool) : Order 6 :=
  (if crossed then Equiv.swap 0 3 else Equiv.refl _).trans
    ((if live then Equiv.swap 1 5 else Equiv.refl _).trans base)

def wires (down : Order m) (mask : Fin m → Bool) (live : Bool) : Order (m*6) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongrRight (fun c => table live (mask c))).trans
    ((down.prodCongr (Equiv.refl Lane)).trans finProdFinEquiv))

@[simp] theorem wire_at (down : Order m) (mask : Fin m → Bool) (b : Bool) (c : Fin m) (l : Lane) :
    wires down mask b (port c l) = port (down c) (table b (mask c) l) := by simp [wires,port]

theorem lane_wire (down : Order m) (mask : Fin m → Bool) (b : Bool) (i : Fin (m*6)) :
    lane (wires down mask b i) = table b (mask (block i)) (lane i) := by
  conv_lhs => rw [←port_parts i,wire_at,lane_port]

def Affine (R : Type*) [Add R] [One R] (e σ : Order n) (x : Fin n → R) : Prop :=
  ∀ i, x i+x (e i)+x (σ i)=1

def selected (l : Lane) := decide (l=1 ∨ l=3)
def digit : Lane → ℕ := ![0,1,2,0,1,0]
def weight : Lane → ZMod 9 := ![1,4,7,1,1,7]

private theorem positive_rows : ∀ s l, (selected l).toNat+(selected (rot 6 l)).toNat+
    (selected (table true s l)).toNat=1 := by decide

private theorem field_rows : ∀ s l, let t := digit l+digit (rot 6 l)+digit (table false s l)
    t=1 ∨ t=4 := by decide

private theorem balanced : ∀ s l, weight l+weight ((rot 6).symm l)+weight ((table false s).symm l)=0 := by decide

private theorem total : ∑ l, weight l = 3 := by decide

theorem positive (down : Order m) (mask : Fin m → Bool) :
    Reduced (rot _) (wires down mask true) (selected ∘ lane) := by
  intro i
  simpa only [Function.comp_apply,lane_rot,lane_wire] using positive_rows (mask (block i)) (lane i)

/-- For characteristic three the displayed non-Boolean lane values give a
solution on every switched cell. In every other field one third works. -/
theorem every_field (K : Type*) [Field K] (down : Order m) (mask : Fin m → Bool) :
    ∃ x, Affine K (rot _) (wires down mask false) x := by
  by_cases three : (3:K)=0
  · refine ⟨fun i => (digit (lane i) : K),fun i => ?_⟩
    change (digit (lane i) : K) + (digit (lane (rot _ i)) : K) +
      (digit (lane (wires down mask false i)) : K) = 1
    rw [lane_rot,lane_wire,←Nat.cast_add,←Nat.cast_add]
    rcases field_rows (mask (block i)) (lane i) with one | four
    · simp only [one,Nat.cast_one]
    · rw [four,show ((4:ℕ):K)=(3:K)+1 by norm_num,three,zero_add]
  · refine ⟨fun _ => (3:K)⁻¹, fun _ => ?_⟩
    calc (3:K)⁻¹+3⁻¹+3⁻¹ = 3*3⁻¹ := by ring
         _ = 1 := mul_inv_cancel₀ three

private theorem inverse_balance (down : Order m) (mask : Fin m → Bool) (i : Fin (m*6)) :
    weight (lane i)+weight (lane ((rot _).symm i))+weight (lane ((wires down mask false).symm i))=0 := by
  let j := (wires down mask false).symm i
  have dest : lane i = table false (mask (block j)) (lane j) := by simpa [j] using lane_wire down mask false j
  have inverse : (table false (mask (block j))).symm (lane i)=lane j := by rw [dest,Equiv.symm_apply_apply]
  simpa only [lane_prev,inverse,j] using balanced (mask (block j)) (lane i)

theorem sum_weights (m : ℕ) : ∑ i : Fin (m*6), weight (lane i)=3*(m:ZMod 9) := by
  rw [←finProdFinEquiv.sum_comp (fun i : Fin (m*6) => weight (lane i)),Fintype.sum_prod_type]
  simp only [show ∀ c : Fin m, ∀ l : Lane, lane (finProdFinEquiv (c,l))=l from lane_port,total]
  simp [mul_comm]

/-- For any choice of residues at the stations, the weighted sum of the
left sides vanishes. This also certifies the response on a diagnostic input. -/
theorem sum_left (down : Order m) (mask : Fin m → Bool) (x : Fin (m*6) → ZMod 9) :
    ∑ i, weight (lane i)*(x i+x (rot _ i)+x (wires down mask false i))=0 := by
  let w (i : Fin (m*6)) := weight (lane i)
  have moved (h : Order (m*6)) : ∑ i, w i*x (h i) = ∑ i, w (h.symm i)*x i := by
    simpa using Equiv.sum_comp h (fun i => w (h.symm i)*x i)
  have cancels (i : Fin (m*6)) : w i+w ((rot _).symm i)+w ((wires down mask false).symm i)=0 :=
    inverse_balance down mask i
  change ∑ i, w i*(x i+x (rot _ i)+x (wires down mask false i))=0
  calc _ = (∑i,w i*x i)+(∑i,w ((rot _).symm i)*x i)+(∑i,w ((wires down mask false).symm i)*x i) := by
              simp only [mul_add,Finset.sum_add_distrib,moved]
       _ = ∑i,(w i+w ((rot _).symm i)+w ((wires down mask false).symm i))*x i := by
              simp only [add_mul,Finset.sum_add_distrib]
       _ = 0 := by simp [cancels]

theorem no_nine (down : Order m) (mask : Fin m → Bool) (outside : ¬3∣m) :
    ¬ ∃ x, Affine (ZMod 9) (rot _) (wires down mask false) x := by
  rintro ⟨x,ok⟩
  have rows (i) : x i+x (rot _ i)+x (wires down mask false i)=1 := ok i
  have contradiction := sum_left down mask x
  simp only [rows,mul_one,sum_weights] at contradiction
  have vanishes : ((3*m : ℕ) : ZMod 9)=0 := by simpa using contradiction
  have div := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp vanishes
  omega

theorem raw (down : Order m) (mask : Fin m → Bool) (outside : ¬3∣m) (b : Bool) :
    HistoryCNF.BinarySAT (SharingCircle.word (rot _) (wires down mask b)) ↔ b=true := by
  rw [SharingCircle.word_iff]
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨_,positive down mask⟩⟩
  | false =>
    constructor
    · rintro ⟨x,ok⟩
      apply False.elim
      apply no_nine down mask outside
      exact ⟨fun i => ((x i).toNat : ZMod 9),fun i => by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z:ZMod 9)) (ok i)⟩
    · simp

end PhysicalPnp.WiringNinePhase
