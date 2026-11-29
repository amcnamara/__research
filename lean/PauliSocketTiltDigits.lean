import PauliSocketTiltGeometry

/-! Exact digitwise comparison of the compact tilt polynomials. -/
namespace PauliSocket
open PauliBank

def lowNumber (t r s w : Int) : Int :=
  let m := r+s+w
  10^9*(rawInt (m+(r+s)) (m-(r+s)) (m+t*r) (m-t*r) +
         rawInt (m-(r+s)) (m+(r+s)) (m-t*r) (m+t*r))

def highNumber (r s w : Int) : Int :=
  let m := r+s+w
  2*(originNum:Int)*10^9*m^30 + 2^120*23234901*((r+s)^2+r^2)*m^28

theorem low_value (t r s w : Int) :
    Triangle.eval r s w (lowerPoly t) = (lowNumber t r s w:ℝ) := by
  rw [eval_lower]
  simp only [lowNumber,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,cast_rawInt]

theorem high_value (r s w : Int) :
    Triangle.eval r s w upperPoly = (highNumber r s w:ℝ) := by
  rw [eval_upper]
  simp only [highNumber,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]

private theorem encoded (p : Triangle 30) (hp : p.positive=true) (h : Int → Int → Int → Int)
    (ev : ∀ r s w : Int, Triangle.eval r s w p=(h r s w:ℝ)) (b : Nat) :
    Triangle.pack b 31 p=(h (b^31:Nat) b 1).toNat := by
  have a := Triangle.eval_pack b 31 p hp
  have e := ev (b^31:Nat) b 1
  push_cast at e
  have hk : (Triangle.pack b 31 p:Int)=h (b^31:Nat) b 1 := by exact_mod_cast a.symm.trans e
  omega

def radix : Nat := 2^256

set_option maxRecDepth 16384 in
theorem upper_small : Triangle.mass upperPoly < radix := by
  have h := encoded _ upper_pos _ high_value 1
  simp only [Triangle.pack_one,one_pow,Nat.cast_one] at h
  rw [h]
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower_small (t : Int) (ht : t=1 ∨ t= -1) : Triangle.mass (lowerPoly t)<radix := by
  have h := encoded _ (lower_pos t ht) _ (low_value t) 1
  simp only [Triangle.pack_one,one_pow,Nat.cast_one] at h
  rw [h]
  rcases ht with rfl|rfl <;> decide

def compares (t : Int) : Bool :=
  Triangle.digitCheck radix 31 30 (lowNumber t (radix^31:Nat) radix 1).toNat
    (highNumber (radix^31:Nat) radix 1).toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low_opposite : compares (-1)=true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low_same : compares 1=true := by decide

theorem cone (t : Int) (ht : t=1 ∨ t= -1) (r s w : ℝ) (hr : 0≤r) (hs : 0≤s) (hw : 0≤w) :
    Triangle.eval r s w (lowerPoly t) ≤ Triangle.eval r s w upperPoly := by
  have checked : Triangle.digitCheck radix 31 30 (Triangle.pack radix 31 (lowerPoly t))
      (Triangle.pack radix 31 upperPoly) = true := by
    rw [encoded _ (lower_pos t ht) _ (low_value t),encoded _ upper_pos _ high_value]
    rcases ht with rfl|rfl
    · exact low_same
    · exact low_opposite
  exact Triangle.compare_digits (by decide : 30+1≤31) _ _ (lower_pos t ht) upper_pos
    (lower_small t ht) upper_small checked hr hs hw

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem origin_count : rawInt 1 1 1 1=(originNum:Int) := by decide

#print axioms PauliSocket.cone
end PauliSocket
