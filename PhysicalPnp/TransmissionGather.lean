import PhysicalPnp.Transmission
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Gather an explicit binary input across all cuts of a line at once. A
wire can deliver one bit to its right neighbor per tick. An observer at
the right end can keep the sequence of arrivals and compute locally. -/
namespace PhysicalPnp.Transmission.Gather

/-- At tick zero, sites 0 through n−1 hold the ordered input. A step
copies the preceding site's signal. The left boundary stays silent. -/
def signal (x : Word n) : ℕ → ℕ → Option Bool
  | 0,j => if h : j<n then some (x ⟨j,h⟩) else none
  | _+1,0 => none
  | t+1,j+1 => signal x t j

theorem arrival (x : Word n) (t j : ℕ) :
    signal x t j = if h : t ≤ j ∧ j-t < n then some (x ⟨j-t,h.2⟩) else none := by
  induction t generalizing j with
  | zero => simp [signal]
  | succ t ih =>
    cases j with
    | zero => simp [signal]
    | succ j => simpa [signal,Nat.succ_le_succ_iff] using ih j

/-- Record at the receiver the bit for each original site. It arrives
at time n−i, so every recorded tick lies between one and n. -/
def received (x : Word n) (i : Fin n) := (signal x (n-i.val) n).getD false

theorem arrival_time (i : Fin n) : 0 < n-i.val ∧ n-i.val ≤ n := by have := i.isLt; omega

theorem received_eq (x : Word n) : received x = x := by
  funext i
  have hi := i.isLt
  have idx : n-(n-i.val) = i.val := by omega
  simp [received,arrival,idx,hi]

/-- With the endpoint charged only for its incoming communication,
the same stream serves any subsequent decision or witness computation. -/
theorem computes (f : Word n → α) (x : Word n) : f (received x) = f x := by rw [received_eq]

/-- Active outgoing messages from site j on the n ticks before the
last bit arrives at the receiver. The schedule is independent of x. -/
def traffic (x : Word n) (j : Fin n) :=
  ((Finset.range n).filter (fun t => (signal x t j.val).isSome)).card

theorem each_cut (x : Word n) (j : Fin n) : traffic x j = j.val+1 := by
  have eq : (Finset.range n).filter (fun t => (signal x t j.val).isSome) = Finset.range (j.val+1) := by
    ext t
    have hi := j.isLt
    have within : j.val-t < n := by omega
    by_cases h : t≤j <;> simp [arrival,h,within] <;> omega
  rw [traffic,eq,Finset.card_range]

theorem cut_payload (x : Word n) (j : Fin n) (i : Fin (j.val+1)) :
    signal x (j.val-i.val) j.val = some (x ⟨i.val,by have := i.isLt; have := j.isLt; omega⟩) := by
  have hi := i.isLt
  have hj := j.isLt
  have idx : j.val-(j.val-i.val) = i.val := by omega
  simp [arrival,idx,show i.val<n by omega]

private theorem sum_cuts (n : ℕ) : (∑j : Fin n, (j.val+1)) = n*(n+1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  have eq := Finset.sum_range_succ' (fun i : ℕ => i) n
  simp only [add_zero] at eq
  rw [←eq,Finset.sum_range_id]
  simp [Nat.mul_comm]

theorem total_traffic (x : Word n) : (∑j,traffic x j) = n*(n+1)/2 := by
  simp only [each_cut,sum_cuts]

/-- Encoding may depend arbitrarily on both halves, as with a completed
interactive conversation. The right half and transcript must recover
the left half. The public schedule, if any, is included in that transcript. -/
def Recovers (left right h : ℕ) : Prop :=
  ∃(encode : Word left → Word right → Word h) (read : Word right → Word h → Word left),
    ∀a b,read b (encode a b) = a

theorem cut_lower (ok : Recovers left right h) : left ≤ h := by
  obtain ⟨encode,read,works⟩ := ok
  let b : Word right := fun _ => false
  have inj : Function.Injective (fun a => encode a b) := by
    intro a a' same
    exact (works a b).symm.trans ((congrArg (read b) same).trans (works a' b))
  have room := Fintype.card_le_of_injective _ inj
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at room
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp room

theorem optimal (x : Word n) (capacity : Fin n → ℕ)
    (ok : ∀j,Recovers (j.val+1) (n-(j.val+1)) (capacity j)) :
    (∑j,traffic x j) ≤ ∑j,capacity j := by
  apply Finset.sum_le_sum
  intro j _
  rw [each_cut]
  exact cut_lower (ok j)

end PhysicalPnp.Transmission.Gather
