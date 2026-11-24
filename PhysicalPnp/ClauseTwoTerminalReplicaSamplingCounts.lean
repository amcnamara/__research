import PhysicalPnp.ClauseTwoTerminalReplicaPanel
import PhysicalPnp.ClauseSyndromeReplicaResidue

/-! A proper three-junction panel with two different terminal queries. The
four endpoint-parity counts of independently controlled replicas evolve by
a four-state integer recurrence on the actual public contact records. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaSampling

open ClauseSyndrome
open scoped symmDiff

def contact : Contact 3 := ⟨⟨0,1⟩,⟨1,2⟩⟩

def panel (legal : Bool) : Public := ⟨3,0,if legal then 1 else 2,[contact]⟩

def file (legal : Bool) (k : ℕ) := Codec.encode (ReplicaFiles.replicate (panel legal) k)

def amount (legal : Bool) (k : ℕ) := ReplicaFiles.volume (file legal k)

theorem geometry (legal : Bool) (k : ℕ) :
    (panel legal).proper=true ∧ (panel legal).target.card=2 ∧
    (ReplicaFiles.replicate (panel legal) k).switches=List.replicate k contact := by
  refine ⟨by cases legal <;> decide,by cases legal <;> decide,?_⟩
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (contact::·) ih

private def l := contact.sensor.left
private def r := contact.sensor.right
private def z : Signal 3 := edge 0 2

private def cnt (k : ℕ) (v : Signal 3) := Replica.count (List.replicate k contact.sensor) v

private theorem rows (b : Bool) (k : ℕ) :
    Replica.copies (panel b).board k=List.replicate k contact.sensor := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (contact.sensor::·) ih

private theorem physical (b : Bool) (k : ℕ) : amount b k=cnt k (if b then l else z) := by
  rw [amount,file,ReplicaFiles.volume_copy,rows]
  cases b <;> rfl

private theorem step (k : ℕ) :
    cnt (k+1) ∅=cnt k ∅+cnt k l+cnt k r ∧
    cnt (k+1) l=cnt k l+cnt k ∅+cnt k z ∧
    cnt (k+1) r=cnt k r+cnt k z+cnt k ∅ ∧
    cnt (k+1) z=cnt k z+cnt k r+cnt k l := by
  have lr : l ∆ r=z := by decide
  have rl : r ∆ l=z := by decide
  have lz : l ∆ z=r := by decide
  have rz : r ∆ z=l := by decide
  have rec (s : Signal 3) : cnt (k+1) s=cnt k s+cnt k (l ∆ s)+cnt k (r ∆ s) := rfl
  simp [rec,lr,rl,lz,rz]

private theorem total (k : ℕ) : cnt k ∅+cnt k l+cnt k r+cnt k z=3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a,b,c,d⟩:=step k
    rw [a,b,c,d,pow_succ]
    omega

private def EvenCounts (k : ℕ) := cnt k ∅=cnt k l+1 ∧ cnt k l=cnt k r ∧ cnt k l=cnt k z
private def OddCounts (k : ℕ) := cnt k ∅=cnt k l ∧ cnt k l=cnt k r ∧ cnt k l=cnt k z+1

private theorem even_odd (k : ℕ) (h : EvenCounts k) : OddCounts (k+1) := by
  obtain ⟨a,b,c⟩:=h
  obtain ⟨u,v,w,x⟩:=step k
  unfold OddCounts
  omega

private theorem odd_even (k : ℕ) (h : OddCounts k) : EvenCounts (k+1) := by
  obtain ⟨a,b,c⟩:=h
  obtain ⟨u,v,w,x⟩:=step k
  unfold EvenCounts
  omega

private theorem even_counts (m : ℕ) : EvenCounts (2*m) := by
  induction m with
  | zero => exact ⟨by decide,by decide,by decide⟩
  | succ m ih => simpa only [Nat.mul_succ] using odd_even _ (even_odd _ ih)

/-- For an odd replica count the two positive volumes eventually differ
by exactly one word. The counterpart of the original NO file is zero at
one copy and positive from three copies on. -/
theorem counts (k : ℕ) (odd : Odd k) :
    4*amount true k=3^k+1 ∧ 4*amount false k+3=3^k ∧ amount true k=amount false k+1 := by
  obtain ⟨m,rfl⟩:=odd
  have h:=even_odd _ (even_counts m)
  obtain ⟨a,b,c⟩:=h
  have mass:=total (2*m+1)
  rw [physical true _,physical false _]
  change 4*cnt (2*m+1) l=3^(2*m+1)+1 ∧ 4*cnt (2*m+1) z+3=3^(2*m+1) ∧ cnt (2*m+1) l=cnt (2*m+1) z+1
  rw [←mass]
  omega

theorem original : amount true 1=1 ∧ amount false 1=0 := by
  have h:=counts 1 (by decide)
  omega

theorem both_positive (k : ℕ) (odd : Odd k) (three : 3≤k) : 0<amount true k ∧ 0<amount false k := by
  have h:=counts k odd
  have big : 3^3≤3^k := Nat.pow_le_pow_right (by decide) three
  omega

theorem prime_flags (p : ℕ) (prime : p.Prime) (odd : 2<p) :
    amount true p%p=1 ∧ amount false p%p=0 := by
  have rem (b : Bool) : amount b p%p=amount b 1%p := by
    have id : Replica.copies (panel b).board 1=(panel b).board := by simp [Replica.copies]
    simp only [amount,file,ReplicaFiles.volume_copy,id,Replica.prime_residue _ _ _ prime odd]
  rw [rem,rem,original.1,original.2,Nat.mod_eq_of_lt (by omega : 1<p),Nat.zero_mod]
  exact ⟨rfl,rfl⟩

end PhysicalPnp.ClauseTwoTerminal.ReplicaSampling
