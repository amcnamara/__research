import PhysicalPnp.ParityGuardProgram

/-! Read the installed bit vector or sum its couplings on a supplied
configuration. Geometry and formula extraction can both be kept outside
the per-mount loop. Each nonconstant source parity is evaluated once. -/

namespace PhysicalPnp.ParityGuardProgram

open LocalReferenceSpin (Formula)
open ClauseWalsh (Term parity)
open CubicEncoding (sign)
open ParityGuardFormula (Index directions key)
open ParityGuardBinary (FullSite fullOutcome)
open ParityGuardBinaryFormula (Board radius)
open private channel_outcome from PhysicalPnp.ParityGuardBinaryFormula

/-- A retained array supplies its own length. Subtracting the offset bank
and one fixed pin leaves two equal blocks. The guard bank starts just
after the first of these blocks. -/
def location (allocated R : ℕ) : FullSite (Fin k) R→ℕ
  | .inl (.inl (i,b,j)) => j.val+R*(if b then 1 else 0)+(2*R)*i.val
  | .inl (.inr j) => (allocated-1-2*R)/2+j.val
  | .inr j => allocated-2*R+j.val

theorem location_eq (k R : ℕ) (s : FullSite (Fin k) R) :
    location (count k R) R s=(layout k R s).val := by
  rcases s with (⟨i,b,j⟩|j)|j
  · cases b <;> rfl
  · change (count k R-1-2*R)/2+j.val=k*(2*R)+j.val
    have twice : count k R-1-2*R=2*(k*(2*R)) := by
      unfold count
      rw [Nat.mul_comm (2*R) k]
      omega
    simp [twice]
  · change count k R-2*R+j.val=k*(2*R)+(2*R*k+1)+j.val
    simp [count]

/-- A single array read from an already emitted program, with an address
computed from its length and the public radius. -/
def readFast (bits : Image n m) (s : Board n m) : Bool :=
  bits.toArray[location bits.toArray.size (radius m) s]'(by
    rw [Vector.size_toArray,location_eq]
    exact (layout _ _ s).isLt)

theorem readFast_eq (bits : Image n m) (s : Board n m) : readFast bits s=read bits s := by
  simp only [readFast,Vector.size_toArray,location_eq,read,address]
  rfl

def samples (rows : Array (Term n)) (x : Fin n→Bool) : Vector Bool rows.size :=
  ⟨rows.map (fun t=>parity t.1 x),by simp⟩

def scan (R : ℕ) (bits : Vector Bool (count k R)) (q : Vector Bool k) (g : Bool) : ℤ :=
  let order := layout k R
  (List.ofFn (fun j : Fin (count k R)=>
    (if bits[j.val] then (2:ℤ) else 1)*sign (fullOutcome (fun i=>q[i.val]) g (order.symm j)))).sum

private theorem scan_sum (R : ℕ) (bits : Vector Bool (count k R)) (q : Vector Bool k) (g : Bool) :
    scan R bits q g=∑ s : FullSite (Fin k) R,
      (if bits[(layout k R s).val] then (2:ℤ) else 1)*sign (fullOutcome (fun i=>q[i.val]) g s) := by
  let f (s : FullSite (Fin k) R) :=
    (if bits[(layout k R s).val] then (2:ℤ) else 1)*sign (fullOutcome (fun i=>q[i.val]) g s)
  have total := (layout k R).symm.sum_comp f
  simpa only [scan,List.sum_ofFn,f,Equiv.apply_symm_apply] using total

private theorem scan_cast (q : Vector Bool a) (bits : Vector Bool (count b R)) (h : a=b) (g : Bool) :
    scan R (bits.cast (congrArg (fun k=>count k R) h.symm)) q g=scan R bits (q.cast h) g := by
  subst b
  rfl

/-- Evaluate an arbitrary set of installed coupling bits using the cached
keys. The clause list is absent from this interface. -/
def measure (c : Cache n) (bits : Image n m) (v : Fin (n+1)→Bool) : ℤ :=
  let q := samples c.rows (Fin.tail v)
  let data := bits.cast (congrArg (fun k=>count k (radius m)) c.count.symm)
  scan (radius m) data q (v 0)

theorem measure_eq (F : Formula n) (bits : Image n m) (v : Fin (n+1)→Bool) :
    measure (cache F) bits v=ParityGuardBinaryFormula.run n m (read bits) v := by
  rw [measure,scan_cast,scan_sum,ParityGuardBinaryFormula.run]
  have obs : (fun i : Index n=>((samples (cache F).rows (Fin.tail v)).cast (cache F).count)[i.val])=
      (fun i=>parity (key n i) (Fin.tail v)) := by
    funext i
    simp only [samples,Vector.cast,Vector.getElem_mk,Array.getElem_map]
    change parity ((cache F).row i).1 (Fin.tail v)=_
    rw [cache_row]
  rw [obs]
  apply Finset.sum_congr rfl
  intro s _
  simp only [ParityGuardBinaryFormula.support,ParityGuard.support_read,channel_outcome]
  rfl

theorem measure_image (F : Formula n) (m : ℕ) (v : Fin (n+1)→Bool) :
    measure (cache F) (image F m) v=ParityGuardBinaryFormula.energy F m v := by
  rw [measure_eq,energy]

end PhysicalPnp.ParityGuardProgram
