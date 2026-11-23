import PhysicalPnp.ClauseWalshBounds

/-! Expose the exact cost of incompatible parity preferences in a clause energy.
The empty character is constant and consumes no consistency check. -/

namespace PhysicalPnp.ClauseParityEnergy

open ClauseWalsh (Terms Term parity character preferred)
open LocalReferenceSpin (Formula)

def moving (ts : Terms n) : Terms n := ts.filter (fun p=>p.1 != ∅)

def baseline : Terms n → ℤ
  | [] => 0
  | (s,c)::ts => (if s=∅ then c else -|c|) + baseline ts

def supports (ts : Terms n) := ts.map Prod.fst

def record (ts : Terms n) (i : Fin (supports ts).length) : Term n :=
  ts[i.val]'(by simpa [supports] using i.isLt)

def weights (ts : Terms n) (i : Fin (supports ts).length) : ℕ := (record ts i).2.natAbs
def desired (ts : Terms n) (i : Fin (supports ts).length) : Bool := preferred (record ts i).2

def outcomes (ts : Terms n) (x : Fin n→Bool) (i : Fin (supports ts).length) : Bool :=
  parity ((supports ts).get i) x

def errors (ts : Terms n) (x : Fin n→Bool) (i : Fin (supports ts).length) : Bool :=
  outcomes ts x i ^^ desired ts i

def loss {t : ℕ} (w : Fin t→ℕ) (e : Fin t→Bool) : ℕ :=
  ∑ i, if e i then w i else 0

private def paid (ts : Terms n) (x : Fin n→Bool) : ℕ :=
  (ts.map fun p=>if parity p.1 x ^^ preferred p.2 then p.2.natAbs else 0).sum

private theorem term_cost (s : Finset (Fin n)) (c : ℤ) (x : Fin n→Bool) :
    c*character s x= -|c|+2*((if parity s x ^^ preferred c then c.natAbs else 0 : ℕ):ℤ) := by
  rw [ClauseWalsh.term_floor]
  cases parity s x <;> cases preferred c <;> simp [Int.natCast_natAbs]

private theorem evaluate_paid (ts : Terms n) (x : Fin n→Bool) :
    ClauseWalsh.evaluate x ts = baseline ts+2*(paid (moving ts) x : ℤ) := by
  induction ts with
  | nil => simp [baseline,moving,paid]
  | cons p ts ih =>
    rcases p with ⟨s,c⟩
    by_cases h : s=∅
    · subst s
      simpa [baseline,moving,add_assoc] using congrArg (c+·) ih
    · rw [ClauseWalsh.evaluate_cons,ih,term_cost]
      have cons : moving ((s,c)::ts)=(s,c)::moving ts := by simp [moving,h]
      rw [cons]
      simp only [baseline,if_neg h,paid,List.map_cons,List.sum_cons,Nat.cast_add]
      ring

theorem paid_eq_loss (ts : Terms n) (x : Fin n→Bool) :
    (ts.map fun p=>if parity p.1 x ^^ preferred p.2 then p.2.natAbs else 0).sum =
      loss (weights ts) (errors ts x) := by
  let f (p : Term n) := if parity p.1 x ^^ preferred p.2 then p.2.natAbs else 0
  have h : ∀ i : Fin (supports ts).length,
      (if errors ts x i then weights ts i else 0) = f (record ts i) := by
    intro i
    simp [f,errors,weights,outcomes,desired,supports,record,List.get_eq_getElem]
  rw [loss,Finset.sum_congr rfl (fun i _=>h i),←List.sum_ofFn]
  have es : List.ofFn (fun i : Fin (supports ts).length=>f (record ts i))=ts.map f := by
    apply List.ext_getElem
    · simp [supports]
    · intros; simp [record]
  exact congrArg List.sum es.symm

/-- Ordinary integer minimization on the original spins reduces to minimizing
the Hamming weight of parity errors with the indicated positive weights. -/
theorem scaled_cost (F : Formula n) (x : Fin n→Bool) :
    ClauseWalsh.scale F*(EqualityChainCut.violations F x : ℤ) =
      baseline (ClauseWalsh.table F) + 2*(loss (weights (moving (ClauseWalsh.table F)))
        (errors (moving (ClauseWalsh.table F)) x) : ℤ) := by
  rw [←ClauseWalsh.table_exact,evaluate_paid,paid,paid_eq_loss]

theorem weight_pos (F : Formula n) (i : Fin (supports (moving (ClauseWalsh.table F))).length) :
    0 < weights (moving (ClauseWalsh.table F)) i := by
  let p := record (moving (ClauseWalsh.table F)) i
  have hm : p ∈ moving (ClauseWalsh.table F) := List.getElem_mem ..
  have ht := (List.mem_filter.mp hm).1
  have nz := ((ClauseWalsh.table_mem F p.1 p.2).mp ht).2
  exact Int.natAbs_pos.mpr nz

end PhysicalPnp.ClauseParityEnergy
