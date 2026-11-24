import PhysicalPnp.OracleCertificateEnumerationSearch

/-! No uniformly polynomial ordinary checker recognizes the actual
logarithmic binary stage certificate, even with a promise that the
encoded candidate is below n. Arbitrarily large fresh lengths contain a
wrong or overdue answer for any proposed checker and polynomial clock. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open OraclePhysical OracleEffective OracleCertificateTransfer

/-- The six physical tracks give a fixed polynomial bound in the public
length and the checker deadline. All tape travel is included. -/
theorem clock_value (p : Polynomial ℕ) (n : ℕ) :
    let T := 1344*(n+1)*(n+p.eval n+2)
    (clock p).eval n = 1+T*(2*(n+T)+3) := by
  have regs : Fintype.card Reg=6 := by decide
  have source : (sourceClock p).eval n=1344*(n+1)*(n+p.eval n+2) := by
    simp [sourceClock,instructions,regs]; ring
  simp [clock,source]

/-- The first site after the delimiter holds the least significant bit.
All leading zeroes of the supplied register remain on the ordinary tape. -/
def serialize {w : ℕ} (bits : BitVec w) : Word :=
  List.ofFn (fun i : Fin w => bits.getLsbD i.val)

@[simp] theorem serialize_length {w : ℕ} (bits : BitVec w) : (serialize bits).length=w := by
  simp [serialize]

theorem serialize_packed (s : Word) : serialize (BitVec.ofBoolListLE s)=s := by
  apply List.ext_getElem
  · simp
  · intro i _ within
    simp only [serialize,List.getElem_ofFn,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within,Option.getD_some]

theorem serialize_cast {u v : ℕ} (h : u=v) (bits : BitVec u) :
    serialize (bits.cast h)=serialize bits := by subst v; rfl

def RightAt (B : ℕ) (marks : List Word) (D : Machine) (p : Polynomial ℕ) (n : ℕ) :=
  ∀ bits : BitVec (Nat.clog 2 n), bits.toNat<n →
    (D.run (D.initial (unary n) (serialize bits)) (p.eval n)).control =
      .halt (binaryTicket B marks n bits)

private theorem checks_ticket (B : ℕ) (marks : List Word) (D : Machine) (p : Polynomial ℕ) (n : ℕ)
    (right : RightAt B marks D p n) : CheckAt D p (ticket B marks) n := by
  intro s len fit
  let bits := (BitVec.ofBoolListLE s).cast len
  have val : bits.toNat=value s := by simp [bits,value_register]
  have serial : serialize bits=s := (serialize_cast ..).trans (serialize_packed s)
  have works := right bits (val ▸ fit)
  simpa only [serial,binaryTicket,val,decide_eq_true fit,Bool.true_and] using works

theorem search_agrees (B : ℕ) (marks : List Word) (m : ℕ) (long : B<m+1) :
    anyThrough (ticket B marks (m+1)) m = slice (effective B marks) (m+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [anyThrough_iff,stage_certificate B marks (m+1) long]
  constructor
  · rintro ⟨j,small,hit⟩
    refine ⟨⟨j,by omega⟩,hit,fun k other => Fin.ext ?_⟩
    exact (stamps_increase B marks).injective (((ticket_iff ..).mp other).1.trans ((ticket_iff ..).mp hit).1.symm)
  · rintro ⟨j,hit,_⟩
    exact ⟨j,Nat.le_of_lt_succ j.isLt,hit⟩

/-- Every proposed ordinary checker misses its specification on a legal
binary word beyond every requested horizon. Both timeout and a wrong
halting bit violate the specification. -/
theorem cofinal_failure (B : ℕ) (marks : List Word) (D : Machine) (p : Polynomial ℕ) (horizon : ℕ) :
    ∃ n > max B horizon, ∃ bits : BitVec (Nat.clog 2 n), bits.toNat<n ∧
      (D.run (D.initial (unary n) (serialize bits)) (p.eval n)).control ≠
        .halt (binaryTicket B marks n bits) := by
  let M:=searchMachine D
  obtain ⟨n,large,wrong⟩ := all_clocks B marks (PaddedOracle.silent M) (clock p) (max B horizon)
  refine ⟨n,large,?_⟩
  by_contra! works
  have long : B<n := (le_max_left ..).trans_lt large
  cases n with
  | zero => omega
  | succ m =>
    have correct := unary_checked D p (ticket B marks) m (checks_ticket B marks D p (m+1) works)
    change (M.run (M.initial (unary (m+1)) []) ((clock p).eval (m+1))).control = _ at correct
    rw [PaddedOracle.no_reads,correct,unary_language] at wrong
    exact wrong (search_agrees B marks m long)

theorem no_eventual_checker (B : ℕ) (marks : List Word) :
    ¬ ∃ (D : Machine) (p : Polynomial ℕ) (K : ℕ), ∀n>K,RightAt B marks D p n := by
  rintro ⟨D,p,K,right⟩
  obtain ⟨n,large,bits,valid,miss⟩ := cofinal_failure B marks D p K
  exact miss (right n ((le_max_right ..).trans_lt large) bits valid)

/-- With the empty observed prefix, exhaustive binary-index search
computes exactly the outside-P ordinary language on every input. -/
theorem same_tally : tally (ticket 0 []) = language (effective 0 []) := by
  funext x
  unfold tally language
  split
  · cases h : x.length with
    | zero =>
      apply Bool.eq_iff_iff.mpr
      rw [slice_iff]
      simp only [atLength,Bool.false_eq_true,false_iff,not_exists,not_and]
      intro w len
      rw [prefix_read 0 [] w (by omega)]
      simp
    | succ m => exact search_agrees 0 [] m (by omega)
  · rfl

theorem checker_would_decide (D : Machine) (p : Polynomial ℕ) (correct : ∀n,RightAt 0 [] D p n) :
    InP (language (effective 0 [])) := by
  rw [←same_tally]
  exact enumerate D p _ (fun n => checks_ticket 0 [] D p n (correct n))

end PhysicalPnp.OracleCertificateEnumeration
