import PhysicalPnp.OracleCertificateTransfer
import Mathlib.Data.Nat.Log

/-! A fresh positive slice of the separating memory has a second kind
of witness. It identifies the stage that introduced the mark. Only n
indices are candidates at length n. Checking an index computes the
earlier prefix and the simulated reader's answer on it. -/
namespace PhysicalPnp.OracleCertificateTransfer

open OraclePhysical OracleEffective

def stamp (B : ℕ) (marks : List Word) (j : ℕ) : ℕ :=
  inputLength (Nat.unpair j).1 (stages B marks j)

def baseline (B : ℕ) (marks : List Word) (j : ℕ) : Bool :=
  let p := stages B marks j
  (trial B marks (Nat.unpair j).1 (stamp B marks j)).run p.read

def ticket (B : ℕ) (marks : List Word) (n j : ℕ) : Bool :=
  (stamp B marks j == n) && !(baseline B marks j)

@[simp] theorem ticket_iff (B : ℕ) (marks : List Word) (n j : ℕ) :
    ticket B marks n j = true ↔ stamp B marks j = n ∧ baseline B marks j = false := by
  simp [ticket]

private theorem between (B : ℕ) (marks : List Word) (j : ℕ) :
    (stages B marks j).limit < stamp B marks j ∧ stamp B marks j ≤ (stages B marks (j+1)).limit := by
  have h := stage_spec B marks (Nat.unpair j).1 (stages B marks j)
  exact ⟨h.1,h.2.1⟩

theorem stamps_increase (B : ℕ) (marks : List Word) : StrictMono (stamp B marks) :=
  strictMono_nat_of_lt_succ fun j => (between B marks j).2.trans_lt (between B marks (j+1)).1

private theorem output_of_trace (r : Reader) (a b : Oracle) (same : r.trace a = r.trace b) :
    r.run a = r.run b := by
  induction r with
  | leaf _ => rfl
  | ask q next ih =>
    obtain ⟨head,rest⟩ := List.cons.inj same
    have answer : a q = b q := congrArg Prod.snd head
    change (next (a q)).run a = (next (b q)).run b
    rw [answer]
    exact ih (b q) (by simpa only [answer] using rest)

/-- The final slice at a stage's length reverses that stage's verdict
on the already computed prefix. -/
theorem fresh_slice (B : ℕ) (marks : List Word) (j : ℕ) :
    slice (effective B marks) (stamp B marks j) = !(baseline B marks j) := by
  let p := stages B marks j
  let i := (Nat.unpair j).1
  let n := stamp B marks j
  let m := trial B marks i n
  have stays : Extends (stage B marks i p) (tail B marks) := by
    rw [tail_eq]
    exact frozen B marks (j+1)
  obtain ⟨replay,wrong⟩ := (stage_spec B marks i p).2.2.2 (tail B marks) stays
  have same : m.run (tail B marks) = m.run p.read := output_of_trace _ _ _ replay
  change m.run (tail B marks) ≠ slice (tail B marks) n at wrong
  rw [same] at wrong
  have lower : B ≤ p.limit := (strictMono_nat_of_lt_succ (grows B marks)).monotone (Nat.zero_le j)
  have long : B < n := lower.trans_lt (between B marks j).1
  change slice (overlay B _ (tail B marks)) n = !(m.run p.read)
  rw [overlay_slice B _ _ n long]
  cases result : m.run p.read <;> cases last : slice (tail B marks) n <;> simp_all

private theorem origin (B : ℕ) (marks : List Word) (j k : ℕ) (w : Word)
    (marked : (stages B marks j).mark k = some w) :
    ∃ s < j, stamp B marks s = k ∧ baseline B marks s = false := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    let p := stages B marks j
    change (if k = stamp B marks j then
      (if baseline B marks j then none else some _)
      else if k ≤ p.limit then p.mark k else none) = some w at marked
    by_cases fresh : k = stamp B marks j
    · rw [if_pos fresh] at marked
      cases bit : baseline B marks j with
      | false => exact ⟨j,Nat.lt_succ_self _,fresh.symm,bit⟩
      | true => rw [bit] at marked; contradiction
    · rw [if_neg fresh] at marked
      split at marked
      · obtain ⟨s,less,rest⟩ := ih marked
        exact ⟨s,Nat.lt_succ_of_lt less,rest⟩
      · contradiction

/-- There are n candidate indices. Exactly one succeeds at a positive
fresh length, and none succeeds at a negative fresh length. -/
theorem stage_certificate (B : ℕ) (marks : List Word) (n : ℕ) (long : B < n) :
    slice (effective B marks) n = true ↔ ∃! j : Fin n, ticket B marks n j = true := by
  constructor
  · intro yes
    obtain ⟨w,len,hit⟩ := (slice_iff _ _).mp yes
    have outside : ¬ w.length ≤ B := by omega
    rw [effective,overlay,if_neg outside,tail_eq,limitRead,len] at hit
    have within : w.length ≤ (stages B marks n).limit :=
      len ▸ stage_number_le _ (grows B marks) n
    rw [Prefix.read,if_pos within,decide_eq_true_eq,len] at hit
    obtain ⟨s,less,length,result⟩ := origin B marks n n w hit
    exact ⟨⟨s,less⟩,(ticket_iff ..).mpr ⟨length,result⟩,fun k hk =>
      Fin.ext ((stamps_increase B marks).injective (((ticket_iff ..).mp hk).1.trans length.symm))⟩
  · rintro ⟨j,hit,_⟩
    obtain ⟨len,bit⟩ := (ticket_iff ..).mp hit
    rw [←len,fresh_slice,bit]
    rfl

/-- A fixed-width binary register for the candidate stage. Unused bit
patterns above the largest candidate are rejected. -/
def binaryTicket (B : ℕ) (marks : List Word) (n : ℕ) (bits : BitVec (Nat.clog 2 n)) : Bool :=
  decide (bits.toNat < n) && ticket B marks n bits.toNat

theorem binary_certificate (B : ℕ) (marks : List Word) (n : ℕ) (long : B < n) :
    slice (effective B marks) n = true ↔
      ∃! bits : BitVec (Nat.clog 2 n), binaryTicket B marks n bits = true := by
  constructor
  · intro yes
    obtain ⟨j,ok,only⟩ := (stage_certificate B marks n long).mp yes
    let bits := BitVec.ofNat (Nat.clog 2 n) j.val
    have fits := j.isLt.trans_le (Nat.le_pow_clog (b:=2) (by decide) n)
    have value : bits.toNat = j.val := by simp [bits,Nat.mod_eq_of_lt fits]
    refine ⟨bits,by simp only [binaryTicket,value,decide_eq_true j.isLt,Bool.true_and,ok],?_⟩
    intro other hit
    have valid : other.toNat < n ∧ ticket B marks n other.toNat = true := by
      simpa only [binaryTicket,Bool.and_eq_true,decide_eq_true_eq] using hit
    apply BitVec.eq_of_toNat_eq
    rw [value]
    exact congrArg Fin.val (only ⟨other.toNat,valid.1⟩ valid.2)
  · rintro ⟨bits,hit,_⟩
    have valid : bits.toNat < n ∧ ticket B marks n bits.toNat = true := by
      simpa only [binaryTicket,Bool.and_eq_true,decide_eq_true_eq] using hit
    obtain ⟨length,verdict⟩ := (ticket_iff ..).mp valid.2
    rw [←length,fresh_slice,verdict]
    rfl

/-- Total ordinary Lean evaluation from the finite prefix and stage
indices. It performs no reads from the completed oracle. -/
def replayLanguage (B : ℕ) (marks : List Word) (x : Word) : Bool :=
  if x = unary x.length then
    if x.length ≤ B then marks.any (fun w => w.length == x.length)
    else (List.range x.length).any (ticket B marks x.length)
  else false

theorem replay_exact (B : ℕ) (marks : List Word) :
    replayLanguage B marks = language (effective B marks) := by
  funext x
  unfold replayLanguage language
  split
  · split
    next short =>
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true,slice_iff]
      constructor
      · rintro ⟨w,inside,hit⟩
        have len := beq_iff_eq.mp hit
        exact ⟨w,len,by rwa [prefix_read B marks w (len ▸ short),List.contains_iff_mem]⟩
      · rintro ⟨w,len,hit⟩
        rw [prefix_read B marks w (len ▸ short),List.contains_iff_mem] at hit
        exact ⟨w,hit,beq_iff_eq.mpr len⟩
    next long =>
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true,stage_certificate B marks x.length (Nat.lt_of_not_ge long)]
      constructor
      · rintro ⟨j,range,ok⟩
        refine ⟨⟨j,List.mem_range.mp range⟩,ok,fun k hk => Fin.ext ?_⟩
        exact (stamps_increase B marks).injective (((ticket_iff ..).mp hk).1.trans ((ticket_iff ..).mp ok).1.symm)
      · rintro ⟨j,ok,_⟩
        exact ⟨j,List.mem_range.mpr j.isLt,ok⟩
  · rfl

theorem replay_outside (B : ℕ) (marks : List Word) : ¬ InP (replayLanguage B marks) := by
  rw [replay_exact]
  exact tally_outside B marks

end PhysicalPnp.OracleCertificateTransfer
