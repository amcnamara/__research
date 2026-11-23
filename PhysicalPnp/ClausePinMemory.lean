import PhysicalPnp.ClauseTriplePins
import PhysicalPnp.Capacity
import PhysicalPnp.Transmission
import Mathlib.Data.List.NodupEquivFin

/-! A retained state is queried after preparation. The family contains
one independent clause bit for each possible k-site negative clamp.
The decoder may be any function of its retained state and its query. -/
namespace PhysicalPnp.ClausePinMemory

open ClauseTriplePins (Position Program Feasible formula reply)
open Capacity (Summary Fits)
abbrev Word := Capacity.Word

theorem reply_injective (n k : ℕ) : Function.Injective (@reply n k) := by
  intro P Q h
  funext s
  have same := congrFun h s
  simpa [ClauseTriplePins.reply_eq] using congrArg (!·) same

/-- Even a program-specific preparation procedure with unrestricted
running time must place two distinct input profiles in different states. -/
theorem states (s : Summary (@reply n k) M) [Fintype M] : 2^(n.choose k)≤Fintype.card M := by
  have count := Capacity.distinguishable_le_states s id (reply_injective n k)
  simpa only [Program,Fintype.card_fun,Fintype.card_bool,ClauseTriplePins.position_count] using count

/-- Readers expressed as a semantic SAT test can be used directly. -/
def of_feasible (store : Program n k→M) (read : M→Position n k→Bool)
    (ok : ∀ P s,read (store P) s=true ↔ Feasible (formula P) s.val) : Summary (@reply n k) M where
  store := store
  read := read
  correct P := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [ok,ClauseTriplePins.query_iff,ClauseTriplePins.reply_eq]
    simp

theorem prepared_states {M : Type*} [Fintype M] (store : Program n k→M) (read : M→Position n k→Bool)
    (ok : ∀P s,read (store P) s=true ↔ Feasible (formula P) s.val) : 2^(n.choose k)≤Fintype.card M := by
  let e := Fintype.equivFin M
  let summary := of_feasible (fun P=>e (store P)) (fun m s=>read (e.symm m) s) (fun P s=>by simpa using ok P s)
  simpa only [Fintype.card_fin] using states summary

def number (n k : ℕ) : Position n k ≃ Fin (n.choose k) :=
  (List.Nodup.getEquivOfForallMemList (ClauseTriplePins.positions n k) (ClauseTriplePins.positions_nodup n k)
    ClauseTriplePins.mem_positions).symm.trans (finCongr (ClauseTriplePins.positions_length n k))

/-- Fill the retained vector in the enumeration of k-combinations. -/
def memory (P : Program n k) : Vector Bool (n.choose k) :=
  ⟨((ClauseTriplePins.positions n k).map P).toArray,by simp⟩

theorem memory_get (P : Program n k) (j : Fin (n.choose k)) : (memory P)[j.val]=P ((number n k).symm j) := by
  simp [memory,number,List.Nodup.getEquivOfForallMemList,finCongr]

def vectorSummary (n k : ℕ) : Summary (@reply n k) (Vector Bool (n.choose k)) where
  store := memory
  read v s := !v[(number n k s).val]
  correct P := by funext s; rw [memory_get,Equiv.symm_apply_apply,ClauseTriplePins.reply_eq]

/-- Store each installed-clause bit once. One addressed probe suffices. -/
def optimal (n k : ℕ) : Summary (@reply n k) (Word (n.choose k)) where
  store P := (memory P).get
  read memory s := !(memory (number n k s))
  correct P := by funext s; exact congrFun ((vectorSummary n k).correct P) s

theorem fits_iff (n k b : ℕ) : Fits (@reply n k) b ↔ n.choose k≤b := by
  constructor
  · rintro ⟨s⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
    simpa only [Capacity.card_word] using states s
  · intro h; exact Capacity.fits_mono h ⟨optimal n k⟩

def smallRead (_ : Word 0) (_ : {S : Finset (Fin n) // S.card<k}) := true

theorem smaller_zero (P : Program n k) (S : {S : Finset (Fin n) // S.card<k}) :
    smallRead Fin.elim0 S=true ↔ Feasible (formula P) S.val :=
  ⟨fun _=>ClauseTriplePins.smaller P S.val S.property,fun _=>rfl⟩

/-- If only the readout is randomized, strict correctness above a half
on each individual input and query separates the two answers by a fixed
threshold. The preparation still returns one deterministic state. -/
theorem separated_probabilities [Fintype M] (store : Program n k→M)
    (yesChance : M→Position n k→ℝ)
    (yes : ∀P s,Feasible (formula P) s.val → 1/2<yesChance (store P) s)
    (no : ∀P s,¬Feasible (formula P) s.val → yesChance (store P) s<1/2) :
    2^(n.choose k)≤Fintype.card M := by
  classical
  apply prepared_states store (fun m s=>decide ((1:ℝ)/2<yesChance m s))
  intro P s
  rw [decide_eq_true_eq]
  exact ⟨fun high=>by by_contra bad; exact (not_lt_of_gt high) (no P s bad),yes P s⟩

/-- A fixed-width serial transcript supplies a retained state. -/
theorem serial (send : Program n k→Word (lanes*ticks)) (read : Word (lanes*ticks)→Position n k→Bool)
    (ok : ∀P s,read (send P) s=true ↔ Feasible (formula P) s.val) : n.choose k≤lanes*ticks :=
  (fits_iff n k _).1 ⟨of_feasible send read ok⟩

/-- The set of all counterfactual replies to one feedback message is
itself a reusable memory. Each reverse bit can address twice as many
forward reply words. -/
theorem feedback (preload : Program n k→Word cached)
    (ask : Word cached→Position n k→Word back) (respond : Program n k→Word back→Word forth)
    (read : Word cached→Word forth→Position n k→Bool)
    (ok : ∀P s,read (preload P) (respond P (ask (preload P) s)) s=true ↔ Feasible (formula P) s.val) :
    n.choose k≤cached+forth*2^back := by
  let mem := of_feasible (fun P=>(preload P,respond P))
    (fun m s=>read m.1 (m.2 (ask m.1 s)) s) ok
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Capacity.card_word,Nat.pow_add,Nat.pow_mul] using states mem

/-- If a query can first reach the original program, an address and a
one-bit reply suffice. -/
theorem query_first (h : n.choose k≤2^back) :
    ∃ (ask : Position n k→Word back) (respond : Program n k→Word back→Bool),
      ∀P s,respond P (ask s)=reply P s := by
  let ask (s : Position n k) := (Transmission.wordIndex back).symm
    ⟨(number n k s).val,lt_of_lt_of_le (number n k s).isLt h⟩
  let respond (P : Program n k) (a : Word back) :=
    let i := Transmission.wordIndex back a
    if hi : i.val<n.choose k then !P ((number n k).symm ⟨i.val,hi⟩) else false
  refine ⟨ask,respond,?_⟩
  intro P s
  simp [respond,ask,(number n k s).isLt,ClauseTriplePins.reply_eq]

/-- No preload. The responder still holds the original program, receives
the reverse address, and sends exactly one Boolean. -/
def OneReply (n k back : ℕ) : Prop :=
  ∃ (ask : Position n k→Word back) (respond : Program n k→Word back→Bool),
    ∀P s,respond P (ask s)=reply P s

theorem one_reply_iff (n k back : ℕ) : OneReply n k back ↔ n.choose k≤2^back := by
  constructor
  · rintro ⟨ask,respond,correct⟩
    have h := feedback (cached:=0) (forth:=1) (fun _=>Fin.elim0) (fun _=>ask)
      (fun P r _=>respond P r) (fun _ message _=>message 0) (by
        intro P s
        change respond P (ask s)=true ↔ Feasible (formula P) s.val
        rw [correct,ClauseTriplePins.reply_eq,ClauseTriplePins.query_iff]
        simp)
    simpa using h
  · exact query_first

end PhysicalPnp.ClausePinMemory
