import PhysicalPnp.VerifierMaskHornSelect
import PhysicalPnp.VerifierMaskHybrid

/-! A deterministic signed-cover search followed, on a miss, by fresh
uniform sign-slot masks. The fall-back reader checks masks in order and
stops on its first accepting word. Its counter records the verifier calls
actually made. The fair-bit implementation is in `VerifierMaskHornHybridCoins`. -/
namespace PhysicalPnp.VerifierMaskHornHybrid

open VerifierMaskHybrid (pool rejected)
open VerifierMaskSlotSuperposition (h)
open VerifierProjectionLine (Fiber)
open VerifierMaskHornSelect (recover)
open private two_terms from PhysicalPnp.VerifierMaskHybrid

structure Report where
  answer : Option Word
  trials : ℕ

private def scan (x : Word) (draws : Fin q→pool x) : List (Fin q)→Report
  | []=>⟨none,0⟩
  | i::is=>
    let w:=(draws i).val
    if BinarySATVerifier.accepts x w then ⟨some w,1⟩ else
      let rest:=scan x draws is
      ⟨rest.answer,rest.trials+1⟩

def report (k : ℕ) (x : Word) (draws : Fin q→pool x) : Report :=
  match recover k x with
  | some w=>⟨some w,0⟩
  | none=>scan x draws (List.finRange q)

def run (k : ℕ) (x : Word) (draws : Fin q→pool x) := (report k x draws).answer

private theorem scan_sound (x w : Word) (draws : Fin q→pool x) (indices : List (Fin q))
    (yes : (scan x draws indices).answer=some w) : BinarySATVerifier.accepts x w=true := by
  induction indices with
  | nil=>simp [scan] at yes
  | cons i is ih=>
    cases good:BinarySATVerifier.accepts x (draws i).val with
    | false=>exact ih (by simpa [scan,good] using yes)
    | true=>
      obtain rfl : (draws i).val=w := by simpa [scan,good] using yes
      exact good

theorem sound (k : ℕ) (x w : Word) (draws : Fin q→pool x) (yes : run k x draws=some w) :
    BinarySATVerifier.accepts x w=true := by
  cases hit:recover k x with
  | none=>exact scan_sound x w draws _ (by simpa [run,report,hit] using yes)
  | some z=>
    obtain rfl : z=w := by simpa [run,report,hit] using yes
    exact VerifierMaskHornSelect.recover_sound k x z hit

theorem no_file (k : ℕ) (x : Word) (draws : Fin q→pool x) (no : HistoryCNF.binarySATLanguage x=false) :
    run k x draws=none := by
  cases found:run k x draws with
  | none=>rfl
  | some w=>
    have yes:HistoryCNF.binarySATLanguage x=true := (BinarySATGrammar.sat_iff x).mpr
      ⟨w,(BinarySATMembership.accepts_iff x w).mp (sound k x w draws found)⟩
    simp [no] at yes

private theorem scan_none (x : Word) (draws : Fin q→pool x) (is : List (Fin q)) :
    (scan x draws is).answer=none ↔ ∀i∈is,BinarySATVerifier.accepts x (draws i).val=false := by
  induction is with
  | nil=>simp [scan]
  | cons i is ih=>cases good:BinarySATVerifier.accepts x (draws i).val <;> simp [scan,good,ih]

private theorem scan_trials (x : Word) (draws : Fin q→pool x) (is : List (Fin q)) :
    (scan x draws is).trials ≤ is.length ∧ ((scan x draws is).answer=none → (scan x draws is).trials=is.length) := by
  induction is with
  | nil=>simp [scan]
  | cons i is ih=>
    cases good:BinarySATVerifier.accepts x (draws i).val with
    | false=>simpa [scan,good] using ih
    | true=>simp [scan,good]

theorem trials (k : ℕ) (x : Word) (draws : Fin q→pool x) :
    (report k x draws).trials≤q ∧ (run k x draws=none → (report k x draws).trials=q) := by
  cases found:recover k x with
  | none=>simpa [report,run,found] using scan_trials x draws (List.finRange q)
  | some w=>simp [report,run,found]

theorem no_trials_after_hit (k : ℕ) (x w : Word) (draws : Fin q→pool x) (hit : recover k x=some w) :
    (report k x draws).trials=0 := by simp [report,hit]

private theorem miss_iff (k : ℕ) (x : Word) (draws : Fin q→pool x) (miss : recover k x=none) :
    run k x draws=none ↔ ∀i,BinarySATVerifier.accepts x (draws i).val=false := by
  simp [run,report,miss,scan_none]

abbrev Failures (k : ℕ) (x : Word) (q : ℕ) := {draws : Fin q→pool x // run k x draws=none}

private def failures (k : ℕ) (x : Word) (q : ℕ) (miss : recover k x=none) :
    Failures k x q ≃ (Fin q → rejected x) where
  toFun z i:=⟨(z.val i).val,Finset.mem_filter.mpr ⟨(z.val i).property,((miss_iff k x z.val miss).mp z.property i)⟩⟩
  invFun s:=⟨fun i=>⟨(s i).val,(Finset.mem_filter.mp (s i).property).1⟩,
    (miss_iff k x _ miss).mpr (fun i=>(Finset.mem_filter.mp (s i).property).2)⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem failure_count (k : ℕ) (x : Word) (q : ℕ) : Nat.card (Failures k x q)=
    if (recover k x).isSome then 0 else (2^h x-Nat.card (Fiber x true))^q := by
  cases found:recover k x with
  | none=>
    rw [Nat.card_congr (failures k x q found)]
    have parts:=VerifierMaskHybrid.rejected_card x
    simp [Nat.card_eq_fintype_card,Fintype.card_fun,show (rejected x).card=2^h x-Nat.card (Fiber x true) by omega]
  | some w=>
    haveI : IsEmpty (Failures k x q):=⟨fun z=>by have fail:=z.property; simp [run,report,found] at fail⟩
    simp

theorem mass_after_miss (k : ℕ) (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) (miss : recover k x=none) :
    2^(k+2)-1≤Nat.card (Fiber x true) := by
  by_contra! small
  have hit:=(VerifierMaskHornSelect.small_fiber k x small).mpr yes
  simp [miss] at hit

/-- If q times the guaranteed number of accepted words covers u complete
pools, the failed fraction is at most 1/(u+1). Sampling is independent
with replacement, allowing the same private word on successive draws. -/
theorem failure_fraction (k : ℕ) (x : Word) (q u : ℕ) (positive : 0<u)
    (yes : HistoryCNF.binarySATLanguage x=true) (budget : u*2^h x≤q*(2^(k+2)-1)) :
    (u+1)*Nat.card (Failures k x q)≤Nat.card (Fin q→pool x) := by
  rw [failure_count,VerifierMaskHybrid.total_count]
  cases found:recover k x with
  | some w=>simp
  | none=>
    let b:=(rejected x).card
    let m:=Nat.card (Fiber x true)
    have parts:b+m=2^h x := VerifierMaskHybrid.rejected_card x
    have cap:u*2^h x≤q*m := budget.trans (Nat.mul_le_mul_left q (mass_after_miss k x yes found))
    have remainder:2^h x-m=b := by omega
    change (u+1)*(2^h x-m)^q≤_
    rw [remainder,←parts]
    cases q with
    | zero=>
      have pos:0<u*2^h x := Nat.mul_pos positive (Nat.two_pow_pos _)
      simp at cap
      omega
    | succ r=>
      have share:u*b≤(r+1)*m := (Nat.mul_le_mul_left u (by omega : b≤2^h x)).trans cap
      calc
        _ = b^(r+1)+(u*b)*b^r := by ring
        _ ≤ b^(r+1)+((r+1)*m)*b^r := Nat.add_le_add_left (Nat.mul_le_mul_right _ share) _
        _ ≤ _ := two_terms b m r

theorem half (k : ℕ) (x : Word) (q : ℕ) (yes : HistoryCNF.binarySATLanguage x=true)
    (budget : 2^h x≤q*(2^(k+2)-1)) : 2*Nat.card (Failures k x q)≤Nat.card (Fin q→pool x) := by
  apply failure_fraction k x q 1 (by decide) yes
  simpa using budget

end PhysicalPnp.VerifierMaskHornHybrid
