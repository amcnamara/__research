import PhysicalPnp.VerifierMaskSlotSuperposition

/-! Combine bounded deterministic repair with independent uniform sign-slot
trials on the same raw file. Count actual histories and return a checked
mask. The sample source is given explicitly as independent supplied draws. -/
namespace PhysicalPnp.VerifierMaskHybrid

open VerifierMaskSlots (slots masks candidates)
open VerifierMaskSlotSuperposition (h)
open VerifierProjectionLine (Fiber)

def pool (x : Word) := (masks (slots .top x)).toFinset
def rejected (x : Word) := (pool x).filter (fun w => BinarySATVerifier.accepts x w=false)

def run (t : ℕ) (x : Word) (draws : Fin q → pool x) : Option Word :=
  match VerifierMaskBoundedRepair.recover t x with
  | some w => some w
  | none => (List.ofFn (fun i => (draws i).val)).find? (BinarySATVerifier.accepts x)

theorem sound (t : ℕ) (x w : Word) (draws : Fin q → pool x) (ok : run t x draws=some w) :
    BinarySATVerifier.accepts x w=true := by
  cases found : VerifierMaskBoundedRepair.recover t x with
  | some a =>
    have same : a=w := by simpa [run,found] using ok
    exact same ▸ VerifierMaskBoundedRepair.recover_sound t x a found
  | none =>
    have foundSample : (List.ofFn (fun i => (draws i).val)).find? (BinarySATVerifier.accepts x)=some w := by
      simpa [run,found] using ok
    exact List.find?_some foundSample

theorem pool_card (x : Word) : (pool x).card=2^(h x) := by
  rw [pool,List.toFinset_card_of_nodup (VerifierMaskSlots.masks_nodup _),VerifierMaskSlots.length_masks]
  rfl

theorem rejected_card (x : Word) : (rejected x).card+Nat.card (Fiber x true)=2^(h x) := by
  have accepts : (pool x).filter (fun w => BinarySATVerifier.accepts x w=true) = (candidates x).toFinset := by
    ext w
    simp [pool,candidates]
  have parts := Finset.filter_card_add_filter_neg_card_eq_card (s:=pool x) (fun w => BinarySATVerifier.accepts x w=true)
  rw [accepts,List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup x),pool_card] at parts
  simpa [rejected,VerifierMaskEntropy.card_fiber,Nat.add_comm] using parts

private theorem miss_iff (t : ℕ) (x : Word) (draws : Fin q → pool x)
    (miss : VerifierMaskBoundedRepair.recover t x=none) :
    run t x draws=none ↔ ∀i,BinarySATVerifier.accepts x (draws i).val=false := by
  simp [run,miss,List.find?_eq_none,List.mem_ofFn]

abbrev Failures (t : ℕ) (x : Word) (q : ℕ) := { draws : Fin q → pool x // run t x draws=none }

private def failureEquiv (t : ℕ) (x : Word) (q : ℕ) (miss : VerifierMaskBoundedRepair.recover t x=none) :
    Failures t x q ≃ (Fin q → rejected x) where
  toFun z i := ⟨(z.val i).val,Finset.mem_filter.mpr ⟨(z.val i).property,((miss_iff t x z.val miss).mp z.property i)⟩⟩
  invFun y := ⟨fun i => ⟨(y i).val,(Finset.mem_filter.mp (y i).property).1⟩,
    (miss_iff t x _ miss).mpr (fun i => (Finset.mem_filter.mp (y i).property).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- This counts histories with independent repetition, so repeated occurrences
of the same rejected private word in different trials are included. -/
theorem failure_count (t : ℕ) (x : Word) (q : ℕ) :
    Nat.card (Failures t x q) = if (VerifierMaskBoundedRepair.recover t x).isSome then 0
      else (2^(h x)-Nat.card (Fiber x true))^q := by
  cases found : VerifierMaskBoundedRepair.recover t x with
  | none =>
    rw [Nat.card_congr (failureEquiv t x q found)]
    have size := rejected_card x
    simp [Nat.card_eq_fintype_card,Fintype.card_fun,show (rejected x).card=2^(h x)-Nat.card (Fiber x true) by omega]
  | some w =>
    haveI : IsEmpty (Failures t x q) := ⟨fun z => by have no := z.property; simp [run,found] at no⟩
    simp

theorem total_count (x : Word) (q : ℕ) : Nat.card (Fin q → pool x)=(2^(h x))^q := by
  simp [Nat.card_eq_fintype_card,Fintype.card_fun,pool_card]

private theorem two_terms (b m r : ℕ) : b^(r+1)+(r+1)*m*b^r ≤ (b+m)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ b^(r+2)+(r+2)*m*b^(r+1)+(r+1)*m^2*b^r := Nat.le_add_right _ _
      _ = (b^(r+1)+(r+1)*m*b^r)*(b+m) := by ring
      _ ≤ _ := by rw [pow_succ (b+m) (r+1)]; exact Nat.mul_le_mul_right _ ih

/-- On a satisfiable file, depth t plus q independent slot samples returns
a witness on at least half the histories once q * 3^(t+1) covers 2^h.
On a no file the soundness proof rules out all positive outcomes. -/
theorem half (t : ℕ) (x : Word) (q : ℕ) (yes : HistoryCNF.binarySATLanguage x=true)
    (budget : 2^(h x)≤q*3^(t+1)) : 2*Nat.card (Failures t x q)≤Nat.card (Fin q → pool x) := by
  rw [failure_count,total_count]
  cases found : VerifierMaskBoundedRepair.recover t x with
  | some w => simp
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    let m := Nat.card (Fiber x true)
    let b := (rejected x).card
    have parts : b+m=2^(h x) := rejected_card x
    have enough : 3^(t+1)≤m := by
      by_contra! small
      have hit := (VerifierMaskBoundedRepair.small_fiber t x small).mpr yes
      simp [found] at hit
    have cap := budget.trans (Nat.mul_le_mul_left q enough)
    have free : 2^(h x)-m=b := by omega
    change 2*(2^(h x)-m)^q≤_
    rw [free,←parts]
    cases q with
    | zero =>
      have pos : 0<2^(h x) := Nat.pow_pos (by decide)
      simp at budget
    | succ r =>
      have bLe : b≤(r+1)*m := by omega
      have lower : b^(r+1)≤(r+1)*m*b^r := by rw [pow_succ']; exact Nat.mul_le_mul_right _ bLe
      exact (show 2*b^(r+1)≤b^(r+1)+(r+1)*m*b^r by omega).trans (two_terms b m r)

end PhysicalPnp.VerifierMaskHybrid
