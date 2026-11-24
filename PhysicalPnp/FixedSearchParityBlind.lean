import PhysicalPnp.ClauseOverlapLadderChain
import Mathlib.Data.List.FinRange

/-! A deterministic adaptive inspection of a binary word reports its answer
and the coordinates it read. Changing only the unread coordinates preserves
this record. Pairing each incomplete input with a single unread-bit flip
therefore counts its parity errors exactly. -/
namespace PhysicalPnp.FixedSearch.ParityBlind

open ClauseOverlapLadder (total toggle total_toggle)

abbrev Sign (n : ℕ) := Fin n → Bool

structure Reader (n : ℕ) where
  seen : Sign n → Finset (Fin n)
  reply : Sign n → Bool
  stable : ∀x y, (∀i∈seen x,y i=x i) → seen y=seen x ∧ reply y=reply x

def incomplete (R : Reader n) : Finset (Sign n) := Finset.univ.filter (fun x=>R.seen x≠Finset.univ)
def errors (R : Reader n) : Finset (Sign n) := Finset.univ.filter (fun x=>R.reply x≠total x)

/-- The first missing coordinate can be chosen from the reported set alone. -/
def missing (s : Finset (Fin n)) := (List.finRange n).find? (fun i=>decide (i∉s))

theorem missing_none (s : Finset (Fin n)) : missing s=none ↔ s=Finset.univ := by
  simp [missing,List.find?_eq_none,Finset.eq_univ_iff_forall]

private theorem absent {s : Finset (Fin n)} {i : Fin n} (hit : missing s=some i) : i∉s :=
  of_decide_eq_true (List.find?_some (p:=fun j=>decide (j∉s)) (l:=List.finRange n) hit)

private def flipMissing (s : Finset (Fin n)) (x : Sign n) : Sign n :=
  match missing s with
  | none => x
  | some i => toggle x i

def mate (R : Reader n) (x : Sign n) := flipMissing (R.seen x) x

theorem mate_agrees (R : Reader n) (x : Sign n) (i : Fin n) (seen : i∈R.seen x) : mate R x i=x i := by
  cases h : missing (R.seen x) with
  | none => simp [mate,flipMissing,h]
  | some j =>
    have ne : i≠j := fun same=>absent h (same ▸ seen)
    simp [mate,flipMissing,h,toggle,ne]

theorem mate_record (R : Reader n) (x : Sign n) :
    R.seen (mate R x)=R.seen x ∧ R.reply (mate R x)=R.reply x :=
  R.stable x (mate R x) (mate_agrees R x)

private theorem flip_twice (s : Finset (Fin n)) (x : Sign n) : flipMissing s (flipMissing s x)=x := by
  cases h : missing s with
  | none => simp [flipMissing,h]
  | some i =>
    funext j
    by_cases hit : j=i <;> simp [flipMissing,h,toggle,hit]

theorem mate_twice (R : Reader n) (x : Sign n) : mate R (mate R x)=x := by
  change flipMissing (R.seen (mate R x)) (flipMissing (R.seen x) x)=x
  rw [(mate_record R x).1,flip_twice]

theorem mate_parity (R : Reader n) (x : Sign n) (short : R.seen x≠Finset.univ) :
    total (mate R x) = !total x := by
  cases h : missing (R.seen x) with
  | none => exact False.elim (short ((missing_none _).mp h))
  | some j => simp only [mate,flipMissing,h,total_toggle]

/-- Conditional balance on any set of incomplete inputs closed under the
pairing. This permits conditioning on a supplied observation transcript. -/
theorem balanced_on (R : Reader n) (s : Finset (Sign n)) (short : ∀x∈s,R.seen x≠Finset.univ)
    (closed : ∀x∈s,mate R x∈s) :
    (s.filter (fun x=>R.reply x≠total x)).card = (s.filter (fun x=>R.reply x=total x)).card := by
  have swap (x : Sign n) (hx : x∈s) :
      (R.reply (mate R x)=total (mate R x)) ↔ R.reply x≠total x := by
    rw [(mate_record R x).2,mate_parity R x (short x hx)]
    cases R.reply x <;> cases total x <;> decide
  refine Finset.card_bij' (fun x _=>mate R x) (fun y _=>mate R y) ?_ ?_
    (fun x _=>mate_twice R x) (fun y _=>mate_twice R y)
  · intro x hx
    obtain ⟨hs,wrong⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨closed x hs,(swap x hs).mpr wrong⟩
  · intro y hy
    obtain ⟨hs,correct⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨closed y hs,fun eq=>(swap y hs).mp eq correct⟩

theorem half_on (R : Reader n) (s : Finset (Sign n)) (short : ∀x∈s,R.seen x≠Finset.univ)
    (closed : ∀x∈s,mate R x∈s) :
    2*(s.filter (fun x=>R.reply x≠total x)).card = s.card := by
  have counts := balanced_on R s short closed
  have halves := Finset.filter_card_add_filter_neg_card_eq_card (s:=s) (fun x=>R.reply x=total x)
  rw [←counts] at halves
  rw [Nat.two_mul]
  exact halves

theorem incomplete_exact (R : Reader n) :
    2*((incomplete R).filter (fun x=>R.reply x≠total x)).card = (incomplete R).card := by
  apply half_on
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mate_record R x).1 ▸ (Finset.mem_filter.mp hx).2⟩

theorem error_bound (R : Reader n) : (incomplete R).card ≤ 2*(errors R).card := by
  rw [←incomplete_exact R]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card
    (fun _ hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩))

theorem all_miss (R : Reader n) (never : ∀x,R.seen x≠Finset.univ) : 2*(errors R).card=2^n := by
  have covered : incomplete R=Finset.univ := by ext x; simp [incomplete,never]
  simpa only [covered,errors,Finset.card_univ,Sign,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using incomplete_exact R

theorem all_miss_of_card (R : Reader n) (sparse : ∀x,(R.seen x).card<n) : 2*(errors R).card=2^n := by
  apply all_miss R
  intro x full
  have low := sparse x
  simp [full] at low

end PhysicalPnp.FixedSearch.ParityBlind
