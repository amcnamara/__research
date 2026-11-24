import PhysicalPnp.ClauseThermalPinReconstruction
import PhysicalPnp.ClauseWalshTemplateMinimal

/-!
# Experimental settings and reconstruction work

Each support is acquired exactly once. The decoder reuses the measured list.
The metered implementation below counts every list-record inspection used to
find a response, including unsuccessful searches. Each cubic coefficient
takes 26 lookups. Each support comparison examines sets of at most three names
on the acquired data.
-/

namespace PhysicalPnp.ClauseThermalPinReconstruction

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost)
open ClauseWalshTemplate (slots)
open private proper_subset from PhysicalPnp.ClauseThermalPinReconstruction

theorem settings (read : Support n→ℚ) :
    ((acquire read).map Prod.fst).Nodup ∧
    (acquire read).length=1+n+n.choose 2+n.choose 3 ∧ (acquire read).length≤(n+1)^3 := by
  simpa [acquire,Function.comp_def] using And.intro (ClauseWalshTemplate.slots_nodup n)
    (And.intro (ClauseWalshTemplate.slots_exact n) (ClauseWalshTemplate.slots_bound n))

theorem settings_hundred (read : Support 100→ℚ) : (acquire read).length=166751 :=
  (settings read).2.1.trans (by decide)

/-- Return a stored reading and its number of inspected records. -/
def search (s : Support n) : Readings n → ℚ×ℕ
  | [] => (0,0)
  | (t,v)::xs => if s=t then (v,1) else let tail := search s xs; (tail.1,tail.2+1)

theorem search_eq (s : Support n) (data : Readings n) :
    (search s data).1=lookup s data ∧ (search s data).2≤data.length := by
  induction data with
  | nil => simp [search,lookup]
  | cons p xs ih => by_cases eq : s=p.1 <;> simp_all [search,lookup]

/-- Recovered coefficient, number of lookups, number of inspected stored records. -/
abbrev Result := ℤ × ℕ × ℕ

def report (data : Readings n) : ℕ → Support n → Result
  | 0,s => let here := search s data; (ticks here.1,1,here.2)
  | k+1,s =>
    let here := search s data
    let prior := ∑ t ∈ s.powerset.erase s, report data k t
    (ticks here.1-prior.1,1+prior.2.1,here.2+prior.2.2)

def lookups : ℕ→ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 6
  | _+3 => 26

private theorem lookup_step (s : Support n) (small : s.card≤3) :
    1 + ∑ t ∈ s.powerset.erase s, lookups t.card = lookups s.card := by
  have full := Finset.sum_erase_add s.powerset (fun t => lookups t.card)
    (Finset.mem_powerset.mpr (Finset.Subset.rfl : s⊆s))
  rw [Finset.sum_powerset s] at full
  simp_rw [Finset.sum_powersetCard _ s lookups] at full
  let rest := ∑ t ∈ s.powerset.erase s, lookups t.card
  change rest+lookups s.card=_ at full
  change 1+rest=_
  generalize h : s.card=m at full small ⊢
  interval_cases m <;> norm_num [lookups,Finset.sum_range_succ] at full ⊢ <;> omega

private theorem left_sum {β γ : Type} [AddCommMonoid β] [AddCommMonoid γ]
    (s : Finset α) (f : α→β×γ) : (∑ i∈s,f i).1=∑ i∈s,(f i).1 :=
  map_sum (AddMonoidHom.fst β γ) f s

private theorem right_sum {β γ : Type} [AddCommMonoid β] [AddCommMonoid γ]
    (s : Finset α) (f : α→β×γ) : (∑ i∈s,f i).2=∑ i∈s,(f i).2 :=
  map_sum (AddMonoidHom.snd β γ) f s

theorem report_eq (data : Readings n) (k : ℕ) (s : Support n)
    (small : s.card≤3) (fuel : s.card≤k) :
    (report data k s).1=invert (fun t => ticks (lookup t data)) k s ∧
    (report data k s).2.1=lookups s.card ∧
    (report data k s).2.2≤data.length*lookups s.card := by
  induction k generalizing s with
  | zero =>
    have eq : s.card=0 := by omega
    simp [report,invert,eq,lookups,(search_eq s data).1,(search_eq s data).2]
  | succ k ih =>
    have rec (t : Support n) (ht : t∈s.powerset.erase s) := ih t
      (by have := proper_subset ht; omega) (by have := proper_subset ht; omega)
    have first := Finset.sum_congr rfl (fun t (ht : t∈s.powerset.erase s) => (rec t ht).1)
    have calls := Finset.sum_congr rfl (fun t (ht : t∈s.powerset.erase s) => (rec t ht).2.1)
    have scans := Finset.sum_le_sum (fun t (ht : t∈s.powerset.erase s) => (rec t ht).2.2)
    simp only [report,invert,left_sum,right_sum,(search_eq s data).1,first,calls,lookup_step s small,true_and]
    calc
      _ ≤ data.length + ∑ t ∈ s.powerset.erase s, data.length*lookups t.card :=
        Nat.add_le_add (search_eq s data).2 scans
      _ = _ := by rw [←Finset.mul_sum,←lookup_step s small,Nat.mul_add,Nat.mul_one]

/-- Materialized coefficient table and one pair of counters per support. -/
def measured (data : Readings n) :=
  (slots n).map fun s => (s,report data 3 s)

theorem measured_table (data : Readings n) :
    (measured data).map (fun r => (r.1,r.2.1))=reconstruct data := by
  rw [measured,List.map_map]
  apply List.map_congr_left
  intro s hs
  have small := (ClauseWalshTemplate.mem_slots s).mp hs
  exact congrArg (fun v => (s,v)) (report_eq data 3 s small small).1

theorem measured_work (data : Readings n) :
    ((measured data).map (fun r => r.2.2.1)).sum≤26*(slots n).length ∧
    ((measured data).map (fun r => r.2.2.2)).sum≤26*data.length*(slots n).length := by
  have holds (s : Support n) (h : s∈slots n) := report_eq data 3 s
    ((ClauseWalshTemplate.mem_slots s).mp h) ((ClauseWalshTemplate.mem_slots s).mp h)
  have cap (s : Support n) (h : s∈slots n) : lookups s.card≤26 := by
    have small := (ClauseWalshTemplate.mem_slots s).mp h
    generalize e : s.card=k at small ⊢
    interval_cases k <;> decide
  have calls := List.sum_le_sum (fun s (h : s∈slots n) => ((holds s h).2.1).le.trans (cap s h))
  have scans := List.sum_le_sum (fun s (h : s∈slots n) =>
    (holds s h).2.2.trans (Nat.mul_le_mul_left data.length (cap s h)))
  simpa [measured,List.map_map,Function.comp_def,Nat.mul_comm,Nat.mul_left_comm] using And.intro calls scans

/-- Two different energies must differ on one all-false setting by at least
one eighth, including files with shorter rows, tautologies or repeated names. -/
theorem anchored_separation (F G : Formula n) (fw : WidthAtMost F 3) (gw : WidthAtMost G 3)
    (different : ∃ x, EqualityChainCut.violations F x≠EqualityChainCut.violations G x) :
    ∃ s : Support n, s.card≤3 ∧ 1/8≤|reading F s-reading G s| := by
  by_contra! close
  let mid (s : Support n) := (reading F s+reading G s)/2
  have bounds (s : Support n) (h : s.card≤3) :
      |mid s-reading F s|<1/16 ∧ |mid s-reading G s|<1/16 := by
    obtain ⟨lo,hi⟩ := abs_lt.mp (close s h)
    dsimp [mid]
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  obtain ⟨x,apart⟩ := different
  exact apart ((energy_eq F fw mid (fun s h => (bounds s h).1) x).symm.trans
    (energy_eq G gw mid (fun s h => (bounds s h).2) x))

end PhysicalPnp.ClauseThermalPinReconstruction
