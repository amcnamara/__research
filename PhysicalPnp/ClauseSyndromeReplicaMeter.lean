import PhysicalPnp.ClauseSyndromeReplicaResidue
import PhysicalPnp.ClauseSyndromeReplicaPrimeBudget
import Mathlib.Data.Nat.ChineseRemainder

/-! A bounded schedule of prime replica measurements. One bit per measurement
suffices for existence. The full, small residues recover the exact count. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Meter

open PrimeBudget
open scoped BigOperators Function

def schedule (m : ℕ) := (selected m).sort (·≤·)

@[simp] theorem mem_schedule (m p : ℕ) : p∈schedule m ↔ p∈selected m := Finset.mem_sort ..

@[simp] theorem size (m : ℕ) : (schedule m).length=m+1 := by simp [schedule,selected_card]

theorem parameters (m p : ℕ) (hp : p∈schedule m) : p.Prime ∧ 2<p ∧ p≤bound m :=
  (mem_primes ..).mp (selected_subset m ((mem_schedule ..).mp hp))

private theorem coprime (m : ℕ) : (schedule m).Pairwise (Nat.Coprime on id) :=
  ((selected m).sort_nodup (·≤·)).pairwise_of_forall_ne fun a ha b hb ne=>
    (Nat.coprime_primes (parameters m a ha).1 (parameters m b hb).1).mpr ne

private theorem room (m : ℕ) : 3^m<((schedule m).map id).prod := by
  have perm:=((selected m).sort_perm_toList (·≤·)).prod_eq
  simpa [schedule,List.map_id,perm,Finset.prod_toList] using selected_product m

/-- Read each scheduled residue and apply the constructive Chinese remainder theorem. -/
def recover (m : ℕ) (read : ℕ→ℕ) : ℕ :=
  (Nat.chineseRemainderOfList read id (schedule m) (coprime m)).val

theorem exact_count (cs : List (Cell r)) (t : Signal r) (read : ℕ→ℕ)
    (valid : ∀p∈schedule cs.length,read p=count (copies cs p) t%p) :
    recover cs.length read=count cs t := by
  have congruence (p : ℕ) (hp : p∈schedule cs.length) : count cs t ≡ read p [MOD id p] := by
    obtain ⟨pr,odd,_⟩:=parameters _ _ hp
    rw [valid p hp,prime_residue cs t p pr odd]
    exact (Nat.mod_modEq _ _).symm
  have eq:=Nat.chineseRemainderOfList_modEq_unique read id (schedule cs.length) (coprime _) congruence
  exact (eq.eq_of_lt_of_lt ((count_bound cs t).trans_lt (room _))
    (Nat.chineseRemainderOfList_lt_prod read id _ (coprime _) (fun p hp=>(parameters _ _ hp).1.ne_zero))).symm

def detect (m : ℕ) (bit : ℕ→Bool) := (schedule m).any bit

theorem exists_iff (cs : List (Cell r)) (t : Signal r) (bit : ℕ→Bool)
    (valid : ∀p∈schedule cs.length,bit p=true ↔ count (copies cs p) t%p≠0) :
    detect cs.length bit=true ↔ t∈outputs cs := by
  rw [detect,List.any_eq_true,←positive]
  constructor
  · rintro ⟨p,hp,yes⟩
    have nz:=(valid p hp).mp yes
    obtain ⟨pr,odd,_⟩:=parameters _ _ hp
    rw [prime_residue cs t p pr odd] at nz
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at nz
  · intro yes
    by_contra! no
    have all (p : ℕ) (hp : p∈selected cs.length) : p∣count cs t := by
      have mem:=(mem_schedule ..).mpr hp
      have h:=no p mem
      have zero : count (copies cs p) t%p=0 := by
        by_contra nz
        have:= (valid p mem).mpr nz
        simp_all
      obtain ⟨pr,odd,_⟩:=parameters _ _ mem
      exact Nat.dvd_of_mod_eq_zero ((prime_residue cs t p pr odd).symm.trans zero)
    have div:=Finset.prod_primes_dvd (count cs t)
      (fun p hp=>((mem_primes ..).mp (selected_subset cs.length hp)).1.prime) all
    exact (not_lt_of_ge ((Nat.le_of_dvd yes div).trans (count_bound cs t))) (selected_product cs.length)

end PhysicalPnp.ClauseSyndrome.Replica.Meter
