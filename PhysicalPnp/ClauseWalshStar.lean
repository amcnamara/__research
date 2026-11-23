import PhysicalPnp.ClauseWalsh
import PhysicalPnp.ClauseParityEnergy

/-! A connected public width-two family. Each leaf has a single all-positive
OR clause with the shared hub. One hub bit satisfies all clauses, but the
canonical Walsh expansion contains a singleton and a pair per leaf. -/

namespace PhysicalPnp.ClauseWalshStar

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseWalsh (Term Terms parity character evaluate table coeff)
open ClauseParityEnergy (supports moving)
open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

def hub (b : ℕ) : Fin (b+1) := 0
def arm (i : Fin b) : CNF.Clause (Fin (b+1)) := [(hub b,true),(i.succ,true)]
def formula (b : ℕ) : Formula (b+1) := List.ofFn (fun i : Fin b=>arm i)
def pair (i : Fin b) : Finset (Fin (b+1)) := {hub b,i.succ}
def leaves (b : ℕ) : List (Finset (Fin (b+1))) := List.ofFn (fun i : Fin b=>{i.succ})
def pairs (b : ℕ) := List.ofFn (fun i : Fin b=>pair i)
def keys (b : ℕ) := leaves b++pairs b
def unitRecords (ss : List (Finset (Fin n))) : Terms n := ss.map (fun s=>(s,1))
def template (b : ℕ) : Terms (b+1) := (∅,(b:ℤ))::({hub b},(b:ℤ))::unitRecords (keys b)

theorem pair_card (i : Fin b) : (pair i).card=2 := by
  simp [pair,hub,Ne.symm (Fin.succ_ne_zero i)]

theorem pair_parity (i : Fin b) (x : Fin (b+1)→Bool) :
    parity (pair i) x=(x (hub b)).xor (x i.succ) := by
  rw [pair,ClauseWalsh.parity_insert _ _ (by simp [hub,Ne.symm (Fin.succ_ne_zero i)]),
    ClauseWalsh.parity_singleton]

theorem clause_count (b : ℕ) : (formula b).length=b := List.length_ofFn

theorem width (b : ℕ) (nonempty : 0<b) : ClauseWalsh.width (formula b)=2 := by
  apply Nat.le_antisymm
  · apply ClauseWalsh.width_le
    intro c mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact Nat.le_refl _
  · let i : Fin b := ⟨0,nonempty⟩
    exact ClauseWalsh.width_spec (formula b) (arm i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem scale (b : ℕ) (nonempty : 0<b) : ClauseWalsh.scale (formula b)=4 := by
  rw [ClauseWalsh.scale,width b nonempty]; decide

theorem sat_iff (b : ℕ) (x : Fin (b+1)→Bool) :
    (formula b).eval x=true ↔ x (hub b)=true ∨ ∀ i : Fin b,x i.succ=true := by
  simp only [formula,CNF.eval,List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  cases h : x (hub b) <;> simp [arm,CNF.Clause.eval,h]

private theorem units_eval (x : Fin n→Bool) (ss : List (Finset (Fin n))) :
    evaluate x (unitRecords ss)=(ss.map (fun s=>character s x)).sum := by
  simp [evaluate,unitRecords,List.map_map,Function.comp_def]

private theorem arm_violations (i : Fin b) (x : Fin (b+1)→Bool) :
    (4:ℤ)*(if (arm i).eval x then 0 else 1)=
      1+character {hub b} x+character {i.succ} x+character (pair i) x := by
  cases h : x (hub b) <;> cases k : x i.succ <;>
    simp [arm,CNF.Clause.eval,character,pair_parity,h,k]

theorem template_exact (b : ℕ) (x : Fin (b+1)→Bool) :
    evaluate x (template b)=4*(EqualityChainCut.violations (formula b) x:ℤ) := by
  have tally (F : Formula (b+1)) :
      (EqualityChainCut.violations F x:ℤ)=(F.map (fun c=>if c.eval x then (0:ℤ) else 1)).sum := by
    induction F with
    | nil => rfl
    | cons c F ih => cases h : c.eval x <;> simp [EqualityChainCut.violations,h] at ih ⊢ <;> omega
  have hsum : (4:ℤ)*(EqualityChainCut.violations (formula b) x:ℤ)=
      ∑ i : Fin b, 4*(if (arm i).eval x then 0 else 1) := by
    rw [tally,formula,List.map_ofFn,List.sum_ofFn,Finset.mul_sum]
    rfl
  rw [hsum]
  simp_rw [arm_violations]
  rw [template,ClauseWalsh.evaluate_cons,ClauseWalsh.evaluate_cons,ClauseWalsh.character_empty,mul_one,
    units_eval,keys,List.map_append,List.sum_append,leaves,pairs,List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Function.comp_def,mul_one]
  ring

theorem template_coeff (b : ℕ) (nonempty : 0<b) (s : Finset (Fin (b+1))) :
    coeff (table (formula b)) s=coeff (template b) s :=
  ClauseWalsh.coefficients_unique _ _ (fun x=>by rw [ClauseWalsh.table_exact,scale b nonempty,template_exact]) s

theorem key_kind (s : Finset (Fin (b+1))) :
    s∈keys b ↔ (∃ i : Fin b,{i.succ}=s) ∨ ∃ i : Fin b,pair i=s := by
  simp only [keys,List.mem_append,leaves,pairs,List.mem_ofFn]

theorem key_nonempty (s : Finset (Fin (b+1))) (mem : s∈keys b) : s≠∅ := by
  rcases (key_kind s).mp mem with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Finset.singleton_ne_empty _
  · simp [pair]

private theorem pair_injective (b : ℕ) : Function.Injective (pair (b:=b)) := by
  intro i j eq
  have mem : i.succ∈pair j := eq ▸ (by simp [pair] : i.succ∈pair i)
  simpa [pair,hub,Fin.succ_ne_zero] using mem

private theorem keys_distinct (b : ℕ) : (keys b).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_ofFn_ofInjective (Finset.singleton_injective.comp (Fin.succ_injective b)),
    List.nodup_ofFn_ofInjective (pair_injective b),?_⟩
  intro s small big
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp small
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp big
  have counts := congrArg Finset.card eq
  simp [pair_card] at counts

private theorem hub_not_key (b : ℕ) : {hub b}∉keys b := by
  intro h
  rcases (key_kind _).mp h with ⟨i,eq⟩|⟨i,eq⟩
  · exact Fin.succ_ne_zero i (Finset.singleton_injective eq)
  · have counts := congrArg Finset.card eq
    simp [pair_card] at counts

private theorem template_keys (b : ℕ) :
    (template b).map Prod.fst=∅::{hub b}::keys b := by
  simp [template,unitRecords,List.map_map,Function.comp_def]

private theorem distinct (b : ℕ) : ((template b).map Prod.fst).Nodup := by
  rw [template_keys,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,hub_not_key b,keys_distinct b⟩
  intro mem
  rcases List.mem_cons.mp mem with eq|more
  · exact Finset.singleton_ne_empty _ eq.symm
  · exact key_nonempty ∅ more rfl

private theorem positive (b : ℕ) (nonempty : 0<b) (t : Term (b+1)) (mem : t∈template b) : 0<t.2 := by
  rcases List.mem_cons.mp mem with rfl|mem
  · change (0:ℤ)<b
    exact_mod_cast nonempty
  rcases List.mem_cons.mp mem with rfl|mem
  · change (0:ℤ)<b
    exact_mod_cast nonempty
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  exact zero_lt_one

private theorem lookup {ts : Terms n} (nd : (ts.map Prod.fst).Nodup) (t : Term n) (h : t∈ts) :
    coeff ts t.1=t.2 := by
  induction ts with
  | nil => contradiction
  | cons p ts ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl|mem
    · simp [coeff,ClauseEnergyPolynomial.coeff,coeff_absent _ _ fresh]
    · have ne : p.1≠t.1 := fun eq=>fresh (eq ▸ List.mem_map_of_mem (f:=Prod.fst) mem)
      change (if p.1=t.1 then p.2 else 0)+coeff ts t.1=t.2
      rw [if_neg ne,zero_add,ih tail mem]

/-- The exact signed records up to the collector's order. In particular the
hub coefficient is b, and every leaf and every hub--leaf pair has unit weight. -/
theorem table_perm (b : ℕ) (nonempty : 0<b) : (table (formula b)).Perm (template b) := by
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (ClauseWalsh.distinct_supports _))
    (List.Nodup.of_map _ (distinct b))).mpr
  rintro ⟨s,z⟩
  change _ ↔ (s,z)∈template b
  rw [ClauseWalsh.table_mem]
  have equal : ClauseEnergyPolynomial.coeff (ClauseWalsh.raw (formula b)) s=coeff (template b) s := by
    simpa only [ClauseWalsh.table,ClauseWalsh.coeff,ClauseEnergyPolynomial.collect_coeff] using template_coeff b nonempty s
  rw [equal]
  constructor
  · rintro ⟨e,nz⟩
    have found : s∈(template b).map Prod.fst := by
      by_contra missing
      exact nz (e.symm.trans (coeff_absent _ _ missing))
    obtain ⟨⟨_,v⟩,mem,rfl⟩ := List.mem_map.mp found
    obtain rfl : v=z := (lookup (distinct b) _ mem).symm.trans e
    exact mem
  · intro mem
    exact ⟨lookup (distinct b) _ mem,(positive b nonempty _ mem).ne'⟩

end PhysicalPnp.ClauseWalshStar
