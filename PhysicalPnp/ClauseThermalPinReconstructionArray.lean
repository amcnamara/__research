import PhysicalPnp.ClauseThermalPinReconstructionCost
import PhysicalPnp.ClauseTriplePins
import Mathlib.Data.List.Perm.Subperm

/-!
# Direct addressing for the false-pin reconstruction

Enumerate combinations of zero through three site names without generating
permutations. Store each rounded reading once in a flat array. Sorting at most
three names and padding with the reserved digit zero gives an injective address.
All subsequent subset inversions use indexed access to that array.
-/

namespace PhysicalPnp.ClauseThermalPinReconstruction.ArrayDecoder

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost)
open ClauseWalshTemplate (slots coefficient)
open ClauseTriplePins (positions)
open private proper_subset from PhysicalPnp.ClauseThermalPinReconstruction
open private left_sum right_sum lookup_step from PhysicalPnp.ClauseThermalPinReconstructionCost

def catalog (n : ℕ) : List (Support n) :=
  [0,1,2,3].flatMap (fun k => (positions n k).map Subtype.val)

theorem catalog_length (n : ℕ) : (catalog n).length=1+n+n.choose 2+n.choose 3 := by
  simp [catalog,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem catalog_mem (s : Support n) : s∈catalog n ↔ s.card≤3 := by
  simp only [catalog,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨k,h,⟨u,_,rfl⟩⟩
    have eq := u.property
    simp at h
    omega
  · intro h
    refine ⟨s.card,?_,⟨⟨s,rfl⟩,ClauseTriplePins.mem_positions _,rfl⟩⟩
    simp only [List.mem_cons,List.mem_singleton]; omega

theorem catalog_perm (n : ℕ) : (catalog n).Perm (slots n) := by
  apply List.Perm.symm
  apply ((ClauseWalshTemplate.slots_nodup n).subperm (fun _ h =>
    (catalog_mem _).mpr ((ClauseWalshTemplate.mem_slots _).mp h))).perm_of_length_le
  rw [catalog_length,ClauseWalshTemplate.slots_exact]

abbrev Digits (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)
def capacity (n : ℕ) : ℕ := (n+1)*((n+1)*(n+1))
abbrev Bank (n : ℕ) := Vector ℤ (capacity n)

private def flatten (n : ℕ) : Digits n ≃ Fin (capacity n) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def digits : List (Fin n) → Digits n
  | [] => (0,0,0)
  | [i] => (i.succ,0,0)
  | [i,j] => (i.succ,j.succ,0)
  | i::j::k::_ => (i.succ,j.succ,k.succ)

private def names (d : Digits n) : Support n :=
  ([d.1,d.2.1,d.2.2].filterMap (Fin.cases none some)).toFinset

private theorem names_digits (xs : List (Fin n)) (h : xs.length≤3) :
    names (digits xs)=xs.toFinset := by
  rcases xs with _|⟨i,_|⟨j,_|⟨k,_|⟨l,ls⟩⟩⟩⟩ <;> first | rfl | simp at h

def address (s : Support n) : Fin (capacity n) := flatten n (digits (s.sort (·≤·)))

theorem address_injective {s t : Support n} (hs : s.card≤3) (ht : t.card≤3)
    (eq : address s=address t) : s=t := by
  have same := congrArg names ((flatten n).injective eq)
  simpa only [names_digits (s.sort (·≤·)) (by simpa only [Finset.length_sort] using hs),
    names_digits (t.sort (·≤·)) (by simpa only [Finset.length_sort] using ht),Finset.sort_toFinset] using same

private def store (read : Support n→ℚ) (buf : Bank n) (s : Support n) : Bank n :=
  buf.set (address s).val (ticks (read s)) (address s).isLt

def sample (read : Support n→ℚ) : Bank n :=
  (catalog n).foldl (store read) (Vector.replicate (capacity n) 0)

private theorem fill (xs : List (Support n)) (small : ∀ s∈xs,s.card≤3) (buf : Bank n)
    (read : Support n→ℚ) (s : Support n) (hs : s.card≤3) :
    (xs.foldl (store read) buf)[(address s).val]=
      if s∈xs then ticks (read s) else buf[(address s).val] := by
  induction xs generalizing buf with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih (fun u hu => small u (List.mem_cons_of_mem _ hu))]
    by_cases old : s∈ts
    · simp [old]
    · have condition : (address t).val=(address s).val ↔ s=t := by
        constructor
        · intro eq
          exact (address_injective (small t List.mem_cons_self) hs (Fin.ext eq)).symm
        · rintro rfl; rfl
      by_cases eq : s=t
      · subst t; simp [old,store]
      · have ne := (not_congr condition).mpr eq
        simp [old,eq,store,ne,Ne.symm ne]

theorem sample_at (read : Support n→ℚ) (s : Support n) (hs : s.card≤3) :
    (sample read)[(address s).val]=ticks (read s) := by
  rw [sample,fill _ (fun t h => (catalog_mem t).mp h) _ _ _ hs,if_pos ((catalog_mem s).mpr hs)]

/-- The decoder accepts the materialized array and never remeasures the system. -/
def recover (buf : Bank n) : ClauseWalsh.Terms n :=
  (catalog n).map (fun s => (s,invert (fun t => buf[(address t).val]) 3 s))

theorem recover_perm (F : Formula n) (narrow : WidthAtMost F 3) (read : Support n→ℚ)
    (close : ∀ s : Support n,s.card≤3 → |read s-reading F s|<1/16) :
    (recover (sample read)).Perm (ClauseWalshTemplate.records F) := by
  have eq : recover (sample read)=(catalog n).map (fun s => (s,coefficient F s)) := by
    apply List.map_congr_left
    intro s mem
    have hs := (catalog_mem s).mp mem
    congr 1
    apply invert_correct _ _ _ 3 hs
    intro t sub
    have small := (Finset.card_le_card sub).trans hs
    rw [sample_at read t small]
    exact ticks_of_close (subset_sum F narrow t) (close t small)
  rw [eq]
  exact (catalog_perm n).map _

theorem energy_correct (F : Formula n) (narrow : WidthAtMost F 3) (read : Support n→ℚ)
    (close : ∀ s : Support n,s.card≤3 → |read s-reading F s|<1/16) (x : Fin n→Bool) :
    energy (recover (sample read)) x=EqualityChainCut.violations F x := by
  have eq := (recover_perm F narrow read close).map (fun t => t.2*ClauseWalsh.character t.1 x)
  rw [energy,show ClauseWalsh.evaluate x (recover (sample read))=ClauseWalsh.evaluate x
    (ClauseWalshTemplate.records F) from eq.sum_eq,ClauseWalshTemplate.exact F narrow]
  change (((8*EqualityChainCut.violations F x:ℕ):ℤ).toNat)/8=_
  rw [Int.toNat_natCast,Nat.mul_div_cancel_left _ (by decide : 0<8)]

theorem sample_layout (n : ℕ) : (catalog n).Nodup ∧ capacity n=(n+1)^3 :=
  ⟨(catalog_perm n).nodup_iff.mpr (ClauseWalshTemplate.slots_nodup n),by unfold capacity; ring⟩

/-- Run the same inversion and count array reads alongside the answer. -/
def indexed (buf : Bank n) : ℕ → Support n → ℤ×ℕ
  | 0,s => (buf[(address s).val],1)
  | k+1,s =>
    let prior := ∑ t ∈ s.powerset.erase s, indexed buf k t
    (buf[(address s).val]-prior.1,1+prior.2)

theorem indexed_eq (buf : Bank n) (k : ℕ) (s : Support n) (hs : s.card≤3) (hk : s.card≤k) :
    indexed buf k s = (invert (fun t => buf[(address t).val]) k s,lookups s.card) := by
  induction k generalizing s with
  | zero =>
    have eq : s.card=0 := by omega
    simp [indexed,invert,eq,lookups]
  | succ k ih =>
    have step (t : Support n) (h : t∈s.powerset.erase s) := ih t
      (by have := proper_subset h; omega) (by have := proper_subset h; omega)
    have first := Finset.sum_congr rfl (fun t (h : t∈s.powerset.erase s) => congrArg Prod.fst (step t h))
    have second := Finset.sum_congr rfl (fun t (h : t∈s.powerset.erase s) => congrArg Prod.snd (step t h))
    simp only [indexed,invert,left_sum,right_sum,first,second,lookup_step s hs]

def measured (buf : Bank n) := (catalog n).map (fun s => (s,indexed buf 3 s))

theorem measured_eq (buf : Bank n) :
    (measured buf).map (fun r => (r.1,r.2.1))=recover buf ∧
    ((measured buf).map (fun r => r.2.2)).sum≤26*(1+n+n.choose 2+n.choose 3) := by
  have result (s : Support n) (h : s∈catalog n) := indexed_eq buf 3 s ((catalog_mem s).mp h) ((catalog_mem s).mp h)
  constructor
  · simp only [measured,recover,List.map_map]
    apply List.map_congr_left
    intro s h
    exact congrArg (fun p : ℤ×ℕ => (s,p.1)) (result s h)
  · have cap (s : Support n) (h : s∈catalog n) : (indexed buf 3 s).2≤26 := by
      rw [result s h]
      change lookups s.card≤26
      have small := (catalog_mem s).mp h
      generalize e : s.card=j at small ⊢
      interval_cases j <;> decide
    simpa [measured,List.map_map,Function.comp_def,catalog_length,Nat.mul_comm] using List.sum_le_sum cap

theorem exact_lookups (buf : Bank n) :
    ((measured buf).map (fun r => r.2.2)).sum =
      1+2*n+6*n.choose 2+26*n.choose 3 := by
  have level (k : ℕ) : (((positions n k).map Subtype.val).map (fun s => lookups s.card)).sum =
      n.choose k * lookups k := by
    rw [List.map_map]
    have same : ((positions n k).map ((fun s : Support n => lookups s.card) ∘ Subtype.val)) =
        (positions n k).map (fun _ => lookups k) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,i.property]
    simp [same,Nat.mul_comm]
  calc
    _ = ((catalog n).map (fun s => lookups s.card)).sum := by
      apply congrArg List.sum
      rw [measured,List.map_map]
      apply List.map_congr_left
      intro s h
      exact congrArg Prod.snd (indexed_eq buf 3 s ((catalog_mem s).mp h) ((catalog_mem s).mp h))
    _ = _ := by
      simp only [catalog,List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,
        List.map_nil,List.sum_nil,level]
      simp [lookups,Nat.mul_comm,Nat.add_assoc]

theorem resource_hundred (buf : Bank 100) :
    capacity 100=1030301 ∧ (catalog 100).length=166751 ∧
    ((measured buf).map (fun r => r.2.2)).sum=4234101 :=
  ⟨by decide,(catalog_length 100).trans (by decide),(exact_lookups buf).trans (by decide)⟩

end PhysicalPnp.ClauseThermalPinReconstruction.ArrayDecoder
