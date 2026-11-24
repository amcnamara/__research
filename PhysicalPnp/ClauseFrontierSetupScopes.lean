import PhysicalPnp.ClauseFrontierAffineWork
import PhysicalPnp.ClauseLocalBlocksWork

/-! Explicit scans of dense site numbers price even the comparison of two
wide literal scopes. Equality uses at most two finite-set membership
scans per available site. A scope is never expanded into its power set. -/
namespace PhysicalPnp.ClauseFrontierSetup

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open ClauseFrontierAffine (Scope)
open ClauseLocalBlocks (Tagged bucket)
open LocalReferenceSpin (Formula)

/-- Indexed units for an upper charge on one scope comparison, including
the linear construction of the list of dense site numbers. -/
def scopeCost (n : ℕ) := 8*(n+1)^2+4

def scopeEq (s t : Scope n) : Meter Bool :=
  let sites := List.finRange n
  ⟨sites.all (fun i=>decide (i∈s) == decide (i∈t)),
    sites.length*(s.card+t.card+4)+3*n+3⟩

theorem scopeEq_value (s t : Scope n) : (scopeEq s t).value=decide (s=t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [scopeEq,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq,decide_eq_decide,
    decide_eq_true_eq]
  exact ⟨fun h=>Finset.ext h,fun h i=>h ▸ Iff.rfl⟩

theorem scopeEq_work (s t : Scope n) : (scopeEq s t).work+2≤scopeCost n := by
  have hs : s.card≤n := by simpa using s.card_le_univ
  have ht : t.card≤n := by simpa using t.card_le_univ
  simp only [scopeEq,List.length_finRange,scopeCost]
  have mul := Nat.mul_le_mul_left n (show s.card+t.card+4≤2*n+4 by omega)
  nlinarith only [mul,Nat.zero_le n,Nat.zero_le (n*n)]

def seek (s : Scope n) : List (Scope n)→Meter Bool
  | [] => ⟨false,1⟩
  | t::ts =>
    let eq := scopeEq s t
    if eq.value then ⟨true,eq.work+2⟩ else
      let rest := seek s ts
      ⟨rest.value,eq.work+2+rest.work⟩

theorem seek_value (s : Scope n) (ss : List (Scope n)) :
    (seek s ss).value=decide (s∈ss) := by
  induction ss with
  | nil => rfl
  | cons t ts ih => by_cases h:s=t <;> simp [seek,scopeEq_value,h,ih]

theorem seek_work (s : Scope n) (ss : List (Scope n)) :
    (seek s ss).work≤1+ss.length*scopeCost n := by
  induction ss with
  | nil => simp [seek]
  | cons t ts ih =>
    have q := scopeEq_work s t
    simp only [seek,List.length_cons,Nat.succ_mul]
    split <;> (try dsimp only) <;> omega

def uniqueScopes : List (Scope n)→Meter (List (Scope n))
  | [] => ⟨[],1⟩
  | s::ss =>
    let rest := uniqueScopes ss
    let hit := seek s ss
    ⟨if hit.value then rest.value else s::rest.value,rest.work+hit.work+2⟩

theorem uniqueScopes_value (ss : List (Scope n)) : (uniqueScopes ss).value=ss.dedup := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    by_cases h:s∈ss <;> simp [uniqueScopes,seek_value,h,ih,List.dedup_cons_of_mem,List.dedup_cons_of_not_mem]

theorem uniqueScopes_work (ss : List (Scope n)) :
    (uniqueScopes ss).work≤(ss.length+1)^2*(scopeCost n+3) := by
  induction ss with
  | nil => simp [uniqueScopes]
  | cons s ss ih =>
    have q := seek_work s ss
    change (uniqueScopes ss).work+(seek s ss).work+2≤(ss.length+1+1)^2*(scopeCost n+3)
    nlinarith only [q,ih,Nat.zero_le (scopeCost n),Nat.zero_le ss.length,
      Nat.zero_le (ss.length*scopeCost n)]

def takeBucket (s : Scope n) : List (Tagged n)→Meter (Formula n)
  | [] => ⟨[],1⟩
  | t::ts =>
    let eq := scopeEq s t.1
    let r := takeBucket s ts
    ⟨if eq.value then t.2::r.value else r.value,r.work+eq.work+2⟩

theorem takeBucket_value (s : Scope n) (ts : List (Tagged n)) : (takeBucket s ts).value=bucket ts s := by
  induction ts with
  | nil => rfl
  | cons t ts ih => by_cases h:s=t.1 <;> simp [takeBucket,bucket,scopeEq_value,eq_comm,h] at ih ⊢ <;> exact ih

theorem takeBucket_work (s : Scope n) (ts : List (Tagged n)) :
    (takeBucket s ts).work≤1+ts.length*scopeCost n := by
  induction ts with
  | nil => simp [takeBucket]
  | cons t ts ih =>
    have q := scopeEq_work s t.1
    change (takeBucket s ts).work+(scopeEq s t.1).work+2≤1+(ts.length+1)*scopeCost n
    rw [Nat.add_mul,one_mul]; omega

end PhysicalPnp.ClauseFrontierSetup
