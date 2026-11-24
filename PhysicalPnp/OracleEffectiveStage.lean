import PhysicalPnp.OraclePhysicalPrefix
import PhysicalPnp.OracleMachineCatalog

/-! A computable diagonal stage for polynomially clocked finite oracle
machines. The fresh length is found by testing natural-number inequalities.
If t distinct addresses were asked, the first t+1 different n-bit
numerals suffice to find an unqueried one. The remaining address space
need never be materialized. -/
namespace PhysicalPnp.OracleEffective

open OraclePhysical

private theorem offset_exists (clock : Catalog.Terms) (lower : ℕ) :
    ∃k : ℕ,Catalog.ticks clock (lower+1+k)<2^(lower+1+k) := by
  obtain ⟨n,long,short⟩:=fresh_length (Catalog.poly clock) lower
  refine ⟨n-(lower+1),?_⟩
  rw [show lower+1+(n-(lower+1))=n by omega,←Catalog.eval_poly]
  exact short

/-- Search forward from the end of the frozen prefix until the machine
clock is strictly below the number of possible addresses. -/
def lengthAt (clock : Catalog.Terms) (lower : ℕ) :=
  lower+1+Nat.find (offset_exists clock lower)

theorem lengthAt_spec (clock : Catalog.Terms) (lower : ℕ) :
    lower<lengthAt clock lower ∧ Catalog.ticks clock (lengthAt clock lower)<2^(lengthAt clock lower) := by
  refine ⟨?_,Nat.find_spec (offset_exists clock lower)⟩
  unfold lengthAt
  omega

/-- Low-order bit first. Every output is a genuine word of n bits. -/
def numeral (n j : ℕ) : Word :=
  List.ofFn (fun i : Fin n=>(BitVec.ofNat n j).getLsbD i)

@[simp] theorem numeral_length (n j : ℕ) : (numeral n j).length=n := by simp [numeral]

theorem numeral_unique (n i j : ℕ) (hi : i<2^n) (hj : j<2^n) (eq : numeral n i=numeral n j) : i=j := by
  have bits:=List.ofFn_injective eq
  have same : BitVec.ofNat n i=BitVec.ofNat n j :=
    BitVec.eq_of_getLsbD_eq (fun k hk=>congrFun bits ⟨k,hk⟩)
  simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg BitVec.toNat same

def candidates (n t : ℕ) := (List.range (t+1)).map (numeral n)

@[simp] theorem candidate_count (n t : ℕ) : (candidates n t).length=t+1 := by simp [candidates]

def seen (trace : List (Word×Bool)) := (trace.map Prod.fst).toFinset

def missing (n : ℕ) (trace : List (Word×Bool)) : Word :=
  let seen:=seen trace
  ((candidates n seen.card).find? (fun w=>decide (w∉seen))).getD []

theorem missing_spec (n : ℕ) (trace : List (Word×Bool)) (few : trace.length<2^n) :
    (missing n trace).length=n ∧ ∀b,(missing n trace,b)∉trace := by
  let S:=seen trace
  have size : S.card≤trace.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
  have fresh : ∃w∈candidates n S.card,w∉S := by
    by_contra! covered
    let nums:=Finset.range (S.card+1)
    have inj : Set.InjOn (numeral n) (nums : Set ℕ) := by
      intro i hi j hj eq
      exact numeral_unique n i j
        ((Finset.mem_range.mp hi).trans_le (by omega))
        ((Finset.mem_range.mp hj).trans_le (by omega)) eq
    have all : nums.image (numeral n)⊆S := by
      intro w hw
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw
      exact covered _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩)
    have low:=Finset.card_le_card all
    rw [Finset.card_image_of_injOn inj,Finset.card_range] at low
    omega
  obtain ⟨w,inside,unknown⟩:=fresh
  cases h : (candidates n S.card).find? (fun v=>decide (v∉S)) with
  | none=>exact False.elim (List.find?_eq_none.mp h w inside (decide_eq_true unknown))
  | some z=>
    have inBank:=List.mem_of_find?_eq_some h
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp inBank
    have chosen : missing n trace=numeral n i := by
      change ((candidates n S.card).find? (fun v=>decide (v∉S))).getD []=numeral n i
      rw [h]; rfl
    rw [chosen]
    refine ⟨numeral_length n i,?_⟩
    intro b occurs
    have absent : decide (numeral n i∉S)=true := List.find?_some (p:=fun v : Word=>decide (v∉S)) h
    exact (of_decide_eq_true absent) (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.fst) occurs))

def reader (i n : ℕ) : Reader :=
  let e:=Catalog.entry i
  Native.tree e.1 (Catalog.ticks e.2.2 n) (unary n) []

def trial (B : ℕ) (marks : List Word) (i n : ℕ) : Reader :=
  supply B (fun w=>marks.contains w) (reader i n)

def inputLength (i : ℕ) (p : Prefix) := lengthAt (Catalog.entry i).2.2 p.limit

def stage (B : ℕ) (marks : List Word) (i : ℕ) (p : Prefix) : Prefix :=
  let n:=inputLength i p
  let m:=trial B marks i n
  extendAt p m n (missing n (m.trace p.read))

theorem stage_spec (B : ℕ) (marks : List Word) (i : ℕ) (p : Prefix) :
    let n:=inputLength i p
    let m:=trial B marks i n
    let t:=stage B marks i p
    p.limit<n ∧ n≤t.limit ∧ Extends p t.read ∧ ∀a : Oracle,Extends t a →
      m.trace a=m.trace p.read ∧ m.run a≠slice a n := by
  let n:=inputLength i p
  let m:=trial B marks i n
  have bounds:=lengthAt_spec (Catalog.entry i).2.2 p.limit
  have cost : m.cost p.read≤Catalog.ticks (Catalog.entry i).2.2 n :=
    (supply_cost B (fun w=>marks.contains w) p.read (reader i n)).trans (Native.tree_cost ..)
  obtain ⟨length,free⟩:=missing_spec n (m.trace p.read) (cost.trans_lt bounds.2)
  exact ⟨bounds.1,extendAt_spec p m n bounds.1 _ length free⟩

end PhysicalPnp.OracleEffective
