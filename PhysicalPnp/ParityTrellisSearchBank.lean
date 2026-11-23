import PhysicalPnp.ParityTrellisSearchSpan
import Mathlib.Data.List.MinMax

/-! Compress a materialized list of candidates to one genuine cheapest
witness per key. This association-list implementation scans candidates for
each distinct key; key comparisons are separate from attempted transitions. -/
namespace PhysicalPnp.ParityTrellisSearch

open ParityCutRank (Space)

structure Entry (t k : ℕ) where
  buffer : Vector (ZMod 2) k
  used : Finset (Fin t)
  price : ℕ

def Entry.key (r : Entry t k) : Space k := fun i=>r.buffer[i.val]

def Entry.ofKey (s : Space k) (used : Finset (Fin t)) (price : ℕ) : Entry t k :=
  ⟨Vector.ofFn s,used,price⟩

@[simp] theorem Entry.ofKey_key (s : Space k) (used : Finset (Fin t)) (price : ℕ) :
    (Entry.ofKey s used price).key=s := by funext i; simp [Entry.key,Entry.ofKey]

@[simp] theorem Entry.ofKey_used (s : Space k) (used : Finset (Fin t)) (price : ℕ) :
    (Entry.ofKey s used price).used=used := rfl

@[simp] theorem Entry.ofKey_price (s : Space k) (used : Finset (Fin t)) (price : ℕ) :
    (Entry.ofKey s used price).price=price := rfl

def pick (xs : List (Entry t k)) (s : Space k) :=
  (xs.filter (fun q=>decide (q.key=s))).argmin Entry.price

def compact (xs : List (Entry t k)) :=
  ((xs.map Entry.key).dedup).filterMap (pick xs)

private theorem pick_spec (xs : List (Entry t k)) (s : Space k) (r : Entry t k)
    (hit : pick xs s=some r) :
    r∈xs ∧ r.key=s ∧ ∀ q∈xs,q.key=s → r.price≤q.price := by
  have mem := List.mem_filter.mp (List.argmin_mem (f:=Entry.price) hit)
  refine ⟨mem.1,of_decide_eq_true mem.2,?_⟩
  intro q h eq
  exact List.le_of_mem_argmin (List.mem_filter.mpr ⟨h,decide_eq_true eq⟩) hit

private theorem pick_exists (xs : List (Entry t k)) (s : Space k) (mem : s∈xs.map Entry.key) :
    ∃r,pick xs s=some r := by
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  cases h : pick xs s with
  | some r => exact ⟨r,rfl⟩
  | none =>
    have empty := List.argmin_eq_none.mp h
    have qin : q∈xs.filter (fun u=>decide (u.key=s)) := List.mem_filter.mpr ⟨hq,decide_eq_true eq⟩
    rw [empty] at qin
    contradiction

theorem compact_keys (xs : List (Entry t k)) : (compact xs).map Entry.key=(xs.map Entry.key).dedup := by
  have each (keys : List (Space k)) (valid : ∀s∈keys,s∈xs.map Entry.key) :
      (keys.filterMap (pick xs)).map Entry.key=keys := by
    induction keys with
    | nil => rfl
    | cons s ss ih =>
      obtain ⟨r,hit⟩ := pick_exists xs s (valid s List.mem_cons_self)
      simp only [List.filterMap_cons,hit,List.map_cons,(pick_spec xs s r hit).2.1,
        ih (fun u hu=>valid u (List.mem_cons_of_mem _ hu))]
  exact each _ (fun _ h=>List.mem_dedup.mp h)

theorem compact_mem (xs : List (Entry t k)) (r : Entry t k) (h : r∈compact xs) : r∈xs := by
  obtain ⟨s,_,hit⟩ := List.mem_filterMap.mp h
  exact (pick_spec xs s r hit).1

theorem compact_dominates (xs : List (Entry t k)) (r : Entry t k) (h : r∈xs) :
    ∃q∈compact xs,q.key=r.key ∧ q.price≤r.price := by
  have key := List.mem_map.mpr (show ∃q∈xs,q.key=r.key from ⟨r,h,rfl⟩)
  obtain ⟨q,hit⟩ := pick_exists xs r.key key
  obtain ⟨_,eq,cheap⟩ := pick_spec xs r.key q hit
  exact ⟨q,List.mem_filterMap.mpr ⟨r.key,List.mem_dedup.mpr key,hit⟩,eq,cheap r h rfl⟩

end PhysicalPnp.ParityTrellisSearch
