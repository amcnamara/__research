import PhysicalPnp.ParityTrellisSearchBank

/-! Correctness of one ordered trellis step, including the optimal prefix
witness after two histories meet at the same syndrome. -/
namespace PhysicalPnp.ParityTrellisSearch

open ParityMinimum (Bits)
open ParityCutRank (Space word)

def snapshot (v : Space k) : Space k := let a := Vector.ofFn v; fun i=>a[i.val]

@[simp] theorem snapshot_eq (v : Space k) : snapshot v=v := by funext i; simp [snapshot]

def take (i : Fin t) (v : Space k) (w : ℕ) (r : Entry t k) : Entry t k :=
  ⟨snapshot (v+r.key),insert i r.used,w+r.price⟩

def options (i : Fin t) (v : Space k) (w : ℕ) (rows : List (Entry t k)) :=
  rows.flatMap (fun r=>[r,take i v w r])

def start (C : Fin t→Bits k) (target : Space k) (Q : Finset (Fin t)) : List (Entry t k) :=
  if allowed (ParityBasis.rankReport C Q).plan target then [⟨0,∅,0⟩] else []

def advance (C : Fin t→Bits k) (w : Fin t→ℕ) (target : Space k) (i : Fin t)
    (Q : Finset (Fin t)) (rows : List (Entry t k)) :=
  let plan := (ParityBasis.rankReport C Q).plan
  let choices := options i (word k (C i)) (w i) rows
  compact (choices.filter (fun r=>allowed plan (target-r.key)))

structure Correct (C : Fin t→Bits k) (w : Fin t→ℕ) (target : Space k) (P Q : Finset (Fin t))
    (rows : List (Entry t k)) : Prop where
  sound : ∀ r∈rows,r.used⊆P ∧ r.key=vectorSum C r.used ∧ r.price=weightSum w r.used ∧
    Reaches C Q (target-r.key)
  least : ∀ U⊆P,Reaches C Q (target-vectorSum C U) →
    ∃ r∈rows,r.key=vectorSum C U ∧ r.price≤weightSum w U
  unique : (rows.map Entry.key).Nodup

theorem start_correct (C : Fin t→Bits k) (w : Fin t→ℕ) (target : Space k) (Q : Finset (Fin t)) :
    Correct C w target ∅ Q (start C target Q) := by
  cases h : allowed (ParityBasis.rankReport C Q).plan target with
  | true =>
    have hit := (allowed_iff C Q target).mp h
    rw [start,if_pos h]
    refine ⟨?_,?_,by simp⟩
    · intro r mem
      obtain rfl := List.mem_singleton.mp mem
      simpa [vectorSum,weightSum] using hit
    · intro U sub _
      obtain rfl := Finset.subset_empty.mp sub
      exact ⟨_,List.mem_cons_self,by simp [vectorSum],by simp [weightSum]⟩
  | false =>
    have no : ¬Reaches C Q target := fun a=>Bool.noConfusion (h.symm.trans ((allowed_iff ..).mpr a))
    simp only [start,h,Bool.false_eq_true,if_false]
    refine ⟨by simp,?_,by simp⟩
    intro U sub yes
    obtain rfl := Finset.subset_empty.mp sub
    exact (no (by simpa [vectorSum] using yes)).elim

private theorem mem_options (i : Fin t) (v : Space k) (z : ℕ) (rows : List (Entry t k)) (r : Entry t k) :
    r∈options i v z rows ↔ r∈rows ∨ ∃q∈rows,r=take i v z q := by
  simp only [options,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨q,m,rfl|eq⟩
    · exact Or.inl m
    · exact Or.inr ⟨q,m,eq⟩
  · rintro (h|⟨q,m,eq⟩)
    · exact ⟨r,h,Or.inl rfl⟩
    · exact ⟨q,m,Or.inr eq⟩

theorem advance_correct (C : Fin t→Bits k) (w : Fin t→ℕ) (target : Space k) (i : Fin t)
    (P Q : Finset (Fin t)) (outside : i∉P) (removed : i∉Q) (rows : List (Entry t k))
    (old : Correct C w target P (insert i Q) rows) :
    Correct C w target (insert i P) Q (advance C w target i Q rows) := by
  let xs := (options i (word k (C i)) (w i) rows).filter
    (fun r=>allowed (ParityBasis.rankReport C Q).plan (target-r.key))
  change Correct C w target (insert i P) Q (compact xs)
  have kept (r : Entry t k) : r∈xs ↔
      (r∈rows ∨ ∃q∈rows,r=take i (word k (C i)) (w i) q) ∧ Reaches C Q (target-r.key) := by
    simp only [xs,List.mem_filter,mem_options,allowed_iff]
  refine ⟨?_,?_,by rw [compact_keys];exact List.nodup_dedup _⟩
  · intro r mem
    obtain ⟨source,future⟩ := (kept r).mp (compact_mem xs r mem)
    rcases source with prev|⟨q,m,rfl⟩
    · obtain ⟨sub,key,price,_⟩ := old.sound _ prev
      exact ⟨sub.trans (Finset.subset_insert ..),key,price,future⟩
    · obtain ⟨sub,key,price,_⟩ := old.sound _ m
      have fresh : i∉q.used := fun hi=>outside (sub hi)
      exact ⟨Finset.insert_subset_insert _ sub,by simp [take,key,vectorSum,fresh],
        by simp [take,price,weightSum,fresh],future⟩
  · intro U sub viable
    have finish (r : Entry t k) (allowed : r∈xs) (key : r.key=vectorSum C U) (le : r.price≤weightSum w U) :
        ∃v∈compact xs,v.key=vectorSum C U ∧ v.price≤weightSum w U := by
      obtain ⟨v,m,eq,bound⟩ := compact_dominates xs r allowed
      exact ⟨v,m,eq.trans key,bound.trans le⟩
    by_cases uses : i∈U
    · let rest := U.erase i
      have prior : rest⊆P := by
        intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
      have restore : insert i rest=U := Finset.insert_erase uses
      have fresh : i∉rest := Finset.not_mem_erase _ _
      have sum : word k (C i)+vectorSum C rest=vectorSum C U := by rw [←restore];simp [vectorSum,fresh]
      have cost : w i+weightSum w rest=weightSum w U := by rw [←restore];simp [weightSum,fresh]
      obtain ⟨v,subv,eq⟩ := viable
      have iv : i∉v := fun hx=>removed (subv hx)
      have priorFuture : Reaches C (insert i Q) (target-vectorSum C rest) := by
        refine ⟨insert i v,Finset.insert_subset_insert _ subv,?_⟩
        change vectorSum C (insert i v)=_
        rw [show vectorSum C (insert i v)=word k (C i)+vectorSum C v by simp [vectorSum,iv],eq,←sum]
        abel
      obtain ⟨q,m,key,cheap⟩ := old.least _ prior priorFuture
      let r := take i (word k (C i)) (w i) q
      have rkey : r.key=vectorSum C U := by simpa only [r,take,snapshot_eq,key] using sum
      have rcheap : r.price≤weightSum w U := (Nat.add_le_add_left cheap (w i)).trans_eq cost
      apply finish r _ rkey rcheap
      exact (kept r).mpr ⟨Or.inr ⟨q,m,rfl⟩,rkey ▸ (show Reaches C Q (target-vectorSum C U) from ⟨v,subv,eq⟩)⟩
    · have prior : U⊆P := by
        intro j mem
        exact (Finset.mem_insert.mp (sub mem)).resolve_left (fun eq=>uses (eq ▸ mem))
      have priorFuture : Reaches C (insert i Q) (target-vectorSum C U) := by
        obtain ⟨v,inside,eq⟩ := viable
        exact ⟨v,inside.trans (Finset.subset_insert ..),eq⟩
      obtain ⟨r,m,key,cheap⟩ := old.least U prior priorFuture
      exact finish r ((kept r).mpr ⟨Or.inl m,by rw [key];exact viable⟩) key cheap

end PhysicalPnp.ParityTrellisSearch
