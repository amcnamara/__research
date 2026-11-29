import FiniteNamedBitSums
import RobustMinimizingOldMoment

/-! Recover exactly the used physical wires, with the minimizing original pins listed first. -/
namespace RobustLift.Positive
open RobustLift

def originalNames (c : Clause) := [c.1.site,c.2.1.site,c.2.2.site]
def usedNames (F : Formula n) := firsts ((List.finRange n).flatMap (fun i => originalNames (F i)))
def freeNames (F : Formula n) (x : Nat → Bool) :=
  (usedNames F).filter (fun k => decide (k ∉ firsts (witnessSites F x)))

def privateKeys (i : Fin n) (c : Clause) : List (Wire n) :=
  (if c.1.negative then [] else [.negated i 0]) ++ (if c.2.1.negative then [] else [.negated i 1]) ++
  (if c.2.2.negative then [] else [.negated i 2]) ++ [.both i]

def auxiliaryKeys (F : Formula n) := (List.finRange n).flatMap (fun i => privateKeys i (F i))

private theorem firsts_unique [DecidableEq α] (ks : List α) : (firsts ks).Nodup := by
  induction ks with
  | nil => simp [firsts]
  | cons k ks ih =>
    apply List.nodup_cons.mpr
    exact ⟨by simp,ih.filter _⟩

private theorem chosen_used (F : Formula n) (x : Nat → Bool) (k : Nat) (hk : k ∈ witnessSites F x) :
    k ∈ usedNames F := by
  obtain ⟨i,hi,hit⟩ := List.mem_filterMap.mp hk
  apply (mem_firsts ..).mpr
  apply List.mem_flatMap.mpr
  refine ⟨i,hi,?_⟩
  unfold trueSite at hit
  split at hit
  · simp_all [originalNames]
  · split at hit
    · simp_all [originalNames]
    · split at hit <;> simp_all [originalNames]

theorem old_roster (F : Formula n) (x : Nat → Bool) :
    let ns := minRoster F x (freeNames F x)
    ns.Nodup ∧ ∀ k, k ∈ ns ↔ k ∈ usedNames F := by
  let ps := firsts (witnessSites F x)
  have up := firsts_unique (witnessSites F x)
  have un := firsts_unique ((List.finRange n).flatMap (fun i => originalNames (F i)))
  change (ps++freeNames F x).Nodup ∧ _
  refine ⟨List.pairwise_append.mpr ⟨up,un.filter _,?_⟩,?_⟩
  · intro a ha b hb eq
    have no := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at no
    exact no (eq ▸ ha)
  · intro k
    change k ∈ ps++freeNames F x ↔ _
    by_cases hp : k ∈ ps
    · have used := chosen_used F x k ((mem_firsts ..).mp hp)
      simp [hp,used]
    · simp [freeNames,ps] at hp ⊢
      simp [hp]

private def compiledKeys (F : Formula n) (i : Fin n) :=
  (nodes (F i)).flatMap (fun j => (List.finRange 6).map (fun m => label F ((i,j),m)))

private theorem local_keys (F : Formula n) (i : Fin n) (k : Wire n) :
    k ∈ compiledKeys F i ↔
      k ∈ (.zero::((originalNames (F i)).map Wire.input ++ privateKeys i (F i))) := by
  have six : List.finRange 6=[0,1,2,3,4,5] := by decide
  cases a : (F i).1.negative <;> cases b : (F i).2.1.negative <;> cases c : (F i).2.2.negative <;>
    simp [compiledKeys,nodes,a,b,c,six,label,atGate,signal,falseWire,negation,
      privateKeys,originalNames,or_comm,or_assoc,or_left_comm]

private theorem present_key (F : Formula n) (k : Wire n) : k ∈ wires F ↔ ∃ i, k ∈ compiledKeys F i := by
  constructor
  · intro hk
    obtain ⟨⟨⟨i,j⟩,m⟩,ho,rfl⟩ := List.mem_map.mp ((mem_firsts ..).mp hk)
    have hg := occurrence_gate F ((i,j),m) ho
    obtain ⟨t,_,inRow⟩ := List.mem_flatMap.mp hg
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp inRow
    cases eq
    exact ⟨i,List.mem_flatMap.mpr ⟨j,hs,List.mem_map.mpr ⟨m,fin_mem m,rfl⟩⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hi
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
    have hg : (i,j) ∈ gates F :=
      List.mem_flatMap.mpr ⟨i,fin_mem i,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
    exact (mem_firsts ..).mpr (List.mem_map.mpr ⟨((i,j),m),occ_mem F _ hg m,rfl⟩)

private def owner : Wire n → Option (Fin n)
  | .negated i _ | .both i => some i
  | _ => none

private theorem private_owner (i : Fin n) (c : Clause) (k : Wire n) (hk : k ∈ privateKeys i c) :
    owner k=some i := by
  cases a : c.1.negative <;> cases b : c.2.1.negative <;> cases d : c.2.2.negative <;>
    simp [privateKeys,a,b,d] at hk <;> rcases hk with h|h|h|h <;> subst_vars <;> rfl

theorem private_disjoint (F : Formula n) :
    (List.finRange n).Pairwise (fun i j => ∀ k ∈ privateKeys i (F i), k ∉ privateKeys j (F j)) := by
  have u : (List.finRange n).Nodup := by
    clear F
    induction n with
    | zero => decide
    | succ n ih =>
      rw [List.finRange_succ,List.nodup_cons]
      exact ⟨by simp [Fin.ext_iff],nodup_map_on _ _ ih (fun a _ b _ => Fin.succ_inj.mp)⟩
  apply u.imp
  intro i j ne k hi hj
  exact ne (Option.some.inj ((private_owner i _ _ hi).symm.trans (private_owner j _ _ hj)))

theorem aux_separate (F : Formula n) (s : Nat) :
    Wire.zero ∉ auxiliaryKeys F ∧ Wire.input s ∉ auxiliaryKeys F := by
  constructor <;> intro h <;> obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h <;> cases private_owner i _ _ hi

def sourceKeys (_F : Formula n) (sites : List Nat) := (Wire.zero : Wire n)::sites.map Wire.input

theorem source_aux_disjoint (F : Formula n) (sites : List Nat) :
    ∀ k ∈ sourceKeys F sites, k ∉ auxiliaryKeys F := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hm
  · exact (aux_separate F 0).1
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hm
    exact (aux_separate F s).2

theorem complete_roster (F : Formula n) (x : Nat → Bool) (hn : 0<n) :
    let sites := minRoster F x (freeNames F x)
    let keys := sourceKeys F sites++auxiliaryKeys F
    keys.Nodup ∧ ∀ k, k ∈ wires F ↔ k ∈ keys := by
  let sites := minRoster F x (freeNames F x)
  obtain ⟨us,member⟩ := old_roster F x
  have au : (auxiliaryKeys F).Nodup := by
    unfold auxiliaryKeys List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      cases a : (F i).1.negative <;> cases b : (F i).2.1.negative <;> cases c : (F i).2.2.negative <;>
        simp [privateKeys,a,b,c]
    · apply (private_disjoint F).imp
      intro i j sep k hk v hv eq
      subst v
      exact sep k hk hv
  have orig : (sourceKeys F sites).Nodup := List.nodup_cons.mpr
    ⟨by simp,nodup_map_on _ _ us (by intro a _ b _ h; injection h)⟩
  refine ⟨List.pairwise_append.mpr ⟨orig,au,?_⟩,?_⟩
  · intro a ha b hb eq; exact source_aux_disjoint F sites a ha (eq ▸ hb)
  · intro k; change k ∈ wires F ↔ k ∈ sourceKeys F sites++auxiliaryKeys F
    rw [present_key]
    simp only [local_keys,List.mem_cons,List.mem_append,List.mem_map]
    constructor
    · rintro ⟨i,eq|old|priv⟩
      · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
      · obtain ⟨a,ha,rfl⟩ := old
        have named := (member a).mpr ((mem_firsts ..).mpr (List.mem_flatMap.mpr ⟨i,fin_mem i,ha⟩))
        exact Or.inl (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨a,named,rfl⟩)))
      · exact Or.inr (List.mem_flatMap.mpr ⟨i,fin_mem i,priv⟩)
    · rintro (source|aux)
      · rcases List.mem_cons.mp source with eq|old
        · exact ⟨⟨0,hn⟩,Or.inl eq⟩
        · obtain ⟨a,h,rfl⟩ := List.mem_map.mp old
          obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ((mem_firsts ..).mp ((member a).mp h))
          exact ⟨i,Or.inr (Or.inl ⟨a,ha,rfl⟩)⟩
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp aux
        exact ⟨i,Or.inr (Or.inr hi)⟩

end RobustLift.Positive
