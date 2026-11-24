import PhysicalPnp.VerifierMaskHornRecoveryResidual

/-! Enumerate only pinned sites, in increasing dense-name order. Each leaf
uses the existing least-model Horn propagation and independently checks
its restored vector against every original clause. -/
namespace PhysicalPnp.VerifierMaskHornRecovery

open Std.Sat
open HistoryWriter.Horn (counted solveHorn solveHorn_correct scan_bound exceptions)
open private bits sound from PhysicalPnp.HistoryHornSolver

structure Result (n : ℕ) where
  answer : Option (Vector Bool n)
  leaves : ℕ
  scans : ℕ

private def checked (F : CNF (Fin n)) (v : Vector Bool n) :=
  if F.eval v.get then some v else none

private theorem get_fn (f : Fin n→α) : (Vector.ofFn f).get=f :=
  funext (fun i=>Vector.getElem_ofFn i.isLt)

def branch (F : CNF (Fin n)) (mask o p : Bits n) : Result n :=
  let G:=residual F mask o p
  let run:=counted G (n+1) ∅
  let answer:=run.1.bind (fun s=>checked F (Vector.ofFn (restore mask o p (fun i=>decide (i∈s)))))
  ⟨answer,1,run.2⟩

theorem branch_sound (F : CNF (Fin n)) (mask o p : Bits n) (v : Vector Bool n)
    (found : (branch F mask o p).answer=some v) : F.eval v.get=true := by
  obtain ⟨s,_,pass⟩:=Option.bind_eq_some_iff.mp found
  unfold checked at pass
  split at pass
  · exact Option.some.inj pass ▸ (by assumption)
  · contradiction

theorem branch_complete (F : CNF (Fin n)) (mask o p a : Bits n)
    (horn : exceptions (residual F mask o p)=0) (sat : F.eval a=true)
    (pins : ∀i,mask i=true→p i=a i) : (branch F mask o p).answer.isSome=true := by
  let G:=residual F mask o p
  let y : Bits n:=fun i=>a i == o i
  have change_ : restore mask o p y=a := by
    funext i
    cases h : mask i with
    | true=>simp [restore,h,pins i h]
    | false=>cases ha : a i <;> cases ho : o i <;> simp [restore,y,h,ha,ho]
  have yes : G.eval y=true := (residual_eval F mask o p y).trans ((congrArg F.eval change_).trans sat)
  obtain ⟨s,found⟩:=Option.isSome_iff_exists.mp ((solveHorn_correct G horn).mpr ⟨y,yes⟩)
  have valid : G.eval (bits s)=true := sound G ∅ s (n+1) found
  have original : F.eval (restore mask o p (fun i=>decide (i∈s)))=true :=
    (residual_eval F mask o p _).symm.trans valid
  change (counted (residual F mask o p) (n+1) ∅).1=some s at found
  simp only [branch,found,Option.some_bind,checked,get_fn,original,
    if_true,Option.isSome_some]

def pins (D : Finset (Fin n)) := (List.finRange n).filter (locked D)

theorem pins_mem (D : Finset (Fin n)) (i : Fin n) : i∈pins D ↔ i∈D := by simp [pins,locked]

theorem pins_length (D : Finset (Fin n)) : (pins D).length=D.card := by
  have names : (pins D).toFinset=D := by ext i; simp [pins_mem]
  have nd : (pins D).Nodup := (List.nodup_finRange n).filter _
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card names)

private def later (left right : Result n) : Result n :=
  ⟨right.answer,left.leaves+right.leaves,left.scans+right.scans⟩

/-- The right branch is evaluated only if the left branch failed. Pin
values are held in a dense vector; every unpinned coordinate is ignored. -/
def walk (leaf : Vector Bool n→Result n) : List (Fin n)→Vector Bool n→Result n
  | [],v=>leaf v
  | i::rs,v=>
    let left:=walk leaf rs (v.set i.val false)
    if left.answer.isSome then left else later left (walk leaf rs (v.set i.val true))

private theorem walk_sound (leaf : Vector Bool n→Result n) (P : Vector Bool n→Prop)
    (safe : ∀ v out,(leaf v).answer=some out→P out)
    (rs : List (Fin n)) (v out : Vector Bool n) (hit : (walk leaf rs v).answer=some out) : P out := by
  induction rs generalizing v with
  | nil=>exact safe _ _ hit
  | cons i rs ih=>
    rw [walk] at hit
    split at hit
    · exact ih _ hit
    · exact ih _ hit

private theorem walk_complete (leaf : Vector Bool n→Result n) (D : Finset (Fin n)) (a : Bits n)
    (goal : ∀v,(∀i∈D,v.get i=a i)→(leaf v).answer.isSome=true)
    (rs : List (Fin n)) (v : Vector Bool n) (fixed : ∀i∈D,i∉rs→v.get i=a i) :
    (walk leaf rs v).answer.isSome=true := by
  induction rs generalizing v with
  | nil=>exact goal v (fun i h=>fixed i h (by simp))
  | cons k rs ih=>
    have match_ (i : Fin n) (hi : i∈D) (away : i∉rs) :
        (v.set k.val (a k)).get i=a i := by
      by_cases eq : i=k
      · subst i; simp [Vector.get]
      · have ne : k.val≠i.val := fun h=>eq (Fin.ext h.symm)
        simpa [Vector.get,ne] using fixed i hi (by simp [eq,away])
    have next:=ih _ match_
    cases pick : a k with
    | false=>rw [pick] at next; simp [walk,next]
    | true=>
      rw [pick] at next
      rw [walk]
      split
      · assumption
      · exact next

def report (F : CNF (Fin n)) (D : Finset (Fin n)) (orientation : Bits n) : Result n :=
  let mask:=Vector.ofFn (locked D)
  let o:=Vector.ofFn orientation
  walk (fun v=>branch F mask.get o.get v.get) (pins D) (Vector.replicate n false)

def solve (F : CNF (Fin n)) (D : Finset (Fin n)) (orientation : Bits n) : Option (Vector Bool n) :=
  (report F D orientation).answer

theorem sound (F : CNF (Fin n)) (D : Finset (Fin n)) (o : Bits n) (v : Vector Bool n)
    (found : solve F D o=some v) : F.eval v.get=true := by
  exact walk_sound _ (fun y=>F.eval y.get=true) (fun _ y h=>branch_sound F _ _ _ y h) _ _ v found

theorem complete (F : CNF (Fin n)) (D : Finset (Fin n)) (o : Bits n) (good : HornAfter F D o) :
    (solve F D o).isSome=true ↔ ∃a,F.eval a=true := by
  constructor
  · intro found
    obtain ⟨v,hit⟩:=Option.isSome_iff_exists.mp found
    exact ⟨v.get,sound F D o v hit⟩
  · rintro ⟨a,valid⟩
    simp only [solve,report,get_fn]
    apply walk_complete _ D a
    · intro v agree_
      exact branch_complete F _ _ _ a (residual_horn F D o v.get good) valid
        (fun i hi=>agree_ i (of_decide_eq_true hi))
    · intro i hi no
      exact False.elim (no ((pins_mem D i).mpr hi))

private theorem tree_budget (leaf : Vector Bool n→Result n) (steps : ℕ)
    (cap : ∀v,(leaf v).leaves=1 ∧ (leaf v).scans≤steps) (rs : List (Fin n)) (v : Vector Bool n) :
    (walk leaf rs v).leaves≤2^rs.length ∧ (walk leaf rs v).scans≤steps*(walk leaf rs v).leaves := by
  induction rs generalizing v with
  | nil=>simpa [walk,(cap v).1] using (cap v).2
  | cons i rs ih=>
    have l:=ih (v.set i.val false)
    have r:=ih (v.set i.val true)
    rw [walk]
    split
    · exact ⟨l.1.trans (by simp [pow_succ]),l.2⟩
    · simp only [later,List.length_cons,pow_succ,Nat.mul_add]
      exact ⟨by omega,Nat.add_le_add l.2 r.2⟩

/-- Counts of settings actually tried and Horn scans actually started,
including the last failing scan of each unsatisfiable leaf. -/
theorem resources (F : CNF (Fin n)) (D : Finset (Fin n)) (o : Bits n) :
    (report F D o).leaves≤2^D.card ∧ (report F D o).scans≤(n+1)*(report F D o).leaves := by
  unfold report
  rw [←pins_length D]
  exact tree_budget _ (n+1) (fun v=>⟨rfl,scan_bound _ _ _⟩) _ _

end PhysicalPnp.VerifierMaskHornRecovery
