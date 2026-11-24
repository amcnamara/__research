import PhysicalPnp.ClauseSyndromeReplica
import Mathlib.Data.List.Rotate

/-! Actual legal replica settings admit a cyclic block shift at the shared
junctions. Flat tapes and their division into equally sized boards are in
explicit bijection, including zero-cell boards. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Rotation

open scoped symmDiff

abbrev Tape (cs : List (Cell r)) (t : Signal r) :=
  {ks : List Choice // reading cs ks = some t}

private def combine : Option (Signal r) → Option (Signal r) → Option (Signal r)
  | some a, some b => some (a ∆ b)
  | _, _ => none

/-- Check each complete block under the original reader and add its syndrome. -/
def tally (cs : List (Cell r)) : List (List Choice) → Option (Signal r)
  | [] => some ∅
  | ks::ss => combine (reading cs ks) (tally cs ss)

abbrev Settings (cs : List (Cell r)) (k : ℕ) (t : Signal r) :=
  {ss : List (List Choice) // ss.length = k ∧ tally cs ss = some t}

def chunks {α : Type*} (width : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | k+1, ks => ks.take width :: chunks width k (ks.drop width)

@[simp] theorem chunks_length {α : Type*} (b k : ℕ) (ks : List α) :
    (chunks b k ks).length = k := by
  induction k generalizing ks with
  | zero => rfl
  | succ k ih => simp [chunks,ih]

theorem valid_length (cs : List (Cell r)) (ks : List Choice) (t : Signal r)
    (hit : reading cs ks = some t) : ks.length = cs.length := by
  induction cs generalizing ks t with
  | nil => cases ks <;> simp_all [reading]
  | cons c cs ih =>
    cases ks with
    | nil => simp [reading] at hit
    | cons k ks =>
      obtain ⟨v,ok,_⟩ := Option.map_eq_some_iff.mp hit
      simpa using ih ks v ok

private theorem cut_read (cs ds : List (Cell r)) (ks : List Choice) :
    reading (cs++ds) ks = combine (reading cs (ks.take cs.length)) (reading ds (ks.drop cs.length)) := by
  induction cs generalizing ks with
  | nil => cases h : reading ds ks <;> simp [reading,combine,h]
  | cons c cs ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      change (reading (cs++ds) ks).map (fun t => c.read k ∆ t) =
        combine ((reading cs (ks.take cs.length)).map (fun t => c.read k ∆ t)) (reading ds (ks.drop cs.length))
      rw [ih]
      cases reading cs (ks.take cs.length) <;> cases reading ds (ks.drop cs.length) <;>
        simp [combine,symmDiff_assoc]

/-- Splitting a successful flat physical tape recovers valid blocks and every
one of its original choices. -/
theorem chunks_success (cs : List (Cell r)) (k : ℕ) (ks : List Choice) (t : Signal r)
    (ok : reading (copies cs k) ks = some t) :
    tally cs (chunks cs.length k ks) = some t ∧ (chunks cs.length k ks).flatten = ks := by
  induction k generalizing ks t with
  | zero => cases ks <;> simp_all [copies,reading,chunks,tally]
  | succ k ih =>
    change reading (cs ++ copies cs k) ks = some t at ok
    rw [cut_read] at ok
    cases a : reading cs (ks.take cs.length) <;> cases b : reading (copies cs k) (ks.drop cs.length) <;>
      simp [a,b,combine] at ok
    obtain ⟨tail,flat⟩ := ih _ _ b
    simp [chunks,tally,a,tail,combine,flat,ok]

/-- Concatenating successful blocks yields a successful physical tape with
the displayed blocks as its unique decomposition. -/
theorem flatten_success (cs : List (Cell r)) (ss : List (List Choice)) (t : Signal r)
    (ok : tally cs ss = some t) :
    reading (copies cs ss.length) ss.flatten = some t ∧ chunks cs.length ss.length ss.flatten = ss := by
  induction ss generalizing t with
  | nil => simpa [copies,reading,chunks,tally] using ok
  | cons ks ss ih =>
    change combine (reading cs ks) (tally cs ss) = some t at ok
    cases a : reading cs ks <;> cases b : tally cs ss <;> simp [a,b,combine] at ok
    obtain ⟨tail,back⟩ := ih _ b
    refine ⟨?_,?_⟩
    · simpa [ok] using reading_append cs (copies cs ss.length) ks ss.flatten _ _ a tail
    · have size := valid_length cs ks _ a
      simp only [List.length_cons,List.flatten_cons,chunks]
      rw [← size,List.take_left,List.drop_left,size,back]

def tapeEquiv (cs : List (Cell r)) (k : ℕ) (t : Signal r) : Settings cs k t ≃ Tape (copies cs k) t where
  toFun z := ⟨z.val.flatten, by
    simpa only [z.property.1] using (flatten_success cs z.val t z.property.2).1⟩
  invFun z := ⟨chunks cs.length k z.val,chunks_length ..,(chunks_success cs k z.val t z.property).1⟩
  left_inv z := Subtype.ext (by
    change chunks cs.length k z.val.flatten = z.val
    simpa only [z.property.1] using (flatten_success cs z.val t z.property.2).2)
  right_inv z := Subtype.ext (chunks_success cs k z.val t z.property).2

theorem tally_perm (cs : List (Cell r)) {bs ds : List (List Choice)} (p : bs.Perm ds) :
    tally cs bs = tally cs ds := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [tally,ih]
  | swap a b l =>
    simp only [tally]
    cases reading cs a <;> cases reading cs b <;> cases tally cs l <;> simp [combine,symmDiff_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

def turn (cs : List (Cell r)) (k : ℕ) (t : Signal r) (n : ℕ) (z : Settings cs k t) : Settings cs k t :=
  ⟨z.val.rotate n, by simpa using z.property.1, (tally_perm cs (z.val.rotate_perm n)).trans z.property.2⟩

/-- Move the first complete board to the end of the original, untagged tape. -/
def move (cs : List (Cell r)) (ks : List Choice) := ks.rotate cs.length

theorem flatten_turn (cs : List (Cell r)) (ss : List (List Choice)) (t : Signal r)
    (ok : tally cs ss = some t) : (ss.rotate 1).flatten = move cs ss.flatten := by
  cases ss with
  | nil => simp [move]
  | cons ks ss =>
    change combine (reading cs ks) (tally cs ss) = some t at ok
    cases a : reading cs ks with
    | none => simp [a,combine] at ok
    | some v =>
      have size := valid_length cs ks v a
      simp [move,←size]

theorem move_success (cs : List (Cell r)) (k : ℕ) (t : Signal r) (ks : List Choice)
    (ok : reading (copies cs k) ks = some t) : reading (copies cs k) (move cs ks) = some t := by
  let z := (tapeEquiv cs k t).symm ⟨ks,ok⟩
  have flat : z.val.flatten = ks := (chunks_success cs k ks t ok).2
  have same := ((tapeEquiv cs k t) (turn cs k t 1 z)).property
  change reading (copies cs k) (z.val.rotate 1).flatten = some t at same
  rwa [flatten_turn cs _ t z.property.2,flat] at same

end PhysicalPnp.ClauseSyndrome.Replica.Rotation
