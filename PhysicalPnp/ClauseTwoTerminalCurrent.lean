import PhysicalPnp.ClauseTwoTerminalContacts
import Mathlib.Algebra.BigOperators.Fin

/-! Signed integer currents on the same four-endpoint switch records. Two
legal tapes can be added to measure a two-frame average with no rounding. -/
namespace PhysicalPnp.ClauseTwoTerminal.Current

open ClauseSyndrome (Choice)
open scoped BigOperators

def point (a i : Fin r) : ℤ := if a.val=i.val then 1 else 0

def through (a : Arc r) (i : Fin r) : ℤ := point a.dst i-point a.src i

def localCurrent (c : Contact r) (a : Choice) (j : Fin r) : ℤ :=
  match a with | .off=>0 | .left=>through c.left j | .right=>through c.right j

/-- A caller checking a whole tape also requires one choice per contact. -/
def reading : List (Contact r) → List Choice → Fin r → ℤ
  | c::cs,a::ks,j => localCurrent c a j+reading cs ks j
  | _,_,_ => 0

private theorem read_append (cs ds : List (Contact r)) (ks ls : List Choice) (j : Fin r) (len : ks.length=cs.length) :
    reading (cs++ds) (ks++ls) j=reading cs ks j+reading ds ls j := by
  induction cs generalizing ks with
  | nil => simp_all [reading]
  | cons c cs ih =>
    cases ks with
    | nil => simp at len
    | cons k ks =>
      simp only [List.length_cons,Nat.add_left_inj] at len
      simp [reading,ih ks len,add_assoc]

def roots (W : Wiring v c q) (ids : List (Fin q)) (j : Fin (Size v c q)) : ℤ :=
  ∑ i : Fin v, (through (rootArc W ids i true) j+through (rootArc W ids i false) j)

def extras (W : Wiring v c q) (keep : Fin q→Bool) : List (Fin q)→Fin (Size v c q)→ℤ
  | [],_=>0
  | k::ks,j=>
    through (occurrenceContact W k ks).left j +
      (if keep k then through (occurrenceContact W k ks).right j else 0) + extras W keep ks j

def first (v : ℕ) (ids : List (Fin q)) : List Choice :=
  (List.finRange v).map (fun _=>.left) ++ ids.map (fun _=>.left)

def second (v : ℕ) (ids : List (Fin q)) (keep : Fin q→Bool) : List Choice :=
  (List.finRange v).map (fun _=>.right) ++ ids.map (fun k=>if keep k then .right else .off)

theorem lengths (W : Wiring v c q) (ids : List (Fin q)) (keep : Fin q→Bool) :
    (first v ids).length=(contacts W ids).length ∧ (second v ids keep).length=(contacts W ids).length := by
  have len := congrArg List.length (sensors W ids)
  simp only [List.length_map,slots] at len
  simp [first,second,len]

theorem two_frames (W : Wiring v c q) (ids : List (Fin q)) (keep : Fin q→Bool) (j : Fin (Size v c q)) :
    reading (contacts W ids) (first v ids) j + reading (contacts W ids) (second v ids keep) j =
    roots W ids j + extras W keep ids j := by
  have rs (is : List (Fin v)) :
      reading (is.map (rootContact W ids)) (is.map (fun _=>Choice.left)) j+
      reading (is.map (rootContact W ids)) (is.map (fun _=>Choice.right)) j =
      (is.map (fun i=>through (rootArc W ids i true) j+through (rootArc W ids i false) j)).sum := by
    induction is with
    | nil=>simp [reading]
    | cons i is ih=>
      simp only [List.map_cons,reading,localCurrent,rootContact,List.sum_cons]
      omega
  have es (ks : List (Fin q)) :
      reading (laterContacts W ks) (ks.map (fun _=>Choice.left)) j+
      reading (laterContacts W ks) (ks.map (fun k=>if keep k then .right else .off)) j=
      extras W keep ks j := by
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      cases h : keep k <;> simp only [List.map_cons,laterContacts,reading,extras,h,Bool.false_eq_true,
        if_false,if_true,localCurrent] <;> omega
  have rootEq := rs (List.finRange v)
  have rootSum (f : Fin v→ℤ) : ((List.finRange v).map f).sum=∑ i, f i := by
    rw [←List.ofFn_id,List.map_ofFn,List.sum_ofFn]; rfl
  rw [rootSum] at rootEq
  unfold contacts first second
  rw [read_append _ _ _ _ _ (by simp),read_append _ _ _ _ _ (by simp)]
  unfold roots
  have tailEq := es ids
  omega

private theorem roots_step (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (j : Fin (Size v c q)) :
    roots W (k::ks) j=roots W ks j-through (occurrenceContact W k ks).left j := by
  let d := through (occurrenceContact W k ks).left j
  have update (i : Fin v) :
      through (rootArc W (k::ks) i true) j+through (rootArc W (k::ks) i false) j=
      (through (rootArc W ks i true) j+through (rootArc W ks i false) j) -
        (if i=(W k).variableId then d else 0) := by
    by_cases hi : i=(W k).variableId
    · subst i
      cases b : (W k).blocked <;> simp [d,through,rootArc,occurrenceContact,tip,b] <;> ring
    · simp [d,through,rootArc,occurrenceContact,tip,hi]
  simp only [roots,update,Finset.sum_sub_distrib]
  simp [d]

theorem balance (W : Wiring v c q) (ids : List (Fin q)) (keep : Fin q→Bool) (j : Fin (Size v c q)) :
    roots W ids j+extras W keep ids j =
      2*(∑i : Fin v, through (stageArc q (variableStage c i)) j) +
      (ids.map (fun k=>if keep k then through (stageArc q (clauseStage v (W k).clauseId)) j else 0)).sum := by
  induction ids with
  | nil => simp [roots,extras,rootArc,tip,stageArc,Finset.sum_add_distrib,two_mul]
  | cons k ks ih =>
    simp only [roots_step,extras,List.map_cons,List.sum_cons,occurrenceContact] at *
    omega

theorem chain (s q : ℕ) (j : Fin (s+1+q)) :
    (∑i : Fin s, through (stageArc q i) j)=
      through ⟨port q (0 : Fin (s+1)),port q (Fin.last s)⟩ j := by
  let f (i : ℕ) : ℤ := if i=j.val then 1 else 0
  have telescope (n : ℕ) : ∑k∈Finset.range n, (f (k+1)-f k)=f n-f 0 := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih]; ring
  change (∑i : Fin s, (f (i.val+1)-f i.val))=f s-f 0
  rw [Fin.sum_univ_eq_sum_range (fun k=>f (k+1)-f k)]
  exact telescope s

end PhysicalPnp.ClauseTwoTerminal.Current
