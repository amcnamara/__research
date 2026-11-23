import PhysicalPnp.ClauseOverlapLadderChain
import PhysicalPnp.SerializedCNFSize
import PhysicalPnp.LocalReferenceSpin

/-! Two private chains meet on every separator. Each edge and each endpoint is
written as four ordinary three-variable clauses. The ordered port list is
independent of every programmed sign. -/
namespace PhysicalPnp.ClauseOverlapLadder

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

inductive Rule where
  | xorEdge (rhs : Bool)
  | pin (bit : Bool)
  deriving DecidableEq

def Rule.output : Rule → Bool → Bool → Bool
  | .xorEdge rhs, x, s => next x s rhs
  | .pin bit, _, _ => bit

structure Group (n : ℕ) where
  left : Fin n
  middle : Fin n
  right : Fin n
  rule : Rule

def Group.row (g : Group n) (p q : Bool) : CNF.Clause (Fin n) :=
  [(g.left,!p), (g.middle,!q), (g.right,g.rule.output p q)]

def Group.emit (g : Group n) : Formula n :=
  [g.row false false, g.row false true, g.row true false, g.row true true]

def Group.Holds (g : Group n) (x : Word n) : Prop :=
  x g.right = g.rule.output (x g.left) (x g.middle)

theorem Group.emit_iff (g : Group n) (x : Word n) : g.emit.eval x = true ↔ g.Holds x := by
  cases h : x g.left <;> cases k : x g.middle <;>
    simp [Group.emit, Group.row, Group.Holds, CNF.eval, CNF.Clause.eval, h, k]

def compile (gs : List (Group n)) : Formula n := gs.flatMap Group.emit

theorem compile_iff (gs : List (Group n)) (x : Word n) :
    (compile gs).eval x=true ↔ ∀ g∈gs, g.Holds x := by
  induction gs with
  | nil => simp [compile, CNF.eval]
  | cons g gs ih =>
    change (g.emit ++ compile gs).eval x = true ↔ _
    simp [CNF.eval_append, Group.emit_iff, ih]

abbrev HalfSite (b : ℕ) := Fin (b+1) ⊕ Fin 2
abbrev Site (b : ℕ) := Fin b ⊕ (HalfSite b ⊕ HalfSite b)

/-- Two padding sites per half enforce endpoint pins on proper three-variable clauses. -/
def count (b : ℕ) := b + ((b+1+2)+(b+1+2))

theorem count_eq (b : ℕ) : count b = 3*b+6 := by unfold count; omega

def index (b : ℕ) : Site b ≃ Fin (count b) :=
  ((Equiv.refl _).sumCongr (((finSumFinEquiv (m:=b+1) (n:=2)).sumCongr
    (finSumFinEquiv (m:=b+1) (n:=2))).trans finSumFinEquiv)).trans finSumFinEquiv

def inlet (side : Bool) (h : HalfSite b) : Site b :=
  if side then .inr (.inr h) else .inr (.inl h)

def separator (i : Fin b) := index b (.inl i)
def node (side : Bool) (j : Fin (b+1)) := index b (inlet side (.inl j))
def pad (b : ℕ) (side : Bool) (k : Fin 2) := index b (inlet side (.inr k))

def edge (side : Bool) (i : Fin b) (rhs : Bool) : Group (count b) :=
  ⟨node side i.castSucc, separator i, node side i.succ, .xorEdge rhs⟩

def lock (side : Bool) (j : Fin (b+1)) (bit : Bool) : Group (count b) :=
  ⟨pad b side 0, pad b side 1, node side j, .pin bit⟩

def halfGroups (side : Bool) (a : Word b) : List (Group (count b)) :=
  lock side 0 false :: ((List.finRange b).map (fun i => edge side i (a i)) ++
    [lock side (Fin.last b) true])

def groups (a d : Word b) := halfGroups false a ++ halfGroups true d
def half (side : Bool) (a : Word b) := compile (halfGroups side a)
def formula (a d : Word b) := compile (groups a d)

def common (x : Word (count b)) : Word b := x ∘ separator
def privateBits (x : Word (count b)) (side : Bool) : Word (b+1) := x ∘ node side

def assignment (s : Word b) (u v : Word (b+1)) : Word (count b) :=
  (Sum.elim s (Sum.elim (Sum.elim u (fun _ => false))
    (Sum.elim v (fun _ => false)))) ∘ (index b).symm

@[simp] theorem common_assignment (s : Word b) (u v : Word (b+1)) :
    common (assignment s u v) = s := by funext i; simp [common,assignment,separator]

@[simp] theorem private_assignment (s : Word b) (u v : Word (b+1)) (side : Bool) :
    privateBits (assignment s u v) side = if side then v else u := by
  cases side <;> funext i <;> simp [privateBits,assignment,node,inlet]

theorem half_eval (side : Bool) (a : Word b) (x : Word (count b)) :
    (half side a).eval x=true ↔ Chain (common x) a (privateBits x side) := by
  rw [half,compile_iff]
  simp only [halfGroups, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, List.mem_singleton, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff₂,
    or_imp, forall_and]
  simp [Group.Holds, edge,lock,Rule.output,Chain,common,privateBits,and_comm]

theorem formula_eval (a d : Word b) (x : Word (count b)) :
    (formula a d).eval x=true ↔
      Chain (common x) a (privateBits x false) ∧ Chain (common x) d (privateBits x true) := by
  change (compile (halfGroups false a ++ halfGroups true d)).eval x = true ↔ _
  rw [show compile (halfGroups false a ++ halfGroups true d) = half false a ++ half true d by
    simp [compile,half]]
  simp only [CNF.eval_append, Bool.and_eq_true,half_eval]

/-- A half accepts precisely one parity class of separator assignments. -/
theorem half_projection (side : Bool) (a s : Word b) :
    (∃ x, common x = s ∧ (half side a).eval x=true) ↔ total s = !total a := by
  constructor
  · rintro ⟨x, hx, good⟩
    have chain := (half_eval side a x).mp good
    rw [hx] at chain
    exact (chain_projection s a).mp ⟨_, chain⟩
  · intro ok
    obtain ⟨u,chain⟩ := (chain_projection s a).mpr ok
    exact ⟨assignment s u u,common_assignment ..,(half_eval ..).mpr (by simpa using chain)⟩

theorem half_sat (hb : 0 < b) (side : Bool) (a : Word b) :
    ∃ x, (half side a).eval x=true := by
  obtain ⟨x,_,pass⟩ := (half_projection side a (marker b (!total a))).mpr (total_marker hb _)
  exact ⟨x,pass⟩

/-- Both private bit strings are recovered by independent prefix scans. -/
def witness (a d : Word b) : Word (count b) :=
  let s := marker b (!total a)
  assignment s (path false s a) (path false s d)

theorem witness_accepts (hb : 0 < b) (a d : Word b) (match_ : total a = total d) :
    (formula a d).eval (witness a d)=true := by
  let s := marker b (!total a)
  have pa : total s = !total a := total_marker hb _
  have chain (r : Word b) (ha : total s = !total r) : Chain s r (path false s r) := by
    obtain ⟨u, lo, hi, steps⟩ := (chain_projection s r).mpr ha
    have eq := path_unique s r u steps
    rw [lo] at eq
    rw [←eq]
    exact ⟨lo,hi,steps⟩
  apply (formula_eval ..).mpr
  simpa [witness,s] using And.intro (chain a pa) (chain d (pa.trans (congrArg Bool.not match_)))

theorem joined_sat_iff (hb : 0 < b) (a d : Word b) :
    (∃ x, (formula a d).eval x=true) ↔ total a = total d := by
  constructor
  · rintro ⟨x,good⟩
    obtain ⟨l,r⟩ := (formula_eval a d x).mp good
    have h := ((chain_projection _ _).mp ⟨_,l⟩).symm.trans ((chain_projection _ _).mp ⟨_,r⟩)
    simpa using congrArg Bool.not h
  · exact fun h => ⟨_,witness_accepts hb a d h⟩

/-- The degenerate zero-edge ladder has its two opposite pins at the same node. -/
theorem zero_edges (a d : Word 0) (x : Word (count 0)) : (formula a d).eval x=false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨⟨lo,hi,_⟩,_⟩ := (formula_eval a d x).mp pass
  simp [Fin.last_zero,lo] at hi

theorem constant_fails (side : Bool) (a : Word b) (v : Bool) :
    (half side a).eval (fun _ => v)=false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨lo,hi,_⟩ := (half_eval ..).mp pass
  change v=false at lo
  change v=true at hi
  simp_all

theorem change_left (hb : 0 < b) (a d : Word b) (i : Fin b) :
    (∃ x, (formula (toggle a i) d).eval x=true) ↔ ¬ ∃ x, (formula a d).eval x=true := by
  rw [joined_sat_iff hb,joined_sat_iff hb,total_toggle]
  cases total a <;> cases total d <;> decide

theorem change_right (hb : 0 < b) (a d : Word b) (i : Fin b) :
    (∃ x, (formula a (toggle d i)).eval x=true) ↔ ¬ ∃ x, (formula a d).eval x=true := by
  rw [joined_sat_iff hb,joined_sat_iff hb,total_toggle]
  cases total a <;> cases total d <;> decide

end PhysicalPnp.ClauseOverlapLadder
