import PhysicalPnp.Frontier

/-! Exact energy counts for signed equality graphs given a parent-ordered spanning tree.
The remaining bonds supply one independent fundamental cycle each, including loops.
Vertex zero is the reference spin. The zero-defect case is signed-graph balance.
[Harary, 1953](https://doi.org/10.1307/mmj/1028989917) -/
namespace PhysicalPnp.IsingSyndrome

abbrev Bits (n : ℕ) := Fin n → Bool

structure Edge (v : ℕ) where
  left : Fin v
  right : Fin v
  negative : Bool
  deriving DecidableEq, Repr

def Edge.bad (e : Edge v) (x : Bits v) := x e.left ^^ x e.right ^^ e.negative

inductive Tree : ℕ → Type where
  | root : Tree 0
  | attach {n : ℕ} (tail : Tree n) (parent : Fin (n+1)) (negative : Bool) : Tree (n+1)

/-- Tree errors are listed in leaf-elimination order, newest bond first. -/
def treeErrors : {n : ℕ} → Tree n → Bits (n+1) → Bits n
  | 0, .root, _ => Fin.elim0
  | n+1, .attach T p s, x =>
    Fin.cons ((x (Fin.last (n+1)) ^^ x p.castSucc) ^^ s) (treeErrors T (Fin.init x))

def restore : {n : ℕ} → Tree n → Bool → Bits n → Bits (n+1)
  | 0, .root, b, _ => fun _ => b
  | _+1, .attach T p s, b, e =>
    let x := restore T b (Fin.tail e)
    Fin.snoc x ((e 0 ^^ s) ^^ x p)

private theorem cancel (a b c : Bool) : ((((a ^^ b) ^^ c) ^^ c) ^^ b) = a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem restore_errors (T : Tree n) (x : Bits (n+1)) : restore T (x 0) (treeErrors T x) = x := by
  induction T with
  | root => funext i; exact congrArg x (Fin.ext (by omega) : (0 : Fin 1) = i)
  | @attach n T p s ih =>
    have rest : restore T (x 0) (treeErrors T (Fin.init x)) = Fin.init x := ih (Fin.init x)
    simp only [treeErrors, restore, Fin.tail_cons, Fin.cons_zero, rest]
    change Fin.snoc (Fin.init x) ((((x (Fin.last _) ^^ x p.castSucc) ^^ s) ^^ s) ^^ x p.castSucc) = x
    rw [cancel, Fin.snoc_init_self]

theorem errors_restore (T : Tree n) (b : Bool) (e : Bits n) : treeErrors T (restore T b e) = e := by
  induction T with
  | root => exact Subsingleton.elim _ _
  | attach T p s ih =>
    simp only [treeErrors, restore, Fin.snoc_last, Fin.snoc_castSucc, cancel, Fin.init_snoc,
      ih, Fin.cons_self_tail]

theorem restore_reference (T : Tree n) (b : Bool) (e : Bits n) : restore T b e 0 = b := by
  induction T with
  | root => rfl
  | @attach n T p s ih =>
    change @Fin.snoc (n+1) (fun _ => Bool) _ _ (Fin.castSucc (0 : Fin (n+1))) = b
    rw [Fin.snoc_castSucc]
    exact ih _

/-- One configuration for each tree error vector and fixed reference. -/
def pinnedEquiv (T : Tree n) (b : Bool) : Bits n ≃ {x : Bits (n+1) // x 0=b} where
  toFun e := ⟨restore T b e, restore_reference T b e⟩
  invFun x := treeErrors T x.val
  left_inv := errors_restore T b
  right_inv x := Subtype.ext ((congrArg (fun q => restore T q (treeErrors T x.val)) x.property).symm.trans
    (restore_errors T x.val))

/-- Freeing the gauge bit gives two configurations for each tree error vector. -/
def freeEquiv (T : Tree n) : Bits (n+1) ≃ Bool × Bits n where
  toFun x := (x 0, treeErrors T x)
  invFun z := restore T z.1 z.2
  left_inv := restore_errors T
  right_inv z := Prod.ext (restore_reference T z.1 z.2) (errors_restore T z.1 z.2)

private def redirect (p : Fin (n+1)) : Fin (n+2) → Fin (n+1) := Fin.lastCases p id

def touches (e : Edge (n+2)) : Bool :=
  (e.left == Fin.last (n+1)) ^^ (e.right == Fin.last (n+1))

/-- Reroute both endpoints of a chord after removing the newest tree vertex. -/
def contract (p : Fin (n+1)) (s : Bool) (e : Edge (n+2)) : Edge (n+1) :=
  ⟨redirect p e.left, redirect p e.right, e.negative ^^ (touches e && s)⟩

private theorem endpoint (p : Fin (n+1)) (x : Bits (n+2)) (i : Fin (n+2)) :
    x i = (Fin.init x (redirect p i) ^^ ((i == Fin.last (n+1)) && (x (Fin.last (n+1)) ^^ x p.castSucc))) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [redirect, Fin.lastCases_last, Fin.init, beq_self_eq_true, Bool.true_and]
    cases x (Fin.last (n+1)) <;> cases x p.castSucc <;> rfl
  · have ne : (j.castSucc == Fin.last (n+1)) = false := beq_eq_false_iff_ne.mpr (Fin.castSucc_ne_last j)
    simp [redirect, Fin.init, ne]

private theorem contract_logic : ∀ (a b l r u v j s : Bool),
    ((a ^^ (l && (u ^^ v))) ^^ (b ^^ (r && (u ^^ v))) ^^ j) =
      ((a ^^ b ^^ (j ^^ ((l ^^ r) && s))) ^^ ((l ^^ r) && ((u ^^ v) ^^ s))) := by decide

theorem contract_bad (p : Fin (n+1)) (s : Bool) (e : Edge (n+2)) (x : Bits (n+2)) :
    e.bad x = ((contract p s e).bad (Fin.init x) ^^
      (touches e && ((x (Fin.last (n+1)) ^^ x p.castSucc) ^^ s))) := by
  change (x e.left ^^ x e.right ^^ e.negative) = _
  calc _ = ((Fin.init x (redirect p e.left) ^^ ((e.left == Fin.last (n+1)) && (x (Fin.last _) ^^ x p.castSucc))) ^^
           (Fin.init x (redirect p e.right) ^^ ((e.right == Fin.last (n+1)) && (x (Fin.last _) ^^ x p.castSucc))) ^^ e.negative) :=
             congrArg₂ (fun a b => a ^^ b ^^ e.negative) (endpoint p x e.left) (endpoint p x e.right)
       _ = _ := contract_logic ..

/-- The identity block for chord errors is implicit. A step stores one materialized
column for a tree error. The final vector is the signed cycle parity. -/
inductive Code (k : ℕ) : ℕ → Type where
  | final (target : Vector Bool k) : Code k 0
  | step {n : ℕ} (column : Vector Bool k) (tail : Code k n) : Code k (n+1)

def compile : {n : ℕ} → Tree n → Vector (Edge (n+1)) k → Code k n
  | _, .root, chords => .final (chords.map Edge.negative)
  | _, .attach T p s, chords => .step (chords.map touches) (compile T (chords.map (contract p s)))

def Code.residual : {n : ℕ} → Code k n → Bits n → Bits k
  | _, .final t, _ => fun j => t[j.val]
  | _, .step col tail, e => fun j => tail.residual (Fin.tail e) j ^^ (col[j.val] && e 0)

theorem compile_correct (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) (j : Fin k) :
    (compile T chords).residual (treeErrors T x) j = chords[j.val].bad x := by
  induction T with
  | root =>
    have same : chords[j.val].left = chords[j.val].right := Fin.ext (by omega)
    simp only [compile, Code.residual, Vector.getElem_map, Edge.bad, same]
    cases x chords[j.val].right <;> cases chords[j.val].negative <;> rfl
  | attach T p s ih =>
    simp only [compile, Code.residual, treeErrors, Fin.tail_cons, Fin.cons_zero, ih,
      Vector.getElem_map]
    exact (contract_bad p s _ x).symm

/-- A prescribed vector of errors is physically realizable exactly when its chord
bits equal the computed residual. The gauge-fixed realization is unique. -/
theorem realizable_iff (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : Bool) (e : Bits n) (c : Bits k) :
    (∃! x : Bits (n+1), x 0=b ∧ treeErrors T x=e ∧ ∀ j : Fin k, chords[j.val].bad x=c j) ↔
      (compile T chords).residual e = c := by
  constructor
  · rintro ⟨x, ⟨_,h,hc⟩, _⟩
    funext j
    rw [← h, compile_correct, hc]
  · intro h
    refine ⟨restore T b e, ⟨restore_reference T _ _, errors_restore T _ _, ?_⟩, ?_⟩
    · intro j
      rw [← compile_correct T chords, errors_restore, h]
    · rintro y ⟨hb, he, _⟩
      have rec := restore_errors T y
      rwa [hb, he, eq_comm] at rec

def hamming {n : ℕ} (a : Bits n) : ℕ := ((List.ofFn a).filter id).length

theorem hamming_cons (b : Bool) (a : Bits n) :
    hamming (Fin.cons b a) = (if b then 1 else 0) + hamming a := by
  cases b <;> simp [hamming, List.ofFn_succ, Fin.tail, Nat.add_comm]

def energy (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) :=
  hamming (treeErrors T x) + hamming (fun j : Fin k => chords[j.val].bad x)

def Edge.lift (e : Edge v) : Edge (v+1) := ⟨e.left.castSucc, e.right.castSucc, e.negative⟩

def treeEdges : {n : ℕ} → Tree n → List (Edge (n+1))
  | _, .root => []
  | n+1, .attach T p s => ⟨Fin.last (n+1), p.castSucc, s⟩ :: (treeEdges T).map Edge.lift

def rawEdges (T : Tree n) (chords : Vector (Edge (n+1)) k) := treeEdges T ++ chords.toList

theorem tree_edge_list (T : Tree n) (x : Bits (n+1)) :
    (treeEdges T).map (fun e => e.bad x) = List.ofFn (treeErrors T x) := by
  induction T with
  | root => simp [treeEdges]
  | attach T p s ih =>
    rw [treeEdges, List.map_cons, List.map_map, treeErrors, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact congrArg (List.cons _) (ih (Fin.init x))

theorem raw_energy (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) :
    energy T chords x = ((rawEdges T chords).filter (fun e => e.bad x)).length := by
  have chordList : chords.toList.map (fun e => e.bad x) =
      List.ofFn (fun j : Fin k => chords[j.val].bad x) := by
    apply List.ext_getElem (by simp)
    intro i h h'
    simp
  have tr := congrArg (fun l : List Bool => (l.filter id).length) (tree_edge_list T x)
  have ch := congrArg (fun l : List Bool => (l.filter id).length) chordList
  simp only [List.filter_map, List.length_map, Function.id_comp] at tr ch
  simp only [energy, hamming, rawEdges, List.filter_append, List.length_append]
  exact congrArg₂ Nat.add tr.symm ch.symm

theorem tree_size (T : Tree n) : (treeEdges T).length = n := by
  induction T <;> simp [treeEdges, *]

theorem raw_size (T : Tree n) (chords : Vector (Edge (n+1)) k) : (rawEdges T chords).length = n+k := by
  simp [rawEdges, tree_size]

def Code.target : {n : ℕ} → Code k n → Bits k
  | _, .final t => fun j => t[j.val]
  | _, .step _ C => C.target

def Code.linear : {n : ℕ} → Code k n → Bits n → Bits k
  | _, .final _, _ => fun _ => false
  | _, .step col C, e => fun j => C.linear (Fin.tail e) j ^^ (col[j.val] && e 0)

/-- The k chord-error columns form an identity block in the parity check matrix. -/
def Code.syndrome (C : Code k n) (tree : Bits n) (chord : Bits k) : Bits k :=
  fun j => C.linear tree j ^^ chord j

private theorem residual_split (C : Code k n) (e : Bits n) (j : Fin k) :
    C.residual e j = (C.target j ^^ C.linear e j) := by
  induction C with
  | final t => simp [Code.target, Code.residual, Code.linear]
  | step col C ih => simp only [Code.target, Code.residual, Code.linear, ih, Bool.xor_assoc]

theorem syndrome_realizable (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : Bool) (e : Bits n) (c : Bits k) :
    (∃! x : Bits (n+1), x 0=b ∧ treeErrors T x=e ∧ ∀ j : Fin k, chords[j.val].bad x=c j) ↔
      (compile T chords).syndrome e c = (compile T chords).target := by
  rw [realizable_iff, funext_iff, funext_iff]
  apply forall_congr'
  intro j
  rw [residual_split]
  change (_ ^^ _) = c j ↔ (_ ^^ c j) = _
  cases (compile T chords).target j <;> cases (compile T chords).linear e j <;> cases c j <;> decide

end PhysicalPnp.IsingSyndrome
