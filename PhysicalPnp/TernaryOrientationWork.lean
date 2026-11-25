import PhysicalPnp.TernaryOrientationRaw

/-! A finite list of elementary chart tests checks every record exactly
once, and compares each ordered pair of bridge sources. The count below
is in indexed tests with the given numberings and address lookups. -/
namespace PhysicalPnp.TernaryOrientation.Cycles.Work

inductive Test (p q s : ℕ) where
  | parity (b : Fin p)
  | height (j : Fin q)
  | pair (i j : Fin q)
  | edge (u : Fin s)
  deriving DecidableEq

def tests (p q s : ℕ) : List (Test p q s) := List.ofFn .parity ++ List.ofFn .height ++
  (List.ofFn (fun i : Fin q => List.ofFn fun j : Fin q => Test.pair i j)).flatten ++ List.ofFn .edge

theorem covers (t : Test p q s) : t∈tests p q s := by
  cases t <;> simp [tests,List.mem_ofFn,List.mem_flatten]

theorem test_count (p q s : ℕ) : (tests p q s).length=p+q+q*q+s := by
  simp [tests,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def,add_assoc]

structure Report where
  pass : Bool
  calls : ℕ
  deriving Repr

def scan (ask : α → Bool) : List α → Report
  | [] => ⟨true,0⟩
  | t::ts => let tail := scan ask ts; ⟨ask t && tail.pass,tail.calls+1⟩

private theorem scan_spec (ask : α → Bool) (xs : List α) :
    ((scan ask xs).pass=true ↔ ∀ t∈xs,ask t=true) ∧ (scan ask xs).calls=xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons t ts ih => simp [scan,ih.1,ih.2]

variable {B J V : Type*} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] [DecidableEq V]

def ask (blocks : Fin p ≃ B) (junctions : Fin q ≃ J) (len : B → ℕ) (bridge : Graph (Vertex len) J)
    (h : B → ℕ) (names : Vertex len ≃ V) (ids : Edge len J ≃ Fin s) (G : Graph V (Fin s)) : Test p q s → Bool
  | .parity b => decide ((len (blocks b)+1)%2=0)
  | .height j => decide (h (bridge.src (junctions j)).1 < h (bridge.dst (junctions j)).1)
  | .pair i j => decide (bridge.src (junctions i)=bridge.src (junctions j) → i=j)
  | .edge u => samePair (G.src u) (G.dst u) (names ((graph len bridge).src (ids.symm u))) (names ((graph len bridge).dst (ids.symm u)))

def report (blocks : Fin p ≃ B) (junctions : Fin q ≃ J) (len : B → ℕ) (bridge : Graph (Vertex len) J)
    (h : B → ℕ) (names : Vertex len ≃ V) (ids : Edge len J ≃ Fin s) (G : Graph V (Fin s)) : Report :=
  scan (ask blocks junctions len bridge h names ids G) (tests p q s)

omit [Fintype B] [Fintype J] [DecidableEq J] in
theorem calls (blocks : Fin p ≃ B) (junctions : Fin q ≃ J) (len : B → ℕ) (bridge : Graph (Vertex len) J)
    (h : B → ℕ) (names : Vertex len ≃ V) (ids : Edge len J ≃ Fin s) (G : Graph V (Fin s)) :
    (report blocks junctions len bridge h names ids G).calls=p+q+q*q+s :=
  (scan_spec _ _).2.trans (test_count p q s)

theorem report_iff (blocks : Fin p ≃ B) (junctions : Fin q ≃ J) (len : B → ℕ) (bridge : Graph (Vertex len) J)
    (h : B → ℕ) (names : Vertex len ≃ V) (ids : Edge len J ≃ Fin s) (G : Graph V (Fin s)) :
    (report blocks junctions len bridge h names ids G).pass=true ↔ audit len bridge h=true ∧ checkPairs names ids bridge G=true := by
  rw [report,(scan_spec ..).1]
  simp only [covers,forall_const,audit,checkPairs,decide_eq_true_eq]
  constructor
  · intro all
    refine ⟨⟨fun b => ?_,fun j => ?_,fun i j eq => ?_⟩,fun u => ?_⟩
    · simpa [ask] using all (.parity (blocks.symm b))
    · simpa [ask] using all (.height (junctions.symm j))
    · apply junctions.symm.injective
      have pair := all (.pair (junctions.symm i) (junctions.symm j))
      simpa [ask,eq] using pair
    · simpa [ask] using all (.edge (ids u))
  · rintro ⟨⟨even,up,unique⟩,edge⟩ t
    cases t with
    | parity b => exact decide_eq_true (even _)
    | height j => exact decide_eq_true (up _)
    | pair i j => exact decide_eq_true (fun e => junctions.injective (unique _ _ e))
    | edge u => simpa [ask] using edge (ids.symm u)

end PhysicalPnp.TernaryOrientation.Cycles.Work
