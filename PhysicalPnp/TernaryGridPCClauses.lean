import PhysicalPnp.TernaryGridPCFiles
import Mathlib.Algebra.MvPolynomial.Rename

/-! Polynomial calculus directly on the Boolean names and clauses returned by
the raw parser. A clause supplies its false-indicator product as a polynomial
equation. Each raw axiom is derived from the canonical indicator axioms in
degree at most three. -/
namespace PhysicalPnp.TernaryGridPC.Files

open Std.Sat MvPolynomial
open IncidenceBag.Color (Edges)

noncomputable section

def falseTerm (l : I × Bool) : Poly I := if l.2 then 1-X l.1 else X l.1

def falseProduct (c : CNF.Clause I) : Poly I := (c.map falseTerm).prod

theorem falseProduct_bits (c : CNF.Clause I) (a : I → Bool) :
    eval (fun i => if a i then 1 else 0) (falseProduct c) = if c.eval a then 0 else 1 := by
  induction c with
  | nil => simp [falseProduct, CNF.Clause.eval]
  | cons l c ih =>
    obtain ⟨i,b⟩ := l
    change eval _ (falseTerm (i,b) * falseProduct c) =
      if ((a i == b) || CNF.Clause.eval a c) then 0 else 1
    rw [map_mul, ih]
    cases bit : a i <;> cases b <;> simp [falseTerm, bit]

inductive ClauseAxiom (F : CNF I) : Poly I → Prop
  | boolean (v : I) : ClauseAxiom F (X v ^ 2 - X v)
  | clause {c} (here : c ∈ F) : ClauseAxiom F (falseProduct c)

theorem falseProduct_relabel (f : I → J) (c : CNF.Clause I) :
    falseProduct (c.relabel f) = rename f (falseProduct c) := by
  induction c with
  | nil => simp [falseProduct, CNF.Clause.relabel]
  | cons l c ih =>
    obtain ⟨i,b⟩ := l
    change falseTerm (f i,b) * falseProduct (CNF.Clause.relabel f c) =
      rename f (falseTerm (i,b) * falseProduct c)
    rw [map_mul, ih]
    congr 1
    cases b <;> simp [falseTerm]

private theorem bool_input (es : Edges n) (z : Fin n × Fin 3) :
    Derives (IndicatorAxiom es) 3 (X z^2-X z) := by
  rcases z with ⟨v,i⟩
  exact .initial (.boolean v i) ((totalDegree_sub ..).trans (by simp))

private theorem distinct_input (es : Edges n) (v : Fin n) (i j : Fin 3) (hne : i ≠ j) :
    Derives (IndicatorAxiom es) 2 (X (v,i) * X (v,j)) :=
  .initial (.distinct v i j hne) ((totalDegree_mul ..).trans (by simp))

theorem positive_clause (es : Edges n) (v : Fin n) :
    Derives (IndicatorAxiom es) 3 (falseProduct (atLeast v)) := by
  let x : Fin 3 → Indicators (Fin n) := fun i => X (v,i)
  have pair (i j : Fin 3) (h : i ≠ j) : Derives (IndicatorAxiom es) 2 (x i * x j) :=
    distinct_input es v i j h
  have all : Derives (IndicatorAxiom es) 1 (oneColor v) := by
    apply Derives.initial (.one v)
    exact (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans
      (max_le ((totalDegree_add ..).trans (by simp [indicator])) (by simp [indicator]))) (by simp))
  have triple := Derives.variableMul (v,0) ((pair 1 2 (by decide)).weaken (by decide : 2 ≤ 3))
    ((totalDegree_mul ..).trans (by simpa only [totalDegree_X] using
      (Nat.add_le_add_left (pair 1 2 (by decide)).degree 1)))
  have pairs := ((pair 0 1 (by decide)).add (pair 0 2 (by decide))).add (pair 1 2 (by decide))
  have result := ((pairs.weaken (by decide : 2 ≤ 3)).sub (all.weaken (by decide))).sub triple
  convert result using 1
  simp [atLeast, falseProduct, falseTerm, oneColor, indicator, x]
  ring

private theorem forbid_product (i j : I) : falseProduct (exclude i j) = X i * X j := by
  simp [exclude, falseProduct, falseTerm]

private theorem vertex_clause (es : Edges n) (v : Fin n) {c}
    (here : c ∈ vertex v) : Derives (IndicatorAxiom es) 3 (falseProduct c) := by
  simp only [vertex, List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl | rfl | rfl
  · exact positive_clause es v
  all_goals
    rw [forbid_product]
    exact (distinct_input es v _ _ (by decide)).weaken (by decide)

private theorem edge_clause (es : Edges n) {e} (he : e ∈ es) {c}
    (here : c ∈ edge e) : Derives (IndicatorAxiom es) 3 (falseProduct c) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp here
  rw [forbid_product]
  exact .initial (.edge he i) ((totalDegree_mul ..).trans (by simp))

theorem clause_line (es : Edges n) {c} (here : c ∈ formula es) :
    Derives (IndicatorAxiom es) 3 (falseProduct c) := by
  rcases List.mem_append.mp here with a | b
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp a
    exact vertex_clause es v hv
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp b
    exact edge_clause es he hc

def address (z : Fin n × Fin 3) : ℕ := (finProdFinEquiv z).val

/-- A total renaming for any polynomial line on natural-number variables,
including a multiplication that mentions an address absent from the file. -/
def name (h : 0 < n) (j : ℕ) : Fin n × Fin 3 :=
  if hj : j < n*3 then finProdFinEquiv.symm ⟨j,hj⟩ else (⟨0,h⟩,0)

@[simp] theorem name_address (h : 0 < n) (z : Fin n × Fin 3) : name h (address z) = z := by
  unfold name address
  rw [dif_pos (finProdFinEquiv z).isLt]
  exact finProdFinEquiv.symm_apply_apply z

theorem parsed_address (es : Edges n) :
    HistoryCNF.parse (word es) = some ((formula es).relabel address) := by
  simpa [numbered, address, Function.comp_def] using parsed es

private theorem numeric_line (es : Edges n) (h : 0 < n) {p : Poly ℕ}
    (given : ClauseAxiom ((formula es).relabel address) p) :
    Derives (IndicatorAxiom es) 3 (rename (name h) p) := by
  cases given with
  | boolean v => simpa using bool_input es (name h v)
  | clause member =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    have eq_ : (name h) ∘ address = (id : Fin n × Fin 3 → _) := by funext z; simp
    simpa [falseProduct_relabel, rename_rename, eq_] using clause_line es hc

theorem raw_simulate (h : 0 < n) (es : Edges n) (F : CNF ℕ)
    (read : HistoryCNF.parse (word es) = some F) {p d} (proof : Derives (ClauseAxiom F) d p) :
    Derives (IndicatorAxiom es) (max 3 d) (rename (name h) p) := by
  rw [parsed_address] at read
  obtain rfl := Option.some.inj read
  induction proof with
  | initial given _ => exact (numeric_line es h given).weaken (le_max_left 3 d)
  | add _ _ hp hq => simpa using hp.add hq
  | scale a _ hp => simpa [rename_C] using hp.scale a
  | @variableMul v p _ cap hp =>
    have deg := substitution_degree (X ∘ name h) (fun _ => (totalDegree_X _).le) (X v*p)
    change (rename (name h) (X v*p)).totalDegree ≤ _ at deg
    rw [map_mul, rename_X]
    apply Derives.variableMul _ hp
    simpa using deg.trans (cap.trans (le_max_right 3 d))

theorem raw_refutation (h : 0 < n) (es : Edges n) (F : CNF ℕ)
    (read : HistoryCNF.parse (word es) = some F) {d} (proof : Refutes (ClauseAxiom F) d) :
    Refutes (IndicatorAxiom es) (max 3 d) := by
  simpa using raw_simulate h es F read proof

theorem raw_lower_bound (h : 0 < n) (es : Edges n) (F : CNF ℕ)
    (read : HistoryCNF.parse (word es) = some F) {k : ℕ} (above : 3 < k)
    (hard : ∀ d, Refutes (IndicatorAxiom es) d → k ≤ d)
    {d} (proof : Refutes (ClauseAxiom F) d) : k ≤ d := by
  have := hard _ (raw_refutation h es F read proof)
  omega

end

end PhysicalPnp.TernaryGridPC.Files
