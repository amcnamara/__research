import PhysicalPnp.TernaryGridGraph
import PhysicalPnp.TernaryGridPCTransfer

/-! Direct graph files with one Boolean name per vertex and color. The four
vertex clauses and three clauses per edge are serialized using the same raw
byte language as the rest of the investigation. -/
namespace PhysicalPnp.TernaryGridPC.Files

open Std.Sat
open IncidenceBag.Color (Edges)

def atLeast (v : V) : CNF.Clause (V × Fin 3) :=
  [((v,0),true), ((v,1),true), ((v,2),true)]

def exclude (i j : I) : CNF.Clause I := [(i,false), (j,false)]

def vertex (v : V) : CNF (V × Fin 3) :=
  [atLeast v, exclude (v,0) (v,1), exclude (v,0) (v,2), exclude (v,1) (v,2)]

def edge (e : V × V) : CNF (V × Fin 3) :=
  (List.finRange 3).map (fun c => exclude (e.1,c) (e.2,c))

def formula (es : Edges n) : CNF (Fin n × Fin 3) :=
  (List.finRange n).flatMap vertex ++ es.flatMap edge

def numbered (es : Edges n) : CNF (Fin (n*3)) := (formula es).relabel finProdFinEquiv

def word (es : Edges n) : Word := HistoryCNF.serialize (numbered es)

theorem parsed (es : Edges n) :
    HistoryCNF.parse (word es) = some ((numbered es).relabel Fin.val) :=
  HistoryCNF.parse_serialize _

private def choose (a : Fin 3 → Bool) : Fin 3 := if a 0 then 0 else if a 1 then 1 else 2

def encode (c : V → Fin 3) (t : V × Fin 3) : Bool := decide (c t.1 = t.2)

def decode (x : V × Fin 3 → Bool) (v : V) : Fin 3 := choose (fun i => x (v,i))

private theorem vertexTruth : ∀ t : Fin 3 → Bool,
    (vertex ()).eval (fun z => t z.2) = true ↔ ∀ i, t i = decide (choose t = i) := by
  decide +kernel

theorem vertex_iff (v : V) (a : V × Fin 3 → Bool) :
    (vertex v).eval a = true ↔ ∀ i, a (v,i) = encode (decode a) (v,i) :=
  vertexTruth (fun i => a (v,i))

private theorem all_color (v : V) (c : V → Fin 3) : (vertex v).eval (encode c) = true := by
  have h : ∀ j : Fin 3, (vertex ()).eval (fun z => decide (j = z.2)) = true := by decide +kernel
  exact h (c v)

theorem edge_iff (e : V × V) (c : V → Fin 3) :
    (edge e).eval (encode c) = true ↔ c e.1 ≠ c e.2 := by
  have h : ∀ i j : Fin 3,
      (edge (false,true)).eval (fun z => decide ((if z.1 then j else i) = z.2)) = true ↔ i ≠ j := by
    decide +kernel
  exact h (c e.1) (c e.2)

theorem checks (es : Edges n) (a : Fin n × Fin 3 → Bool) :
    (formula es).eval a = true ↔
      (∀ v, (vertex v).eval a = true) ∧ (∀ e ∈ es, (edge e).eval a = true) := by
  simp [formula, CNF.eval, List.all_eq_true]

theorem models_iff (es : Edges n) (a : Fin n × Fin 3 → Bool) :
    (formula es).eval a = true ↔
      a = encode (decode a) ∧ IncidenceBag.Color.SAT.Proper es (decode a) := by
  rw [checks]
  constructor
  · rintro ⟨sites, links⟩
    have eq_ : a = encode (decode a) := by
      funext ⟨v,i⟩
      exact (vertex_iff _ _).mp (sites v) i
    exact ⟨eq_, fun e he => (edge_iff e _).mp (eq_ ▸ links e he)⟩
  · rintro ⟨eq_, proper⟩
    exact ⟨fun v => eq_.symm ▸ all_color v (decode a),
      fun e he => eq_.symm ▸ (edge_iff e _).mpr (proper e he)⟩

theorem raw_iff (es : Edges n) :
    HistoryCNF.BinarySAT (word es) ↔ ∃ c, IncidenceBag.Color.SAT.Proper es c := by
  rw [word, HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨a, good⟩
    have good' := (models_iff es _).mp (by simpa [numbered, CNF.eval_relabel] using good)
    exact ⟨_, good'.2⟩
  · rintro ⟨c, proper⟩
    refine ⟨encode c ∘ finProdFinEquiv.symm, ?_⟩
    have valid := (checks es (encode c)).mpr ⟨fun v => all_color v c,
      fun e he => (edge_iff e c).mpr (proper e he)⟩
    simpa [numbered, CNF.eval_relabel, Function.comp_assoc] using valid

theorem grid_file (es : Edges n) : HistoryCNF.BinarySAT (word es) ↔
    ∃ x, TernaryGridPolynomial.value
      (TernaryGridPolynomial.contract (TernaryGridPolynomial.Graph.factors es)) x ≠ 0 := by
  exact (raw_iff es).trans (exists_congr fun x => (TernaryGridPolynomial.Graph.proper_iff es x).symm)

theorem grid_model (es : Edges n) (x : Fin n → Scalar) :
    (∀ p, GridAxiom es p → MvPolynomial.eval x p = 0) ↔ IncidenceBag.Color.SAT.Proper es x := by
  have neq : ∀ a b : Scalar, (a-b)^2-1=0 ↔ a≠b := by decide +kernel
  constructor
  · intro h e he
    exact (neq _ _).mp (by simpa using h _ (.edge he))
  · intro proper p given
    cases given with
    | field v => simp
    | edge here => simpa using (neq _ _).mpr (proper _ here)

theorem raw_grid_models (es : Edges n) : HistoryCNF.BinarySAT (word es) ↔
    ∃ x, ∀ p, GridAxiom es p → MvPolynomial.eval x p = 0 :=
  (raw_iff es).trans (exists_congr (fun x => (grid_model es x).symm))

private theorem records_flat {I V : Type*} (ls : List I) (f : I → CNF V) (k : ℕ)
    (fixed : ∀ i, LocalCNF.records (f i) = k) :
    LocalCNF.records (ls.flatMap f) = k * ls.length := by
  induction ls with
  | nil => simp [LocalCNF.records]
  | cons i ls ih => simp [fixed, ih, Nat.mul_add, Nat.add_comm]

theorem records (es : Edges n) : LocalCNF.records (numbered es) = 13*n + 9*es.length := by
  simp only [numbered, LocalCNF.records_relabel, formula, LocalCNF.records_append,
    records_flat _ vertex 13 (fun _ => rfl), records_flat _ edge 9 (fun _ => rfl),
    List.length_finRange]

theorem bit_length (es : Edges n) :
    (word es).length ≤ 1 + (2*(n*3).size+3) * (13*n+9*es.length) := by
  simpa [word, records] using HistoryCNF.serialize_length (numbered es)

end PhysicalPnp.TernaryGridPC.Files
