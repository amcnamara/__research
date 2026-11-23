import PhysicalPnp.CubicEncodingCircuit
import PhysicalPnp.ParsimoniousCNF
import PhysicalPnp.WarmReadout

/-! A count-preserving compilation from an arbitrary finite CNF to a sparse
cubic phase, including the finite CNFs of bounded machine computations. -/

namespace PhysicalPnp.CubicEncoding

open Std.Sat

inductive Expr (α : Type*) where
  | atom (x : Atom α)
  | branch (op : Op) (left right : Expr α)

namespace Expr

def read {α} : Expr α → (α → Bool) → Bool
  | .atom x, a => x.read a
  | .branch op l r, a => op.read (l.read a) (r.read a)

def gates {α} : Expr α → ℕ
  | .atom _ => 0
  | .branch _ l r => l.gates + r.gates + 1

/-- Emit each subexpression once. The continuation gets its result register and
the embedding of all registers that were present before the subexpression. -/
def emit {α} : Expr α → {n : ℕ} → (α → Fin n) →
    ((m : ℕ) → (Fin n → Fin m) → Atom (Fin m) → Program m) → Program n
  | .atom x, n, ren, k => k n id (x.map ren)
  | .branch op l r, _, ren, k =>
    l.emit ren fun _ left v =>
      r.emit (left ∘ ren) fun m right u =>
        .gate op (v.map right) u
          (k (m+1) (Fin.castSucc ∘ right ∘ left) (.lit (Fin.last m) true))

theorem emit_gates {α} (e : Expr α) {n : ℕ} (ren : α → Fin n)
    (k : (m : ℕ) → (Fin n → Fin m) → Atom (Fin m) → Program m) (after : ℕ)
    (hk : ∀ m j v, (k m j v).gates = after) : (e.emit ren k).gates = e.gates+after := by
  induction e generalizing n after with
  | atom x => simpa [emit, gates] using hk n id (x.map ren)
  | branch op l r il ir =>
    simp only [emit, gates]
    rw [il (after := r.gates+1+after)]
    · omega
    · intro m left v
      rw [ir (after := after+1)]
      · omega
      · intro m' right u
        simp [Program.gates, hk]

theorem emit_run {α} (e : Expr α) {n : ℕ} (ren : α → Fin n)
    (k : (m : ℕ) → (Fin n → Fin m) → Atom (Fin m) → Program m)
    (a : Fin n → Bool) (base : α → Bool) (orig : a ∘ ren = base) (post : Bool → Bool)
    (hk : ∀ m (j : Fin n → Fin m) v (b : Fin m → Bool), b ∘ j = a →
      (k m j v).run b = post (v.read b)) : (e.emit ren k).run a = post (e.read base) := by
  induction e generalizing n post with
  | atom x =>
    simpa [emit, read, orig] using hk n id (x.map ren) a rfl
  | branch op l r il ir =>
    change (l.emit ren _).run a = _
    apply il ren _ a orig (fun b => post (op.read b (r.read base)))
    intro m left v b keepL
    have bbase : b ∘ (left ∘ ren) = base := by rw [← Function.comp_assoc, keepL, orig]
    apply ir (left ∘ ren) _ b bbase (fun u => post (op.read (v.read b) u))
    intro m' right u c keepR
    let val := op.read ((v.map right).read c) (u.read c)
    have keep : (Fin.snoc c val : Fin (m'+1) → Bool) ∘ (Fin.castSucc ∘ right ∘ left) = a := by
      funext i
      simp only [Function.comp_apply, Fin.snoc_castSucc]
      exact (congrFun keepR (left i)).trans (congrFun keepL i)
    change (k (m'+1) _ _).run (Fin.snoc c val) = _
    rw [hk _ _ _ _ keep]
    change post ((Fin.snoc c val : Fin (m'+1) → Bool) (Fin.last m') == true) = _
    simp [val, keepR]

end Expr

def clauseExpr {α} : CNF.Clause α → Expr α
  | [] => .atom (.const false)
  | (i,p)::ls => .branch .disj (.atom (.lit i p)) (clauseExpr ls)

def expr {α} : CNF α → Expr α
  | [] => .atom (.const true)
  | c::cs => .branch .conj (clauseExpr c) (expr cs)

private theorem clause_read {α} (c : CNF.Clause α) (a : α → Bool) :
    (clauseExpr c).read a = c.eval a := by
  induction c with
  | nil => rfl
  | cons l cs ih => rcases l with ⟨i,p⟩; simp [clauseExpr, Expr.read, Atom.read, Op.read, ih]

private theorem expr_read {α} (f : CNF α) (a : α → Bool) : (expr f).read a = f.eval a := by
  induction f with
  | nil => rfl
  | cons c cs ih => simp [expr, Expr.read, Op.read, clause_read, ih]

private theorem clause_gates {α} (c : CNF.Clause α) : (clauseExpr c).gates = c.length := by
  induction c with
  | nil => rfl
  | cons l cs ih => rcases l with ⟨i,p⟩; simp [clauseExpr, Expr.gates, ih]

private theorem expr_gates {α} (f : CNF α) : (expr f).gates = LocalCNF.records f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (clauseExpr c).gates + (expr cs).gates + 1 = 1+c.length+LocalCNF.records cs
    rw [clause_gates, ih]
    omega

def program {n} (f : CNF (Fin n)) : Program n :=
  (expr f).emit id fun _ _ out => .output out

theorem gate_records {n} (f : CNF (Fin n)) : (program f).gates = LocalCNF.records f := by
  have h := (expr f).emit_gates id (fun _ _ out => .output out) 0 fun _ _ _ => rfl
  simpa [program, expr_gates] using h

@[simp] theorem program_correct {n} (f : CNF (Fin n)) (a : Fin n → Bool) :
    (program f).run a = f.eval a := by
  have h := (expr f).emit_run id (fun _ _ out => .output out) a a rfl id fun _ _ _ _ _ => rfl
  simpa [program, expr_read] using h

def variableCount {n} (f : CNF (Fin n)) := (program f).width

/-- The compiler publishes only a list of ordinary monomials on numbered variables. -/
def compile {n} (f : CNF (Fin n)) : Phase (Fin (variableCount f)) := (program f).phase

theorem compile_bounds {n} (f : CNF (Fin n)) :
    variableCount f = n + 2*LocalCNF.records f + 1 ∧
    (compile f).length ≤ 9*LocalCNF.records f+3 ∧ degreeLE (compile f) 3 := by
  rw [← gate_records f]
  exact ⟨(program f).width_eq, (program f).phase_bounds⟩

theorem compile_layout {n} (f : CNF (Fin n)) :
    ∀ term ∈ compile f, ∃ m tail, term = m::tail ∧ n+LocalCNF.records f ≤ m.val ∧
      ∀ i ∈ tail, i.val < n+LocalCNF.records f := by
  rw [← gate_records f]
  exact (program f).phase_layout

/-- Summing every sign over every original bit, gate output and multiplier
gives an explicit power of two times the exact model count. -/
theorem compile_gap {n} (f : CNF (Fin n)) :
    gap (compile f) = 2^(LocalCNF.records f+1) * (Fintype.card (ParsimoniousCNF.Models f) : ℤ) := by
  simpa [compile, gate_records, ParsimoniousCNF.Models] using (program f).gap_eq

/-- The mean of a uniform sign observation has an additional factor of
two in its denominator for each gate, even though all its records are local. -/
theorem normalized_gap {n} (f : CNF (Fin n)) :
    (gap (compile f) : ℚ) / 2^variableCount f =
      (Fintype.card (ParsimoniousCNF.Models f) : ℚ) / 2^(n+LocalCNF.records f) := by
  rw [compile_gap, (compile_bounds f).1]
  push_cast
  rw [show n+2*LocalCNF.records f+1 = (n+LocalCNF.records f)+(LocalCNF.records f+1) by omega, pow_add]
  field_simp
  ring

theorem verifier_gap (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let f := ParsimoniousCNF.verifierCNF V x s p
    gap (compile f) = 2^(LocalCNF.records f+1) * (Fintype.card (Thermal.AcceptingCertificates V x s p) : ℤ) := by
  dsimp only
  rw [compile_gap, ParsimoniousCNF.model_count V x s p total]

theorem warm_residue_gap (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let f := ParsimoniousCNF.verifierCNF V x s p
    let t := p+p+1
    gap (compile f) = 2^(LocalCNF.records f+1) *
      ((Warm.numerator (@Thermal.cost V x s t) (Verification.terms t) (Warm.modulus s) % Warm.modulus s : ℕ) : ℤ) := by
  dsimp only
  rw [Warm.verifier_residue V x s p total]
  exact verifier_gap V x s p total

theorem verifier_size (V : Machine) (x : Word) (s p : Polynomial ℕ) :
    let n := x.length
    let f := ParsimoniousCNF.verifierCNF V x (s.eval n) (p.eval n)
    let k := HistoryCNF.siteCount V
    let r := ParsimoniousCNF.recordPolynomial k s (p+p+1)
    let v := HistoryCNF.variablePolynomial k s (p+p+1)
    variableCount f ≤ (v+2*r+1).eval n ∧ (compile f).length ≤ (9*r+3).eval n ∧ degreeLE (compile f) 3 := by
  dsimp only
  let f := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let r := ParsimoniousCNF.recordPolynomial (HistoryCNF.siteCount V) s (p+p+1)
  have h : LocalCNF.records f ≤ r.eval x.length := by
    simpa [f, r, ParsimoniousCNF.verifierCNF, ParsimoniousCNF.recordPolynomial,
      ParsimoniousCNF.recordBound, HistoryCNF.recordPolynomial, HistoryCNF.recordBound] using
      ParsimoniousCNF.encode_records V.device (HistoryCNF.siteIndex V) x (s.eval x.length)
        (p.eval x.length+p.eval x.length+1)
  have bounds := compile_bounds f
  refine ⟨?_, ?_, bounds.2.2⟩
  · rw [bounds.1]
    simpa [HistoryCNF.variableCount, HistoryCNF.variablePolynomial, r] using
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h)
        (HistoryCNF.variableCount (HistoryCNF.siteCount V) (s.eval x.length)
          (p.eval x.length+p.eval x.length+1))) 1
  · exact bounds.2.1.trans (by simpa [r] using Nat.add_le_add_right (Nat.mul_le_mul_left 9 h) 3)

theorem verifier_positive (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    0 < gap (compile (ParsimoniousCNF.verifierCNF V x s p)) ↔ Thermal.Accepts V x s p := by
  rw [compile_gap, mul_pos_iff_of_pos_left (by positivity), Int.natCast_pos, Fintype.card_pos_iff]
  constructor
  · rintro ⟨a⟩
    exact (ParsimoniousCNF.verifierCNF_sat_iff V x s p total).mp ⟨a.val, a.property⟩
  · intro yes
    obtain ⟨a, ha⟩ := (ParsimoniousCNF.verifierCNF_sat_iff V x s p total).mpr yes
    exact ⟨⟨a, ha⟩⟩

def gapLanguage (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  decide (0 < gap (compile (ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length))))

/-- The algorithm is given the original binary input and the verifier is
fixed for the language. A deterministic polynomial-time positivity decision
for every such compiled family is equivalent to P = NP. -/
theorem p_equals_np_iff_cubic_prediction :
    PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (gapLanguage V s p) := by
  have same (V : Machine) (s p : Polynomial ℕ)
      (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      gapLanguage V s p = Thermal.prediction V s p := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simpa only [gapLanguage, decide_eq_true_eq] using
      (verifier_positive V x _ _ (h x)).trans (Thermal.prediction_iff V s p x (h x)).symm
  rw [Thermal.p_equals_np_iff_thermal_prediction]
  exact ⟨fun solve V s p h => (same V s p h).symm ▸ solve V s p h,
    fun solve V s p h => same V s p h ▸ solve V s p h⟩

end PhysicalPnp.CubicEncoding
