import PhysicalPnp.VerifierExtensionPins

/-! Concrete binary SAT questions and the total number of bits sent during
adaptive witness search. Only unit clauses are added to the original formula. -/

namespace PhysicalPnp.SerializedExtensionSearch

open Std.Sat
open WordExtensionSearch (Query Valid Accurate)
open VerifierExtensionPins (lengthPin namedPins pins Agrees acceptsWord)

def endpoints (w k : ℕ) : List (Fin w × Bool) :=
  (if h : 0 < k ∧ k ≤ w then [(⟨k-1, by omega⟩, true)] else []) ++
  (if h : k < w then [(⟨k,h⟩, false)] else [])

private theorem mem_endpoints (i : Fin w) (b : Bool) (k : ℕ) :
    (i,b) ∈ endpoints w k ↔ lengthPin k i = some b := by
  have bound := i.isLt
  unfold endpoints lengthPin
  split_ifs <;> cases b <;> simp [Fin.ext_iff] <;> omega

def prefixBits (p : Word) (bound : p.length ≤ w) : List (Fin w × Bool) :=
  List.ofFn fun j : Fin p.length => (j.castLE bound, p.get j)

private theorem mem_bits (p : Word) (bound : p.length ≤ w) (i : Fin w) (b : Bool) :
    (i,b) ∈ prefixBits p bound ↔ p[i.val]? = some b := by
  simp only [prefixBits, List.mem_ofFn, Prod.mk.injEq, List.get_eq_getElem]
  constructor
  · rintro ⟨j,rfl,rfl⟩
    simp [j.isLt]
  · intro h
    obtain ⟨pos,val⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨⟨i.val,pos⟩,Fin.ext rfl,val⟩

def entries (s w d : ℕ) (q : Query) (bound : q.pre.length ≤ w) :
    List (Fin (HistoryCNF.variableCount s w d) × Bool) :=
  let num := HistoryCNF.numbering s w d
  ((endpoints w q.size).map (fun (i,b) => (num (HistoryCNF.present i), b))) ++
  ((prefixBits q.pre bound).map (fun (i,b) => (num (HistoryCNF.dataBit i), b)))

theorem mem_entries (s w d : ℕ) (q : Query) (bound : q.pre.length ≤ w)
    (j : Fin (HistoryCNF.variableCount s w d)) (b : Bool) :
    (j,b) ∈ entries s w d q bound ↔ pins s w d q j = some b := by
  obtain ⟨u,rfl⟩ := (HistoryCNF.numbering s w d).surjective j
  cases u with
  | inl i =>
    simp [entries, pins, namedPins, HistoryCNF.present, HistoryCNF.dataBit, mem_endpoints]
  | inr v =>
    cases v with
    | inl i =>
      simp [entries, pins, namedPins, HistoryCNF.present, HistoryCNF.dataBit, mem_bits]
    | inr g =>
      simp [entries, pins, namedPins, HistoryCNF.present, HistoryCNF.dataBit]

theorem entries_size (s w d : ℕ) (q : Query) (bound : q.pre.length ≤ w) :
    (entries s w d q bound).length ≤ q.pre.length+2 := by
  simp only [entries, List.length_append, List.length_map, prefixBits, List.length_ofFn]
  unfold endpoints
  split_ifs <;> simp <;> omega

def units (l : List (α × Bool)) : CNF α := l.map fun x => [x]

private theorem eval_units (l : List (α × Bool)) (a : α → Bool) :
    (units l).eval a = true ↔ ∀ i b, (i,b) ∈ l → a i = b := by
  induction l with
  | nil => simp [units]
  | cons v rest ih =>
    rcases v with ⟨i,b⟩
    change (CNF.eval a ([(i,b)] :: units rest) = true) ↔ _
    simp only [CNF.eval_cons, CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_false,
      Bool.and_eq_true, beq_iff_eq, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨first,rest⟩ j c ((⟨rfl,rfl⟩) | mem)
      · exact first
      · exact rest j c mem
    · intro all
      exact ⟨all i b (Or.inl ⟨rfl,rfl⟩), fun j c h => all j c (Or.inr h)⟩

@[simp] theorem unit_records (l : List (α × Bool)) : LocalCNF.records (units l) = 2*l.length := by
  induction l with
  | nil => rfl
  | cons u rest ih =>
    change 2 + LocalCNF.records (units rest) = _
    rw [ih, List.length_cons, Nat.mul_succ]
    omega

def formula (V : Machine) (x : Word) (w t : ℕ) (q : Query) (bound : q.pre.length ≤ w) :=
  ParsimoniousCNF.verifierCNF V x w t ++ units (entries (HistoryCNF.siteCount V) w (t+t+1) q bound)

theorem formula_correct (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (q : Query) (legal : Valid w q) :
    (∃ a, (formula V x w t q (legal.1.trans legal.2)).eval a = true) ↔
      WordExtensionSearch.Hit (acceptsWord V x t) q := by
  rw [← VerifierExtensionPins.models_iff_hit V x w t total q legal]
  simp only [formula, CNF.eval_append, Bool.and_eq_true, eval_units, mem_entries]
  exact ⟨fun ⟨a,base,ok⟩ => ⟨⟨a,base⟩,ok⟩, fun ⟨a,ok⟩ => ⟨a.val,a.property,ok⟩⟩

/-- The fallback makes the emitter total on external, malformed queries. Every
query on a search trace satisfies the size guard. -/
def emit (V : Machine) (x : Word) (w t : ℕ) (q : Query) : Word :=
  if bound : q.pre.length ≤ w then HistoryCNF.serialize (formula V x w t q bound) else []

theorem accurate (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Accurate (acceptsWord V x t) w (HistoryCNF.binarySATLanguage ∘ emit V x w t) := by
  intro q legal
  simp only [Function.comp_apply, emit, dif_pos (legal.1.trans legal.2),
    HistoryCNF.binarySATLanguage_correct, HistoryCNF.serialize_sat_iff]
  exact formula_correct V x w t total q legal

def perQuestion (V : Machine) (x : Word) (w t : ℕ) :=
  let v := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
  let f := ParsimoniousCNF.verifierCNF V x w t
  1+(2*v.size+3)*(LocalCNF.records f+2*(w+2))

theorem emit_size (V : Machine) (x : Word) (w t : ℕ) (q : Query) :
    (emit V x w t q).length ≤ perQuestion V x w t := by
  unfold emit
  split
  · rename_i bound
    apply (HistoryCNF.serialize_length _).trans
    unfold perQuestion
    simp only [formula, LocalCNF.records_append, unit_records]
    gcongr
    exact (entries_size _ _ _ q bound).trans (Nat.add_le_add_right bound 2)
  · exact Nat.zero_le _

/-- Charge the whole binary encoding again at every actual query, even when
successive questions share the same verifier formula. Replies may be arbitrary. -/
theorem transcript_size (V : Machine) (x : Word) (w t : ℕ) (ask : Query → Bool) :
    (((WordExtensionSearch.seek ask w).trace.map fun q => (emit V x w t q).length).sum)
      ≤ (w+1)*perQuestion V x w t := by
  rw [← WordExtensionSearch.seek_cost ask w]
  generalize (WordExtensionSearch.seek ask w).trace = qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := emit_size V x w t q
    omega

noncomputable def trafficPolynomial (s : ℕ) (words clock : Polynomial ℕ) :=
  let d := clock+clock+1
  let v := HistoryCNF.variablePolynomial s words d
  let base := ParsimoniousCNF.recordPolynomial s words d
  (words+1)*(1+(2*v+3)*(base+2*(words+2)))

theorem polynomial_traffic (V : Machine) (x : Word) (words clock : Polynomial ℕ) (ask : Query → Bool) :
    let w := words.eval x.length
    let t := clock.eval x.length
    (((WordExtensionSearch.seek ask w).trace.map fun q => (emit V x w t q).length).sum)
      ≤ (trafficPolynomial (HistoryCNF.siteCount V) words clock).eval x.length := by
  dsimp only
  apply (transcript_size V x _ _ ask).trans
  let w := words.eval x.length
  let t := clock.eval x.length
  let s := HistoryCNF.siteCount V
  let d := t+t+1
  let v := HistoryCNF.variableCount s w d
  have bits : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  have recs := ParsimoniousCNF.encode_records V.device (HistoryCNF.siteIndex V) x w d
  have bound : (w+1)*perQuestion V x w t ≤
      (w+1)*(1+(2*v+3)*(ParsimoniousCNF.recordBound s w d+2*(w+2))) := by
    change (w+1)*(1+(2*v.size+3)*(LocalCNF.records _+2*(w+2))) ≤ _
    gcongr
    exact recs
  simpa [trafficPolynomial, ParsimoniousCNF.recordPolynomial, HistoryCNF.recordPolynomial,
    HistoryCNF.variablePolynomial, ParsimoniousCNF.recordBound, HistoryCNF.recordBound,
    HistoryCNF.variableCount, v, d, t, s, w] using bound

end PhysicalPnp.SerializedExtensionSearch
