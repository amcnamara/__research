import PhysicalPnp.PhaseResidue

/-! One parity query for a finite disjunction of model-count parities.
Disjoint conjunction multiplies counts. A guarded formula with a unique
inactive assignment adds one, including when some declared bits are unused. -/

namespace PhysicalPnp.ParityComposition

open Std.Sat

structure Packet where
  arity : ℕ
  formula : CNF (Fin arity)

def count (p : Packet) : ℕ := Fintype.card (ParsimoniousCNF.Models p.formula)

def bit (p : Packet) : ℤ :=
  PhaseResidue.readBits (CubicEncoding.compile p.formula) (p.arity+LocalCNF.records p.formula) 1

theorem bit_eq (p : Packet) : bit p = (count p : ℤ) % 2 := by
  simp [bit, count, PhaseResidue.cnf_low_bits]

theorem bit_one (p : Packet) : bit p = 1 ↔ count p % 2 = 1 := by
  rw [bit_eq]
  exact_mod_cast Iff.rfl

private def guarded {α} (tag : Literal α) (f : CNF α) : CNF α := f.map (tag :: ·)

private theorem guard_spec {α} (tag : Literal α) (f : CNF α) (a : α → Bool) :
    (guarded tag f).eval a = ((a tag.1 == tag.2) || f.eval a) := by
  induction f with
  | nil => simp [guarded]
  | cons c f ih =>
    change (((a tag.1 == tag.2) || c.eval a) && (guarded tag f).eval a) = _
    rw [ih, CNF.eval_cons]
    cases (a tag.1 == tag.2) <;> simp

private def locks (n : ℕ) : CNF (Fin (n+1)) :=
  List.ofFn fun i : Fin n => [(Fin.last n,true), (i.castSucc,false)]

private theorem locks_spec {n} (a : Fin (n+1) → Bool) :
    (locks n).eval a = true ↔ ∀ i : Fin n, a (Fin.last n) = true ∨ a i.castSucc = false := by
  simp [locks, CNF.eval, List.forall_mem_ofFn_iff]

/-- Active mode requires all source clauses. Inactive mode fixes every
declared source variable to false and thus supplies exactly one assignment. -/
def optional (p : Packet) : Packet :=
  ⟨p.arity+1, guarded (Fin.last p.arity,false) (p.formula.relabel Fin.castSucc) ++ locks p.arity⟩

private theorem optional_spec (p : Packet) (a : Fin (p.arity+1) → Bool) :
    (optional p).formula.eval a = true ↔
      if a (Fin.last p.arity) then p.formula.eval (a ∘ Fin.castSucc) = true
      else ∀ i : Fin p.arity, a i.castSucc = false := by
  cases val : a (Fin.last p.arity) <;> simp [optional, guard_spec, locks_spec, val]

private def inactive (p : Packet) : ParsimoniousCNF.Models (optional p).formula :=
  ⟨fun _ => false, (optional_spec p _).mpr (by simp)⟩

private def active (p : Packet) (m : ParsimoniousCNF.Models p.formula) :
    ParsimoniousCNF.Models (optional p).formula :=
  ⟨Fin.snoc m.val true, (optional_spec p _).mpr (by simpa [Fin.snoc_comp_castSucc] using m.property)⟩

def optionalEquiv (p : Packet) : ParsimoniousCNF.Models (optional p).formula ≃
    Option (ParsimoniousCNF.Models p.formula) where
  toFun m := if h : m.val (Fin.last p.arity) then
    some ⟨m.val ∘ Fin.castSucc, by simpa [h] using (optional_spec p _).mp m.property⟩ else none
  invFun
    | .none => inactive p
    | .some m => active p m
  left_inv m := by
    cases tag : m.val (Fin.last p.arity)
    · have zero := (optional_spec p _).mp m.property
      simp only [tag, Bool.false_eq_true, if_false] at zero
      apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last => simp [tag, inactive]
      | cast i => simp [tag, inactive, zero i]
    · apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last => simp [tag, active]
      | cast i => simp [tag, active]
  right_inv m := by cases m <;> simp [inactive, active, Fin.snoc_comp_castSucc]

theorem optional_count (p : Packet) : count (optional p) = 1+count p := by
  simpa [count, Nat.add_comm] using Fintype.card_congr (optionalEquiv p)

private abbrev Models {α : Type*} (f : CNF α) := {a : α → Bool // f.eval a = true}

private def relabelEquiv {α β} (f : CNF α) (e : α ≃ β) : Models (f.relabel e) ≃ Models f where
  toFun m := ⟨m.val ∘ e, by simpa using m.property⟩
  invFun m := ⟨m.val ∘ e.symm, by simpa [Function.comp_def] using m.property⟩
  left_inv m := by apply Subtype.ext; funext i; simp
  right_inv m := by apply Subtype.ext; funext i; simp

private def pairCNF {α β} (f : CNF α) (g : CNF β) : CNF (α ⊕ β) :=
  f.relabel Sum.inl ++ g.relabel Sum.inr

private def pairEquiv {α β} (f : CNF α) (g : CNF β) : Models (pairCNF f g) ≃ Models f × Models g where
  toFun a := by
    have ok : f.eval (a.val ∘ Sum.inl) = true ∧ g.eval (a.val ∘ Sum.inr) = true := by
      simpa [pairCNF] using a.property
    exact (⟨_, ok.1⟩, ⟨_, ok.2⟩)
  invFun m := ⟨Sum.elim m.1.val m.2.val, by
    simpa [pairCNF, Function.comp_def] using And.intro m.1.property m.2.property⟩
  left_inv a := by apply Subtype.ext; funext i; cases i <;> rfl
  right_inv _ := rfl

/-- Combine numbered variables into contiguous disjoint blocks. -/
def conjunction (p q : Packet) : Packet :=
  ⟨p.arity+q.arity, (pairCNF p.formula q.formula).relabel finSumFinEquiv⟩

theorem conjunction_count (p q : Packet) : count (conjunction p q) = count p * count q := by
  let eq := (relabelEquiv (pairCNF p.formula q.formula) finSumFinEquiv).trans
    (pairEquiv p.formula q.formula)
  simpa [count, conjunction, Models, ParsimoniousCNF.Models] using Fintype.card_congr eq

def unit : Packet := ⟨0, []⟩

@[simp] theorem unit_count : count unit = 1 := by decide

/-- Tag each component once, then take their disjoint conjunction. -/
def product : List Packet → Packet
  | [] => unit
  | p::ps => conjunction (optional p) (product ps)

/-- The one outer tag implements the complement of the product of complements. -/
def compose (ps : List Packet) : Packet := optional (product ps)

theorem product_count (ps : List Packet) :
    count (product ps) = (ps.map fun p => 1+count p).prod := by
  induction ps with
  | nil => exact unit_count
  | cons p ps ih => simp [product, conjunction_count, optional_count, ih]

theorem composed_count (ps : List Packet) :
    count (compose ps) = 1 + (ps.map fun p => 1+count p).prod := by
  rw [compose, optional_count, product_count]

private theorem product_even (ps : List Packet) :
    2 ∣ (ps.map fun p => 1+count p).prod ↔ ∃ p ∈ ps, bit p = 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have term : 2 ∣ 1+count p ↔ bit p = 1 := by rw [bit_one]; omega
    simp [Nat.prime_two.dvd_mul, ih, term]

/-- One first-bit residue returns the OR of every component first-bit residue. -/
theorem composed_bit (ps : List Packet) : bit (compose ps) = 1 ↔ ∃ p ∈ ps, bit p = 1 := by
  rw [bit_one, composed_count, ← product_even]
  omega

private theorem guard_records {α} (tag : Literal α) (f : CNF α) :
    LocalCNF.records (guarded tag f) = LocalCNF.records f + f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change 1+(c.length+1)+LocalCNF.records (guarded tag f) =
      1+c.length+LocalCNF.records f+(f.length+1)
    rw [ih]
    omega

private theorem optional_length (p : Packet) :
    (optional p).formula.length = p.formula.length + p.arity := by
  simp [optional, guarded, locks, CNF.relabel]

private theorem optional_records (p : Packet) : LocalCNF.records (optional p).formula =
    LocalCNF.records p.formula + p.formula.length + 3*p.arity := by
  have locksize : LocalCNF.records (locks p.arity) = 3*p.arity := by
    simp [locks, LocalCNF.records, List.map_ofFn, List.sum_ofFn, Function.comp_def, Nat.mul_comm]
  simp only [optional, LocalCNF.records_append, guard_records, LocalCNF.records_relabel, locksize]
  simp [CNF.relabel]

private theorem conjunction_length (p q : Packet) :
    (conjunction p q).formula.length = p.formula.length+q.formula.length := by
  simp [conjunction, pairCNF, CNF.relabel]

private theorem conjunction_records (p q : Packet) : LocalCNF.records (conjunction p q).formula =
    LocalCNF.records p.formula + LocalCNF.records q.formula := by simp [conjunction, pairCNF]

theorem composed_arity (ps : List Packet) :
    (compose ps).arity = (ps.map fun p => p.arity+1).sum + 1 := by
  suffices (product ps).arity = (ps.map fun p => p.arity+1).sum by
    exact congrArg (·+1) this
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [product, conjunction, optional, ih]

/-- Exact number of clause headers and literal occurrences after both layers
of guarding. Original variables that happen to be unused are included. -/
theorem composed_records (ps : List Packet) :
    LocalCNF.records (compose ps).formula =
      (ps.map fun p => LocalCNF.records p.formula + 2*p.formula.length + 7*p.arity + 3).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [compose, optional_records] at ih ⊢
    simp only [product, conjunction_records, optional_records, conjunction_length, optional_length,
      List.map_cons, List.sum_cons]
    change _ + _ + 3*(p.arity+1+(product ps).arity) = _
    omega

theorem serialized_size (ps : List Packet) :
    (HistoryCNF.serialize (compose ps).formula).length ≤
      1 + (2*((ps.map fun p : Packet => p.arity+1).sum+1).size+3) *
        (ps.map fun p : Packet => LocalCNF.records p.formula+2*p.formula.length+7*p.arity+3).sum := by
  simpa only [composed_arity, composed_records] using HistoryCNF.serialize_length (compose ps).formula

/-- Encode the arity explicitly. A clause-only encoding can lose the width
of an assignment when some declared variables have no occurrence. -/
private def header : Word → Word
  | [] => [false]
  | b::bs => true :: b :: header bs

private def readHeader : Word → Option (Word × Word)
  | false::tail => some ([],tail)
  | true::b::tail => do
    let (digits, rest) ← readHeader tail
    return (b::digits, rest)
  | _ => none

private theorem read_header (digits tail : Word) :
    readHeader (header digits ++ tail) = some (digits,tail) := by
  induction digits with
  | nil => rfl
  | cons b ds ih => simp [header, readHeader, ih]

private theorem header_length (digits : Word) : (header digits).length = 2*digits.length+1 := by
  induction digits with
  | nil => rfl
  | cons b ds ih => simp only [header, List.length_cons, ih]; omega

private theorem from_digits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | z => simp
  | f b n valid ih => simp [Nat.bits_append_bit n b valid, ih]

def pack (p : Packet) : Word := header p.arity.bits ++ HistoryCNF.serialize p.formula

def unpack (bs : Word) : Option (ℕ × CNF ℕ) := do
  let (digits, formula) ← readHeader bs
  let f ← HistoryCNF.parse formula
  return (digits.foldr Nat.bit 0, f)

theorem unpack_pack (p : Packet) :
    unpack (pack p) = some (p.arity, p.formula.relabel Fin.val) := by
  simp [unpack, pack, read_header, from_digits, HistoryCNF.parse_serialize]

theorem pack_size (p : Packet) :
    (pack p).length ≤ (2*p.arity.size+1) + (1+(2*p.arity.size+3)*LocalCNF.records p.formula) := by
  simp only [pack, List.length_append, header_length, Nat.size_eq_bits_len]
  exact Nat.add_le_add_left (HistoryCNF.serialize_length p.formula) _

@[simp] theorem empty_composed_count : count (compose []) = 2 := by simp [composed_count]

@[simp] theorem empty_composed_bit : bit (compose []) = 0 := by simp [bit_eq]

theorem unused_variables (v : ℕ) :
    count (optional ⟨v, []⟩) = 1+2^v := by
  rw [optional_count]
  simp [count, ParsimoniousCNF.Models, Fintype.card_subtype, Fintype.card_fun]

theorem unused_records (v : ℕ) :
    LocalCNF.records (compose [⟨v, []⟩]).formula = 7*v+3 := by
  rw [composed_records]
  simp [LocalCNF.records]

end PhysicalPnp.ParityComposition
