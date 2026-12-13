import Std

/-!
The two lower-rank tests needed before CubicPrismOffset.cover.
A pair of independent columns over F₂ is exhibited by a one in each column
and a one in their sum. Only the block constraints are used here.
-/
namespace CubicPrismActivation

variable {ι B : Type}

def parity : List ι → (ι → Bool) → Bool
  | [], _ => false
  | x :: xs, f => xor (f x) (parity xs f)

theorem parityZero (xs : List ι) (f : ι → Bool) (hz : ∀ x ∈ xs, f x = false) :
    parity xs f = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, hz x (by simp), ih (fun y h => hz y (List.mem_cons_of_mem x h))]
    rfl

theorem parityOne (xs : List ι) (f : ι → Bool) (i : ι)
    (nd : xs.Nodup) (hi : i ∈ xs) (on : f i = true)
    (off : ∀ x ∈ xs, x ≠ i → f x = false) : parity xs f = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have tail := fun y (h : y ∈ xs) => off y (List.mem_cons_of_mem x h)
    rcases List.mem_cons.mp hi with eq|inside
    · subst x
      have zeros : ∀ y ∈ xs, f y = false :=
        fun y h => tail y h (fun e => out (e ▸ h))
      rw [parity, on, parityZero xs f zeros]
      rfl
    · have ne : x ≠ i := fun e => out (e.symm ▸ inside)
      rw [parity, off x (by simp) ne, ih nd' inside tail]
      rfl

theorem parityHit (xs : List ι) (f : ι → Bool) (h : parity xs f = true) :
    ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases atx : f x with
    | true => exact ⟨x, by simp, atx⟩
    | false =>
      rw [parity, atx, Bool.false_xor] at h
      obtain ⟨y,hy,on⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem x hy,on⟩

theorem parityXor (xs : List ι) (f g : ι → Bool) :
    parity xs (fun x => xor (f x) (g x)) = xor (parity xs f) (parity xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, parity, parity, ih]
    cases f x <;> cases g x <;> cases parity xs f <;> cases parity xs g <;> decide

/-- A block is listed without repetitions. Each label occurs somewhere.
    Additional conflicts, including those between different blocks, are arbitrary. -/
structure Blocks (ι B : Type) where
  labels : B → List ι
  conflict : ι → ι → Prop
  distinct : ∀ b, (labels b).Nodup
  covers : ∀ i, ∃ b, i ∈ labels b
  exclusive : ∀ b i j, i ∈ labels b → j ∈ labels b → i ≠ j → conflict i j

def Selection (P : Blocks ι B) (s : ι → Prop) : Prop :=
  (∀ b, ∃ i ∈ P.labels b, s i) ∧ (∀ i j, s i → s j → ¬ P.conflict i j)

def Absent (P : Blocks ι B) (i : ι) : Prop := ∀ s, Selection P s → ¬s i

abbrev Matrix (ι : Type) := ι → ι → Bool
abbrev Cube (ι : Type) := ι → Matrix ι

structure Legal (P : Blocks ι B) (M : Matrix ι) : Prop where
  symm : ∀ x y, M x y = M y x
  zero : ∀ x y, P.conflict x y → M x y = false
  balance : ∀ i u v, parity (P.labels u) (M i) = parity (P.labels v) (M i)

def Active (M : Matrix ι) (j : ι) : Prop := ∃ k, M k j = true

def TwoColumns (M : Matrix ι) : Prop :=
  ∃ j k, Active M j ∧ Active M k ∧ ∃ r, xor (M r j) (M r k) = true

/-- Decide each nested witness by a scan of the actual index set. -/
local instance scan {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) :=
  decidable_of_iff ((List.finRange n).any (fun i => decide (p i)) = true) (by
    constructor
    · intro h
      obtain ⟨i, _, yes⟩ := List.any_eq_true.mp h
      exact ⟨i,of_decide_eq_true yes⟩
    · rintro ⟨i,hi⟩
      have mem : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
      exact List.any_eq_true.mpr ⟨i,mem,decide_eq_true hi⟩)

/-- Every nonzero legal matrix either supplies two independent columns or
    supplies a genuine selection consisting of all active column labels. -/
theorem columnsOrSelection {n : Nat} {P : Blocks (Fin n) B} {M : Matrix (Fin n)} (ok : Legal P M)
    (live : ∃ i, Active M i) : TwoColumns M ∨ Selection P (Active M) := by
  letI : Decidable (TwoColumns M) := by
    unfold TwoColumns Active
    infer_instance
  by_cases yes : TwoColumns M
  · exact Or.inl yes
  right
  have same (x y : Fin n) (hx : Active M x) (hy : Active M y) (r : Fin n) :
      M r x = M r y := by
    have h : xor (M r x) (M r y) ≠ true := fun diff => yes ⟨x,y,hx,hy,r,diff⟩
    simpa using h
  have one (x y : Fin n) (hx : Active M x) (hy : Active M y) : M x y = true := by
    obtain ⟨r, hr⟩ := hx
    have hr' : M x r = true := (ok.symm x r).trans hr
    exact (same y r hy ⟨x,hr'⟩ x).trans hr'
  constructor
  · intro u
    obtain ⟨i, hi⟩ := live
    obtain ⟨v,hv⟩ := P.covers i
    have off : ∀ x ∈ P.labels v, x ≠ i → M i x = false :=
      fun x hx ne => ok.zero i x (P.exclusive v i x hv hx (Ne.symm ne))
    have row := parityOne (P.labels v) (M i) i (P.distinct v) hv (one i i hi hi) off
    obtain ⟨x,hx,h⟩ := parityHit (P.labels u) (M i) ((ok.balance i u v).trans row)
    exact ⟨x,hx,i,h⟩
  · intro i j hi hj conflict
    have bad := (one i j hi hj).symm.trans (ok.zero i j conflict)
    contradiction

/-- Only the first-two-slot swap is needed in addition to legal matrix slices. -/
structure LegalCube (P : Blocks ι B) (T : Cube ι) : Prop where
  slices : ∀ j, Legal P (T j)
  swap : ∀ i j k, T i j k = T j i k

/-- The first application of the binary two-column bound. A putative selection
    in the support of T i has to choose i in its own original block. -/
theorem firstSlice {n : Nat} {P : Blocks (Fin n) B} {T : Cube (Fin n)} (ok : LegalCube P T)
    (i : Fin n) (absent : Absent P i) (live : ∃ j, Active (T i) j) :
    TwoColumns (T i) := by
  rcases columnsOrSelection (ok.slices i) live with h|selection
  · exact h
  apply False.elim
  apply absent _ selection
  obtain ⟨b,hi⟩ := P.covers i
  obtain ⟨j,hj,active⟩ := selection.1 b
  by_cases eq : i = j
  · exact eq.symm ▸ active
  obtain ⟨k,h⟩ := active
  have zero := (ok.slices k).zero i j (P.exclusive b i j hi hj eq)
  have bad := h.symm.trans ((ok.swap i k j).trans zero)
  contradiction

/-- Arbitrary finite XOR over the first index. The identity holds for each
    list, hence for a complete enumeration in any order. -/
def contract (xs : List ι) (e : ι → Bool) (T : Cube ι) : Matrix ι :=
  fun i k => parity xs (fun j => e j && T j i k)

def row (xs : List ι) (e : ι → Bool) (M : Matrix ι) : ι → Bool :=
  fun k => parity xs (fun j => e j && M j k)

theorem contractedRow {T : Cube ι} (swap : ∀ i j k, T i j k = T j i k)
    (xs : List ι) (e : ι → Bool) (i k : ι) :
    contract xs e T i k = row xs e (T i) k := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    unfold contract row at *
    rw [parity, parity, ih, swap j i k]

theorem legalContraction {P : Blocks ι B} {T : Cube ι}
    (slices : ∀ j, Legal P (T j)) (xs : List ι) (e : ι → Bool) :
    Legal P (contract xs e T) := by
  induction xs with
  | nil =>
    constructor
    · intros; rfl
    · intros; rfl
    · intro i u v
      exact (parityZero _ _ (fun _ _ => rfl)).trans (parityZero _ _ (fun _ _ => rfl)).symm
  | cons j xs ih =>
    have split : contract (j::xs) e T =
        fun i k => xor (e j && T j i k) (contract xs e T i k) := rfl
    rw [split]
    cases h : e j with
    | false => simpa using ih
    | true =>
      simp only [Bool.true_and]
      constructor
      · intro i k
        rw [(slices j).symm i k, ih.symm i k]
      · intro i k bad
        rw [(slices j).zero i k bad, ih.zero i k bad]
        rfl
      · intro i u v
        rw [parityXor _ (T j i) (contract xs e T i),
            parityXor _ (T j i) (contract xs e T i),
            (slices j).balance i u v, ih.balance i u v]

/-- The second application. An active encoded row of the absent-label slice
    rules out rank one even if other labels admit perfectly good selections. -/
theorem activeContraction {n : Nat} {P : Blocks (Fin n) B} {T : Cube (Fin n)} (ok : LegalCube P T)
    (i : Fin n) (absent : Absent P i) (xs : List (Fin n)) (e : Fin n → Bool)
    (live : ∃ k, row xs e (T i) k = true) : TwoColumns (contract xs e T) := by
  have good := legalContraction ok.slices xs e
  obtain ⟨k,on⟩ := live
  have active : Active (contract xs e T) i :=
    ⟨k, (good.symm k i).trans ((contractedRow ok.swap xs e i k).trans on)⟩
  exact (columnsOrSelection good ⟨i,active⟩).resolve_right
    (fun s => absent _ s active)

#print axioms columnsOrSelection
#print axioms firstSlice
#print axioms contractedRow
#print axioms legalContraction
#print axioms activeContraction
end CubicPrismActivation
