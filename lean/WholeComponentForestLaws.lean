import Std

/-! An ordered signed forest encodes a root by its bit and a nonroot by the signed
difference to its already exposed parent. Uniform fiber sizes preserve previous marginals. -/
namespace WholeComponentForestLaws

/-- A forest chooses zero bias at a root, or the preceding parent bit plus the prescribed phase.
The history is in reverse order. The inversion works for every function of that history. -/
def encode (bias : List Bool → Bool) (history : List Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (b ^^ bias history) :: encode bias (b :: history) bs

def decode (bias : List Bool → Bool) (history : List Bool) : List Bool → List Bool
  | [] => []
  | y :: ys =>
      let b := y ^^ bias history
      b :: decode bias (b :: history) ys

theorem decodeEncode (bias : List Bool → Bool) (h word : List Bool) :
    decode bias h (encode bias h word) = word := by
  induction word generalizing h with
  | nil => rfl
  | cons b tail ih => cases e : bias h <;> cases b <;> simp [encode, decode, e, ih]

theorem encodeDecode (bias : List Bool → Bool) (h code : List Bool) :
    encode bias h (decode bias h code) = code := by
  induction code generalizing h with
  | nil => rfl
  | cons y tail ih => cases e : bias h <;> cases y <;> simp [decode, encode, e, ih]

theorem encodeLength (bias : List Bool → Bool) (h word : List Bool) :
    (encode bias h word).length = word.length := by
  induction word generalizing h with
  | nil => rfl
  | cons b tail ih => simp only [encode, List.length_cons, ih]

/-- Every compatible old word x has its own list of local completions. -/
def extensions {α β : Type} (extra : α → List β) (old : List α) : List (α × β) :=
  old.flatMap (fun x => (extra x).map (fun y => (x, y)))

/-- Marginalizing one entire component multiplies the count of any event on the old words
by the same fiber size. The old distribution may already enforce all shared-name equalities. -/
theorem equalFiberMarginal {α β : Type} (old : List α) (extra : α → List β)
    (d : Nat) (uniform : ∀ x ∈ old, (extra x).length = d) (event : α → Bool) :
    (extensions extra old).countP (fun pair => event pair.1) = d * old.countP event := by
  induction old with
  | nil => simp [extensions]
  | cons x xs ih =>
    have size := uniform x (List.mem_cons_self ..)
    have tail := ih (fun y hy => uniform y (List.mem_cons_of_mem _ hy))
    change (((extra x).map (fun y => (x, y))) ++ extensions extra xs).countP _ = _
    rw [List.countP_append, tail, List.countP_map, List.countP_cons]
    cases h : event x with
    | false => simp [Function.comp_def, h]
    | true => simp [Function.comp_def, h, size, Nat.mul_succ, Nat.add_comm]

end WholeComponentForestLaws
