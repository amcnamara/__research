import Std

/- The entries of the query-history Gram matrix, for two finite laws
   with integral weights in a shared denominator. The alphabet is the
   programmable bit positions. Repeated and idle phase calls are harmless. -/

namespace DelayedPrismMoments

abbrev File := Nat → Bool
abbrev Law := List (File × Int)

def phase (w : File) (q : List Nat) : Int :=
  match q with
  | [] => 1
  | i :: s => (if w i then -1 else 1) * phase w s

def moment (μ : Law) (q : List Nat) : Int :=
  (μ.map (fun p => p.2 * phase p.1 q)).sum

def gram (μ : Law) (s r : List Nat) : Int :=
  (μ.map (fun p => p.2 * (phase p.1 s * phase p.1 r))).sum

theorem phase_append (w : File) (s r : List Nat) :
    phase w (s ++ r) = phase w s * phase w r := by
  induction s with
  | nil => simp [phase]
  | cons i tail ih => simp [phase, ih, Int.mul_assoc]

theorem gram_eq (μ : Law) (s r : List Nat) :
    gram μ s r = moment μ (s ++ r) := by
  simp only [gram, moment, phase_append]

theorem histories_iff (μ ν : Law) (t : Nat) :
    (∀ s r : List Nat, s.length ≤ t → r.length ≤ t → gram μ s r = gram ν s r) ↔
    (∀ q : List Nat, q.length ≤ 2*t → moment μ q = moment ν q) := by
  constructor
  · intro h q short
    have e := h (q.take t) (q.drop t) (by simp; omega) (by simp; omega)
    rw [gram_eq, gram_eq, List.take_append_drop] at e
    exact e
  · intro h s r hs hr
    rw [gram_eq, gram_eq]
    exact h _ (by rw [List.length_append]; omega)

/- Restrict a putative signed-copy embedding to any three axes.
   Choose the origin in the weight-divisible-by-three class.
   The three axis increments are integral even with complemented copies. -/
theorem no_mod_three_parity_face (a x y z : Int)
    (base : a % 3 = 0) (xy : (a + x + y) % 3 = 0)
    (xz : (a + x + z) % 3 = 0) (yz : (a + y + z) % 3 = 0) :
    (a + x) % 3 = 0 := by
  omega

#print axioms histories_iff
#print axioms no_mod_three_parity_face
end DelayedPrismMoments
