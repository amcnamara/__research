/- One switch per source slot. Booleans are path-oriented. A gate named z
   occurs at the middle with a changing sign, and once with a fixed sign.
   The suffix may mention arbitrary actual sites, including either occurrence. -/
namespace OneMatchingHistory

def enabled (a b c on : Bool) := (!on || a || b || c) = true

def slot (a b c on z : Bool) :=
  (a || b || (z == on)) = true ∧ (a || c || !z) = true

def choose (a b on : Bool) := on && !a && !b

theorem program (a b c on : Bool) :
    slot a b c on (choose a b on) ↔ enabled a b c on := by
  cases a <;> cases b <;> cases c <;> cases on <;> simp [slot, enabled, choose]

theorem project (a b c on z : Bool) (h : slot a b c on z) :
    enabled a b c on := by
  cases a <;> cases b <;> cases c <;> cases on <;> cases z <;>
    simp_all [slot, enabled]

theorem allSlots {I : Type} (a b c on : I → Bool) :
    (∀ i, enabled (a i) (b i) (c i) (on i)) ↔
    ∃ z : I → Bool, ∀ i, slot (a i) (b i) (c i) (on i) (z i) := by
  constructor
  · intro H
    exact ⟨fun i => choose (a i) (b i) (on i), fun i => (program ..).2 (H i)⟩
  · rintro ⟨z, h⟩ i
    exact project _ _ _ _ _ (h i)

/-- Original and complemented occurrences of a middle site in an odd path. -/
theorem middle (r : Nat) (s : Bool) :
    (if s then r + 1 else (2*r + 1) + 1 - (r + 1)) = r + 1 := by
  split <;> omega

/-- The allowance also covers all non-query updates. -/
theorem linear {H h q E k : Nat} (hH : h ≤ H) (qh : q ≤ h)
    (budget : 2*E < H + 2*(h+q)) (used : k ≤ E) :
    2 * (2*(H-h) + (h-q) + k) < 5 * H := by omega

variable {W B : Type} (body : W → Prop) (keep : W → B → Prop)

def Live (J : List B) := ∃ w, body w ∧ ∀ b ∈ J, keep w b

/-- Safety only along this very list. No closure under other histories. -/
def Paid (J R : List B) := ∀ P b Q, R = P ++ b :: Q →
  Live body keep (J ++ P) → Live body keep (J ++ P ++ [b])

theorem trace (J R : List B) (H : Live body keep J) :
    Live body keep (J ++ R) ↔ Paid body keep J R := by
  constructor
  · rintro ⟨w,hw,K⟩ P b Q h _
    subst R
    refine ⟨w,hw,fun u hu => K u ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    rcases hu with (a|a)|a
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
  · induction R generalizing J with
    | nil => simpa using fun _ : Paid body keep J [] => H
    | cons b Q ih =>
      intro K
      have h := K [] b Q rfl
      simp only [List.append_nil] at h
      have tail : Paid body keep (J ++ [b]) Q := by
        intro P u V e
        simpa using K (b :: P) u V (by simp [e])
      simpa using ih (J ++ [b]) (h H) tail

#print axioms program
#print axioms project
#print axioms allSlots
#print axioms middle
#print axioms linear
#print axioms trace
end OneMatchingHistory
