import Std.Tactic

namespace InstalledPathCertificates

inductive Walk (edge : V → V → Prop) : V → V → Prop where
  | start (s : V) : Walk edge s s
  | append {s a b} : Walk edge s a → edge a b → Walk edge s b

/-- Every augmenting walk crosses the actual row set of the opposing Hall word. -/
theorem leave_set {edge : V → V → Prop} {s t : V}
    (p : Walk edge s t) (S : V → Prop) (hs : S s) (ht : ¬ S t) :
    ∃ a b, edge a b ∧ S a ∧ ¬ S b := by
  induction p with
  | start => exact False.elim (ht hs)
  | @append a b _ last ih =>
    by_cases h : S a
    · exact ⟨a,b,last,h,ht⟩
    · exact ih h

inductive Cell where
  | installed | permitted | optional
  deriving DecidableEq

def permission : Cell → Bool → Bool
  | .installed, _ => false
  | .permitted, _ => true
  | .optional, b => b

/-- Permanent cross permissions and installed missing cells are identical at both ends. -/
theorem crossing_is_optional (kind : Cell) (lo hi : Bool)
    (old : permission kind lo = false) (new : permission kind hi = true) :
    kind = .optional ∧ lo = false ∧ hi = true := by
  cases kind <;> simp_all [permission]

theorem opposed_words (kind : V → V → Cell) (lo hi : V → V → Bool)
    {s t : V} (S : V → Prop) (hs : S s) (ht : ¬ S t)
    (p : Walk (fun a b => permission (kind a b) (lo a b) = false) s t)
    (clique : ∀ a b, S a → ¬ S b → permission (kind a b) (hi a b) = true) :
    ∃ a b, S a ∧ ¬ S b ∧ kind a b = .optional ∧ lo a b = false ∧ hi a b = true := by
  obtain ⟨a,b,edge,aa,bb⟩ := leave_set p S hs ht
  exact ⟨a,b,aa,bb,crossing_is_optional _ _ _ edge (clique a b aa bb)⟩

/-- A growing reached set allows only one direction of each unordered pair to be queried.
The two times are unrestricted, including equal times or a reversed temporal order. -/
theorem one_direction {seen : Nat → V → Prop}
    (grows : ∀ i j v, i ≤ j → seen i v → seen j v)
    (a b : V) (i j : Nat) (src : seen i a) (dst : ¬ seen i b) :
    ¬ (seen j b ∧ ¬ seen j a) := by
  rintro ⟨bSeen,aUnseen⟩
  rcases Nat.le_total i j with h | h
  · exact aUnseen (grows i j a h src)
  · exact dst (grows j i b h bSeen)

#print axioms opposed_words
#print axioms one_direction
end InstalledPathCertificates
