import Std

/- The actual norm or sector bounds establish these local hypotheses.
   No finite-field library or effective recognition is assumed here. -/
namespace VisibleActivationCore

variable {I P A C : Type}

structure Layout (I P A C : Type) where
  old : (I → A) → Prop
  allowed : I → A → Prop
  small : I → (P → Prop) → Prop
  sectionAt : I → A → (P → C) → Prop
  live : C → Prop
  read : I → (P → C) → A
  unique : ∀ i a v, sectionAt i a v → read i v = a
  realized : ∀ i a, allowed i a ↔ ∃ v, sectionAt i a v ∧ ∀ p, live (v p)
  empty : ∀ i, small i (fun _ => False)
  free : ∀ i a S (z : P → C), small i S →
    ∃ v, sectionAt i a v ∧ ∀ p, S p → v p = z p

variable (L : Layout I P A C)

def passed (w : I → P → C) (J : I → Prop) : Prop :=
  ∀ S : I → P → Prop, (∀ i, L.small i (S i)) →
  ∃ x, ∃ v : I → P → C, L.old x ∧ (∀ i, L.sectionAt i (x i) (v i)) ∧
    ∀ i p, J i ∨ S i p → v i p = w i p

def projected (z : I → A) (J : I → Prop) : Prop :=
  ∃ x, L.old x ∧ ∀ i, J i → x i = z i

theorem extract {w : I → P → C} {J : I → Prop}
    (live : ∀ i p, L.live (w i p)) (h : passed L w J) :
    projected L (fun i => L.read i (w i)) J ∧ ∀ i, J i → L.allowed i (L.read i (w i)) := by
  obtain ⟨x, v, hx, hv, agree⟩ := h (fun _ _ => False) L.empty
  have eq : ∀ i, J i → L.sectionAt i (x i) (w i) := by
    intro i hi
    have hh : v i = w i := funext fun p => agree i p (.inl hi)
    exact hh ▸ hv i
  have ex : ∀ i, J i → x i = L.read i (w i) :=
    fun i hi => (L.unique i _ _ (eq i hi)).symm
  refine ⟨⟨x, hx, ex⟩, ?_⟩
  intro i hi
  rw [← ex i hi]
  exact (L.realized i _).mpr ⟨_, eq i hi, live i⟩

theorem fill {w : I → P → C} {J : I → Prop} {x : I → A}
    (old : L.old x) (h : ∀ i, J i → L.sectionAt i (x i) (w i)) : passed L w J := by
  classical
  intro S ok
  have pick : ∀ i, ∃ v, L.sectionAt i (x i) v ∧ ∀ p, J i ∨ S i p → v p = w i p := by
    intro i
    by_cases vis : J i
    · exact ⟨w i, h i vis, fun _ _ => rfl⟩
    · obtain ⟨v, hv, hg⟩ := L.free i (x i) _ (w i) (ok i)
      exact ⟨v, hv, fun p hp => hg p (hp.resolve_left vis)⟩
  exact ⟨x, fun i => (pick i).choose, old, fun i => (pick i).choose_spec.1,
    fun i => (pick i).choose_spec.2⟩

theorem fixed (J : I → Prop) (filler : ∃ c, L.live c) :
    (∃ w : I → P → C, (∀ i p, L.live (w i p)) ∧ passed L w J) ↔
    ∃ x, L.old x ∧ ∀ i, J i → L.allowed i (x i) := by
  classical
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨⟨x, hx, he⟩, ha⟩ := extract L hw hp
    exact ⟨x, hx, fun i hi => (he i hi).symm ▸ ha i hi⟩
  · rintro ⟨x, hx, good⟩
    obtain ⟨c, hc⟩ := filler
    have pick : ∀ i, ∃ v : P → C, (∀ p, L.live (v p)) ∧ (J i → L.sectionAt i (x i) v) := by
      intro i
      by_cases h : J i
      · obtain ⟨v, hv, hg⟩ := (L.realized i _).mp (good i h)
        exact ⟨v, hg, fun _ => hv⟩
      · exact ⟨fun _ => c, fun _ => hc, fun hi => False.elim (h hi)⟩
    exact ⟨fun i => (pick i).choose, fun i => (pick i).choose_spec.1,
      fill L hx (fun i => (pick i).choose_spec.2)⟩

theorem moving (test : (I → Prop) → Prop) (seen : ∀ i, ∃ J, test J ∧ J i) :
    (∃ w : I → P → C, (∀ i p, L.live (w i p)) ∧ ∀ J, test J → passed L w J) ↔
    ∃ z : I → A, (∀ i, L.allowed i (z i)) ∧ ∀ J, test J → projected L z J := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨_, ?_, fun J hj => (extract L hw (h J hj)).1⟩
    intro i
    obtain ⟨J, hj, hi⟩ := seen i
    exact (extract L hw (h J hj)).2 i hi
  · rintro ⟨z, hz, h⟩
    have pick := fun i => (L.realized i _).mp (hz i)
    refine ⟨fun i => (pick i).choose, fun i => (pick i).choose_spec.2, ?_⟩
    intro J hj
    obtain ⟨x, hx, he⟩ := h J hj
    apply fill L hx
    intro i hi
    rw [he i hi]
    exact (pick i).choose_spec.1

theorem signs (e : Bool → Bool → Bool → Fin 15)
    (f : ∀ a b c, e a b c = e (!a) b c)
    (g : ∀ a b c, e a b c = e a (!b) c)
    (h : ∀ a b c, e a b c = e a b (!c))
    (opp : ∀ a b c, ((e a b c).val + (e (!a) (!b) (!c)).val) % 15 = 0)
    (a b c : Bool) : (e a b c).val = 0 := by
  have u := opp a b c
  rw [← h (!a) (!b) c, ← g (!a) b c, ← f a b c] at u
  omega

#print axioms extract
#print axioms fill
#print axioms fixed
#print axioms moving
#print axioms signs
end VisibleActivationCore
