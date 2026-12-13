/- An outside bit adjacent to the entire free class admits a single trigger.
   On a restriction, only the presence of the forced word matters. -/
namespace FreeClassRestriction

variable {I W Y : Type}

theorem one_trigger (x : W → I → Bool) (t : W → Bool) (a b : I → Bool)
    (free : ∀ p : I → Bool, ∃ w, ∀ i, x w i = p i)
    (force : ∀ w i, t w = a i → x w i = b i) :
    ∃ c, ∀ i, a i = c := by
  obtain ⟨w, hw⟩ := free (fun i => !(b i))
  refine ⟨!(t w), ?_⟩
  intro i
  have ne : t w ≠ a i := by
    intro e
    have bad : (!(b i)) = b i := (hw i).symm.trans (force w i e)
    cases h : b i <;> rw [h] at bad <;> contradiction
  cases u : t w <;> cases v : a i <;>
    first | rfl | exact False.elim (ne (u.trans v.symm))

theorem missed (s : Y → I → Bool) (b : I → Bool) (c t : Bool)
    (miss : ∀ y, ¬ (∀ i, s y i = b i)) (y : Y) :
    (∀ i, t = c → s y i = b i) ↔ t ≠ c := by
  exact ⟨fun h e => miss y (fun i => h i e), fun h _ e => False.elim (h e)⟩

theorem retained (s : Y → I → Bool) (b : I → Bool) (c t : Bool)
    (inj : ∀ y z, (∀ i, s y i = s z i) → y = z) (u : Y)
    (hu : ∀ i, s u i = b i) (y : Y) :
    (∀ i, t = c → s y i = b i) ↔ (t = c → y = u) := by
  constructor
  · exact fun h e => inj y u (fun i => (h i e).trans (hu i).symm)
  · intro h i e
    exact (congrArg (fun z => s z i) (h e)).trans (hu i)

#print axioms one_trigger
#print axioms missed
#print axioms retained
end FreeClassRestriction
