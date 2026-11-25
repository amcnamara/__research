import PhysicalPnp.AnchoredWord

/-! An exact list of contiguous forbidden words must distinguish settings
that fail on a single isolated pair of endpoints. Either endpoint can
repair the setting. A rule ruling it out therefore spans every bit between. -/
namespace PhysicalPnp.AnchoredWord.Records

def start (p : Ban) := p.stop - p.pattern.length
def Sees (p : Ban) (i : Fin n) : Prop := start p ≤ i.val ∧ i.val < p.stop
def slice (p : Ban) (a : Fin n → Bool) := ((List.ofFn a).take p.stop).drop (start p)

theorem fit (p : Ban) (a : Fin n → Bool) :
    Fits p (List.ofFn a) ↔ p.stop ≤ n ∧ p.pattern = slice p a := by
  by_cases h : p.stop ≤ n
  · simp [Fits, List.suffix_iff_eq_drop, slice, start, Nat.min_eq_left h, h]
  · simp [Fits, h]

theorem read_at (p : Ban) (a : Fin n → Bool) (i : Fin n) (vis : Sees p i) :
    (slice p a)[i.val-start p]? = some (a i) := by
  rw [slice, List.getElem?_drop, Nat.add_sub_of_le vis.1, List.getElem?_take_of_lt vis.2,
    List.getElem?_eq_getElem (by simp)]
  simp

theorem slice_congr (p : Ban) (a b : Fin n → Bool) (inside : p.stop ≤ n)
    (same : ∀ i, Sees p i → a i = b i) : slice p a = slice p b := by
  apply List.ext_getElem
  · simp [slice]
  · intro j ha hb
    simp only [slice, List.length_drop, List.length_take, List.length_ofFn, Nat.min_eq_left inside] at ha hb
    simp only [slice, List.getElem_drop, List.getElem_take, List.getElem_ofFn]
    apply same
    change start p ≤ start p + j ∧ start p + j < p.stop
    omega

theorem common_bit (p : Ban) (a b : Fin n → Bool) (ha : Fits p (List.ofFn a))
    (hb : Fits p (List.ofFn b)) (i : Fin n) (vis : Sees p i) : a i = b i := by
  have eq := ((fit ..).mp ha).2.symm.trans ((fit ..).mp hb).2
  exact Option.some.inj ((read_at p a i vis).symm.trans ((congrArg (fun s : List Bool =>
    s[i.val-start p]?) eq).trans (read_at p b i vis)))

theorem repair_sees (rules : List Ban) (a : Fin n → Bool) (i : Fin n) (repair : Bool) (p : Ban)
    (mem : p ∈ rules) (bad : Fits p (List.ofFn a)) (ok : Valid rules (List.ofFn (Function.update a i repair))) :
    Sees p i := by
  by_contra miss
  obtain ⟨inside, hit⟩ := (fit ..).mp bad
  apply ok p mem
  refine (fit ..).mpr ⟨inside, hit.trans (slice_congr p a _ inside ?_)⟩
  intro j touches
  have ne : j ≠ i := by rintro rfl; contradiction
  simp [Function.update_of_ne ne]

/-- An exact dictionary needs a separate rule for every assignment to the
interior free sites, even if it chooses its own rules from scratch. -/
theorem necessary (rules : List Ban) (l r : Fin n) (repair : Bool) (free : Finset (Fin n))
    (inside : ∀ i ∈ free, l < i ∧ i < r) (words : (free → Bool) → Fin n → Bool)
    (reads : ∀ a (i : free), words a i = a i)
    (bad : ∀ a, ¬ Valid rules (List.ofFn (words a)))
    (left : ∀ a, Valid rules (List.ofFn (Function.update (words a) l repair)))
    (right : ∀ a, Valid rules (List.ofFn (Function.update (words a) r repair))) :
    2 ^ free.card ≤ rules.length := by
  classical
  have hit (a : free → Bool) : ∃ p ∈ rules, Fits p (List.ofFn (words a)) := by
    by_contra! no
    exact bad a no
  choose record mem fits using hit
  let tag (a : free → Bool) : rules.toFinset := ⟨record a, List.mem_toFinset.mpr (mem a)⟩
  have inj : Function.Injective tag := by
    intro a b eq
    have same : record a = record b := congrArg Subtype.val eq
    have lo := repair_sees rules (words a) l repair _ (mem a) (fits a) (left a)
    have hi := repair_sees rules (words a) r repair _ (mem a) (fits a) (right a)
    funext i
    obtain ⟨li, ir⟩ := inside i i.property
    change l.val < i.val.val at li
    change i.val.val < r.val at ir
    have visible : Sees (record a) i.val := ⟨lo.1.trans li.le, ir.trans hi.2⟩
    rw [← reads a i, ← reads b i]
    exact common_bit _ _ _ (fits a) (same ▸ fits b) _ visible
  exact le_trans (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    using Fintype.card_le_of_injective tag inj) rules.toFinset_card_le

end PhysicalPnp.AnchoredWord.Records
