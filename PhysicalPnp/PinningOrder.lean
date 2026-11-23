import PhysicalPnp.ParityQueries
import PhysicalPnp.CubicEncodingPhase

/-! Interaction order of Boolean conjunction and polynomial parity probes. -/

namespace PhysicalPnp.PinningOrder

open ParityQueries

abbrev Bits (s : ℕ) := Fin s → Bool
abbrev Pins (ι : Type) := List (ι × Bool)

def accepts {ι : Type} (ps : Pins ι) (x : ι → Bool) : Bool :=
  ps.all (fun p => x p.1 == p.2)

def select {ι : Type} (w : Finset (ι → Bool)) (ps : Pins ι) : Finset (ι → Bool) :=
  w.filter (fun x => accepts ps x)

def side {ι : Type} (w : Finset (ι → Bool)) (i : ι) (b : Bool) : Finset (ι → Bool) :=
  w.filter (fun x => x i = b)

private theorem select_cons {ι : Type} (w : Finset (ι → Bool)) (i : ι) (b : Bool) (ps : Pins ι) :
    select w ((i, b) :: ps) = select (side w i b) ps := by
  ext x
  simp [select, side, accepts, and_assoc]

private theorem side_card {ι : Type} (w : Finset (ι → Bool)) (i : ι) :
    (side w i false).card + (side w i true).card = w.card := by
  simpa [side] using Finset.filter_card_add_filter_neg_card_eq_card (s := w) (fun x => x i = false)

def splits {s : ℕ} (w : Finset (Bits s)) (i : Fin s) : Bool :=
  decide ((side w i false).Nonempty ∧ (side w i true).Nonempty)

def nextCoord {s : ℕ} (w : Finset (Bits s)) : Option (Fin s) :=
  (List.finRange s).find? (splits w)

def smallerBit {s : ℕ} (w : Finset (Bits s)) (i : Fin s) : Bool :=
  decide ((side w i true).card < (side w i false).card)

/-- Choose the first varying coordinate and retain its smaller side, with ties favoring false. -/
def isolateAux {s : ℕ} : ℕ → Finset (Bits s) → Pins (Fin s)
  | 0, _ => []
  | t + 1, w =>
    match nextCoord w with
    | none => []
    | some i =>
      let b := smallerBit w i
      (i, b) :: isolateAux t (side w i b)

def isolate {s : ℕ} (w : Finset (Bits s)) : Pins (Fin s) := isolateAux w.card w

private theorem some_split {s : ℕ} {w : Finset (Bits s)} (two : 1 < w.card) :
    ∃ i, splits w i = true := by
  obtain ⟨x, hx, y, hy, diff⟩ := Finset.one_lt_card.mp two
  obtain ⟨i, hi⟩ := Function.ne_iff.mp diff
  refine ⟨i, ?_⟩
  simp only [splits, decide_eq_true_eq]
  cases h : x i <;> cases g : y i
  · exact (hi (h.trans g.symm)).elim
  · exact ⟨⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩, ⟨y, Finset.mem_filter.mpr ⟨hy, g⟩⟩⟩
  · exact ⟨⟨y, Finset.mem_filter.mpr ⟨hy, g⟩⟩, ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩⟩
  · exact (hi (h.trans g.symm)).elim

private theorem smaller_half {s : ℕ} {w : Finset (Bits s)} {i : Fin s} (h : splits w i = true) :
    (side w i (smallerBit w i)).Nonempty ∧ 2 * (side w i (smallerBit w i)).card ≤ w.card := by
  obtain ⟨left, right⟩ := of_decide_eq_true h
  have sum := side_card w i
  by_cases ht : (side w i true).card < (side w i false).card
  · simp only [smallerBit, ht, decide_true]
    exact ⟨right, by omega⟩
  · simp only [smallerBit, ht, decide_false]
    exact ⟨left, by omega⟩

private theorem splits_mono {s : ℕ} {v w : Finset (Bits s)} (sub : v ⊆ w) (i : Fin s) :
    splits v i = true → splits w i = true := by
  simp only [splits, decide_eq_true_eq]
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact ⟨⟨x, Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩⟩,
    ⟨y, Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩⟩⟩

private theorem fixed_coordinate {s : ℕ} (w : Finset (Bits s)) (i : Fin s) (b : Bool) :
    splits (side w i b) i ≠ true := by
  rintro h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := of_decide_eq_true h
  simp only [side, Finset.mem_filter] at hx hy
  cases b
  · exact Bool.false_ne_true (hy.1.2.symm.trans hy.2)
  · exact Bool.false_ne_true (hx.2.symm.trans hx.1.2)

private theorem isolateAux_spec {s : ℕ} (t : ℕ) (w : Finset (Bits s))
    (pos : w.Nonempty) (fuel : w.card ≤ t) :
    let ps := isolateAux t w
    (select w ps).card = 1 ∧ 2 ^ ps.length ≤ w.card ∧
      (ps.map Prod.fst).Nodup ∧ (∀ i ∈ ps.map Prod.fst, splits w i = true) := by
  have positive := Finset.card_pos.mpr pos
  induction t generalizing w with
  | zero => omega
  | succ t ih =>
    cases next : nextCoord w with
    | none =>
      have single : w.card = 1 := by
        by_contra hn
        obtain ⟨i, hs⟩ := some_split (w := w) (by omega)
        exact (List.find?_eq_none.mp next i (List.mem_finRange i)) hs
      simp [isolateAux, next, select, accepts, single]
    | some i =>
      have split := List.find?_some next
      let b := smallerBit w i
      obtain ⟨hpos, half⟩ := smaller_half split
      have positive' := Finset.card_pos.mpr hpos
      obtain ⟨one, power, distinct, active⟩ := ih (side w i b) hpos (by dsimp [b]; omega) positive'
      have fresh : i ∉ (isolateAux t (side w i b)).map Prod.fst :=
        fun hi => fixed_coordinate w i b (active i hi)
      simp only [isolateAux, next, List.length_cons, List.map_cons, List.nodup_cons, select_cons]
      refine ⟨one, ?_, ⟨fresh, distinct⟩, ?_⟩
      · rw [pow_succ]
        change 2 ^ (isolateAux t (side w i b)).length * 2 ≤ w.card
        change 2 * (side w i b).card ≤ w.card at half
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact split
        · exact splits_mono (Finset.filter_subset _ _) j (active j hj)

/-- The actual output pins distinct coordinates and retains exactly one witness. -/
theorem isolation {s : ℕ} (w : Finset (Bits s)) (pos : w.Nonempty) :
    (select w (isolate w)).card = 1 ∧ 2 ^ (isolate w).length ≤ w.card ∧
      ((isolate w).map Prod.fst).Nodup := by
  obtain ⟨one, power, distinct, _⟩ := isolateAux_spec w.card w pos le_rfl
  exact ⟨one, power, distinct⟩

theorem isolation_order {s : ℕ} (w : Finset (Bits s)) (pos : w.Nonempty) :
    (isolate w).length ≤ w.card.log2 :=
  (Nat.le_log2 (Finset.card_pos.mpr pos).ne').mpr (isolation w pos).2.1

def mask {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) : Finset (ι → Bool) :=
  Finset.univ.filter (fun x => f x)

private theorem inter_mask {ι : Type} [Fintype ι] [DecidableEq ι] (w : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) : w ∩ mask f = w.filter (fun x => f x) := by
  ext x
  simp [mask]

theorem isolation_reply {s : ℕ} (w : Finset (Bits s)) (pos : w.Nonempty) :
    reply w (mask (accepts (isolate w))) = true := by
  rw [reply, inter_mask]
  change decide ((select w (isolate w)).card % 2 = 1) = true
  rw [(isolation w pos).1]
  decide

/-- Each subset supplies one positive monomial. The family depends only on width and degree. -/
def catalogue (s d : ℕ) : Finset (Finset (Fin s)) :=
  (Finset.range (d + 1)).biUnion (fun k => Finset.univ.powersetCard k)

@[simp] theorem mem_catalogue {s d : ℕ} {sites : Finset (Fin s)} :
    sites ∈ catalogue s d ↔ sites.card ≤ d := by
  simp [catalogue, Nat.lt_succ_iff]

theorem catalogue_size (s d : ℕ) :
    (catalogue s d).card = ∑ k ∈ Finset.range (d + 1), s.choose k := by
  rw [catalogue, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro a _ b _ ne
    change Disjoint (Finset.univ.powersetCard a) (Finset.univ.powersetCard b)
    rw [Finset.disjoint_left]
    intro u ha hb
    exact ne ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)

open scoped symmDiff

private theorem xor_reply {ι : Type} [Fintype ι] [DecidableEq ι] (w : Finset (ι → Bool))
    (f g : (ι → Bool) → Bool) :
    reply w (mask (fun x => xor (f x) (g x))) = xor (reply w (mask f)) (reply w (mask g)) := by
  have hx : mask (fun x => xor (f x) (g x)) = mask f ∆ mask g := by
    ext x
    simp only [mask, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f x <;> cases g x <;> decide
  rw [hx, reply_comm w, reply_symmDiff, reply_comm (mask f), reply_comm (mask g)]

def positive {s : ℕ} (sites : Finset (Fin s)) (x : Bits s) : Bool :=
  decide (∀ i ∈ sites, x i = true)

/-- An odd signed conjunction has an odd positive submonomial. This also works when pins repeat. -/
theorem positive_subprobe {s : ℕ} (w : Finset (Bits s)) (ps : Pins (Fin s)) (sites : Finset (Fin s))
    (odd : reply w (mask (fun x => accepts ps x && positive sites x)) = true) :
    ∃ u : Finset (Fin s), u ⊆ sites ∪ (ps.map Prod.fst).toFinset ∧
      reply w (mask (positive u)) = true := by
  induction ps generalizing sites with
  | nil =>
    exact ⟨sites, by simp, by simpa [accepts] using odd⟩
  | cons p ps ih =>
    obtain ⟨i, b⟩ := p
    let f := fun x : Bits s => accepts ps x && positive sites x
    let g := fun x : Bits s => accepts ps x && positive (insert i sites) x
    have ins (x : Bits s) : positive (insert i sites) x = (x i && positive sites x) := by
      cases h : x i <;> simp [positive, h]
    have sub (a : Finset (Fin s)) (ha : a ⊆ insert i sites) :
        a ∪ (ps.map Prod.fst).toFinset ⊆ sites ∪ (((i, b) :: ps).map Prod.fst).toFinset := by
      intro j hj
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at *
      rcases hj with hj | hj
      · rcases Finset.mem_insert.mp (ha hj) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · exact Or.inr (Or.inr hj)
    have finish (a : Finset (Fin s)) (ha : a ⊆ insert i sites)
        (detects : reply w (mask (fun x => accepts ps x && positive a x)) = true) :
        ∃ u : Finset (Fin s), u ⊆ sites ∪ (((i, b) :: ps).map Prod.fst).toFinset ∧
          reply w (mask (positive u)) = true := by
      obtain ⟨u, hu, o⟩ := ih a detects
      exact ⟨u, hu.trans (sub a ha), o⟩
    cases b with
    | true =>
      have eqn : (fun x : Bits s => accepts ((i, true) :: ps) x && positive sites x) = g := by
        funext x
        dsimp [g]
        rw [ins]
        cases h : x i <;> simp [accepts, h]
      exact finish _ (by rfl) (eqn ▸ odd)
    | false =>
      have eqn : (fun x : Bits s => accepts ((i, false) :: ps) x && positive sites x) =
          fun x => xor (f x) (g x) := by
        funext x
        simp only [f, g, ins]
        change (((x i == false) && accepts ps x) && positive sites x) = _
        cases x i <;> cases accepts ps x <;> cases positive sites x <;> rfl
      rw [eqn, xor_reply] at odd
      cases a : reply w (mask f)
      · exact finish _ (by rfl) (by simpa [a] using odd)
      · exact finish _ (Finset.subset_insert _ _) a

/-- Every nonempty relation of at most R witnesses triggers one of the fixed positive probes. -/
theorem catalogue_detects {s R : ℕ} (w : Finset (Bits s)) (pos : w.Nonempty) (small : w.card ≤ R) :
    ∃ sites ∈ catalogue s R.log2, reply w (mask (positive sites)) = true := by
  let ps := isolate w
  have odd : reply w (mask (fun x => accepts ps x && positive ∅ x)) = true := by
    simpa [ps, positive] using isolation_reply w pos
  obtain ⟨u, sub, detects⟩ := positive_subprobe w ps ∅ odd
  have card : u.card ≤ ps.length := by
    simpa using (Finset.card_le_card (show u ⊆ (ps.map Prod.fst).toFinset by simpa using sub)).trans
      (List.toFinset_card_le (ps.map Prod.fst))
  have bound : ps.length ≤ R.log2 :=
    (Nat.le_log2 (by have := Finset.card_pos.mpr pos; omega)).mpr ((isolation w pos).2.1.trans small)
  exact ⟨u, mem_catalogue.mpr (card.trans bound), detects⟩

def scanCatalogue (s d : ℕ) (measure : Finset (Fin s) → Bool) : Bool :=
  decide (((catalogue s d).filter (fun u => measure u)).Nonempty)

theorem scan_correct {s R : ℕ} (w : Finset (Bits s)) (small : w.card ≤ R) :
    scanCatalogue s R.log2 (fun sites => reply w (mask (positive sites))) = true ↔ w.Nonempty := by
  simp only [scanCatalogue, decide_eq_true_eq, Finset.Nonempty, Finset.mem_filter]
  constructor
  · rintro ⟨sites, _, detects⟩
    by_contra empty
    simp [Finset.not_nonempty_iff_eq_empty.mp empty] at detects
  · intro hw
    obtain ⟨sites, hu, detects⟩ := catalogue_detects w hw small
    exact ⟨sites, hu, detects⟩

/-- The first summand varies freely and the second holds an arbitrary fixed pattern. -/
def extend {m k : ℕ} (fixed : Bits k) (x : Bits m) : Fin m ⊕ Fin k → Bool := Sum.elim x fixed

private theorem extend_injective {m k : ℕ} (fixed : Bits k) : Function.Injective (extend (m := m) fixed) :=
  fun _ _ h => funext (fun i => congrFun h (.inl i))

def face (m : ℕ) {k : ℕ} (fixed : Bits k) : Finset (Fin m ⊕ Fin k → Bool) :=
  Finset.univ.image (extend fixed)

@[simp] theorem face_card (m : ℕ) {k : ℕ} (fixed : Bits k) : (face m fixed).card = 2 ^ m := by
  rw [face, Finset.card_image_of_injective _ (extend_injective fixed)]
  simp

def activeSites {m k : ℕ} (sites : List (Fin m ⊕ Fin k)) : Finset (Fin m) :=
  (sites.filterMap (Sum.elim some (fun _ => none))).toFinset

@[simp] theorem mem_activeSites {m k : ℕ} {sites : List (Fin m ⊕ Fin k)} {i : Fin m} :
    i ∈ activeSites sites ↔ Sum.inl i ∈ sites := by
  simp only [activeSites, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | inl j => simpa [show j = i from Option.some.inj h] using hj
    | inr j => cases h
  · exact fun h => ⟨.inl i, h, rfl⟩

theorem active_card_le {m k : ℕ} (sites : List (Fin m ⊕ Fin k)) : (activeSites sites).card ≤ sites.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

private theorem missing {m k : ℕ} {sites : List (Fin m ⊕ Fin k)} (short : (activeSites sites).card < m) :
    ∃ i : Fin m, Sum.inl i ∉ sites := by
  by_contra! allSites
  have full : activeSites sites = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_activeSites.mpr (allSites i))
  simp [full] at short

def flip {m : ℕ} (i : Fin m) (x : Bits m) : Bits m := Function.update x i (!(x i))

@[simp] theorem flip_at {m : ℕ} (i : Fin m) (x : Bits m) : flip i x i = !(x i) := by simp [flip]

@[simp] theorem flip_twice {m : ℕ} (i : Fin m) (x : Bits m) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [flip, Function.update_of_ne h]

private theorem other_site {m k : ℕ} (fixed : Bits k) (i : Fin m) (x : Bits m)
    (j : Fin m ⊕ Fin k) (other : j ≠ Sum.inl i) :
    extend fixed (flip i x) j = extend fixed x j := by
  cases j with
  | inl j => exact Function.update_of_ne (fun h => other (congrArg Sum.inl h)) _ _
  | inr _ => rfl

/-- Pair assignments by flipping an unobserved active bit. -/
theorem invisible_of_flip {m k : ℕ} (fixed : Bits k) (i : Fin m) (f : (Fin m ⊕ Fin k → Bool) → Bool)
    (symm : ∀ x, f (extend fixed (flip i x)) = f (extend fixed x)) :
    reply (face m fixed) (mask f) = false := by
  let w := Finset.univ.filter (fun x : Bits m => f (extend fixed x))
  have stable (x : Bits m) : flip i x ∈ w ↔ x ∈ w := by simp [w, symm]
  have step (b : Bool) (x : Bits m) (hx : x ∈ side w i b) : flip i x ∈ side w i (!b) := by
    obtain ⟨inw, hit⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(stable x).mpr inw, by rw [flip_at, hit]⟩
  have equal : (side w i false).card = (side w i true).card :=
    Finset.card_nbij' (flip i) (flip i) (step false) (step true) (fun x _ => flip_twice i x)
      (fun x _ => flip_twice i x)
  have total := side_card w i
  rw [reply, inter_mask, face, Finset.filter_image, Finset.card_image_of_injective _ (extend_injective fixed)]
  change decide (w.card % 2 = 1) = false
  exact decide_eq_false (by omega)

private theorem all_congr {A : Type} (l : List A) (f g : A → Bool) (eqn : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, eqn a List.mem_cons_self, ih (fun j h => eqn j (List.mem_cons_of_mem _ h))]

/-- Even arbitrarily many pins on frozen sites cannot compensate for one missing active coordinate. -/
theorem conjunction_invisible {m k : ℕ} (fixed : Bits k) (ps : Pins (Fin m ⊕ Fin k))
    (short : (activeSites (ps.map Prod.fst)).card < m) :
    reply (face m fixed) (mask (accepts ps)) = false := by
  obtain ⟨i, miss⟩ := missing short
  apply invisible_of_flip fixed i
  intro x
  apply all_congr
  intro a ha
  rw [other_site fixed i x a.1 (fun h => miss (List.mem_map.mpr ⟨a, ha, h⟩))]

/-- Different monomials can miss different active directions. Linearity still cancels their sum. -/
theorem polynomial_invisible {m k : ℕ} (fixed : Bits k) (p : CubicEncoding.Phase (Fin m ⊕ Fin k))
    (short : ∀ term ∈ p, (activeSites term).card < m) :
    reply (face m fixed) (mask (CubicEncoding.eval p)) = false := by
  induction p with
  | nil => simp [mask, reply]
  | cons t p ih =>
    obtain ⟨i, miss⟩ := missing (short t List.mem_cons_self)
    have even := invisible_of_flip fixed i (fun x => t.all x) (fun x =>
      all_congr t _ _ (fun j hj => other_site fixed i x j (fun h => miss (h ▸ hj))))
    change reply _ (mask (fun x => xor (t.all x) (CubicEncoding.eval p x))) = false
    rw [xor_reply, even, ih (fun u hu => short u (List.mem_cons_of_mem _ hu))]
    rfl

theorem degree_invisible {m k d : ℕ} (fixed : Bits k) (p : CubicEncoding.Phase (Fin m ⊕ Fin k))
    (degree : CubicEncoding.degreeLE p d) (short : d < m) :
    reply (face m fixed) (mask (CubicEncoding.eval p)) = false :=
  polynomial_invisible fixed p (fun t ht => lt_of_le_of_lt ((active_card_le t).trans (degree t ht)) short)

def allTruePins (m k : ℕ) : Pins (Fin m ⊕ Fin k) :=
  List.ofFn (fun i : Fin m => (Sum.inl i, true))

@[simp] theorem allTruePins_length (m k : ℕ) : (allTruePins m k).length = m := by simp [allTruePins]

/-- At order m the all-positive active conjunction leaves exactly one point of the face. -/
theorem face_detected (m : ℕ) {k : ℕ} (fixed : Bits k) :
    reply (face m fixed) (mask (accepts (allTruePins m k))) = true := by
  have one : Finset.univ.filter (fun x : Bits m => accepts (allTruePins m k) (extend fixed x)) =
      {fun _ => true} := by
    ext x
    simp [accepts, allTruePins, List.all_eq_true, List.mem_ofFn, extend, funext_iff]
  rw [reply, inter_mask, face, Finset.filter_image, Finset.card_image_of_injective _ (extend_injective fixed), one]
  simp

private theorem reindex_injective {ι κ : Type} (e : ι ≃ κ) :
    Function.Injective (fun x : ι → Bool => x ∘ e.symm) := by
  intro x y same
  funext i
  simpa [Function.comp_def] using congrFun same (e i)

private theorem reindex_reply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (w : Finset (ι → Bool)) (p : CubicEncoding.Phase κ) :
    reply (w.image (fun x => x ∘ e.symm)) (mask (CubicEncoding.eval p)) =
      reply w (mask (CubicEncoding.eval (CubicEncoding.relabel e.symm p))) := by
  rw [reply, reply, inter_mask, inter_mask, Finset.filter_image,
    Finset.card_image_of_injective _ (reindex_injective e)]
  simp only [CubicEncoding.eval_relabel]

/-- A single relation in the standard s-bit input space defeats every polynomial below order m. -/
theorem blind_relation {m s : ℕ} (fits : m ≤ s) :
    ∃ w : Finset (Bits s), w.card = 2 ^ m ∧
      ∀ (d : ℕ) (p : CubicEncoding.Phase (Fin s)), CubicEncoding.degreeLE p d → d < m →
        reply w (mask (CubicEncoding.eval p)) = false := by
  let e : Fin m ⊕ Fin (s - m) ≃ Fin s := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le fits))
  let fixed : Bits (s - m) := fun _ => false
  refine ⟨(face m fixed).image (fun x => x ∘ e.symm), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (reindex_injective e), face_card]
  · intro d p deg short
    rw [reindex_reply]
    apply degree_invisible fixed _ _ short
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    simpa using deg v hv

private theorem positive_phase {s : ℕ} (u : Finset (Fin s)) :
    CubicEncoding.eval [u.toList] = positive u := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [positive, List.all_eq_true]

/-- Exact interaction order under a sparsity promise, even allowing all Boolean polynomials. -/
theorem optimal_order {s R d : ℕ} (nonzero : R ≠ 0) (fits : R ≤ 2 ^ s) :
    (∀ w : Finset (Bits s), w.card ≤ R → w.Nonempty → ∃ p : CubicEncoding.Phase (Fin s),
      CubicEncoding.degreeLE p d ∧ reply w (mask (CubicEncoding.eval p)) = true) ↔ R.log2 ≤ d := by
  constructor
  · intro detects
    by_contra! short
    have bits : R.log2 ≤ s :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le nonzero).trans fits)
    obtain ⟨w, size, blind⟩ := blind_relation bits
    have pos : w.Nonempty := Finset.card_pos.mp (by rw [size]; exact pow_pos (by decide) _)
    obtain ⟨p, deg, odd⟩ := detects w (size ▸ Nat.log2_self_le nonzero) pos
    rw [blind d p deg short] at odd
    contradiction
  · intro enough w small pos
    obtain ⟨u, hu, odd⟩ := catalogue_detects w pos small
    refine ⟨[u.toList], ?_, by rwa [positive_phase]⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    simpa using (mem_catalogue.mp hu).trans enough

/-- The smallest nonempty relation orthogonal to every degree-d mask has exactly 2^(d+1) points. -/
theorem minimum_invisible_weight {s d : ℕ} (short : d < s) :
    let invisible := fun w : Finset (Bits s) => ∀ p : CubicEncoding.Phase (Fin s),
      CubicEncoding.degreeLE p d → reply w (mask (CubicEncoding.eval p)) = false
    (∀ w : Finset (Bits s), w.Nonempty → invisible w → 2 ^ (d + 1) ≤ w.card) ∧
      ∃ w : Finset (Bits s), w.card = 2 ^ (d + 1) ∧ invisible w := by
  constructor
  · intro w pos blind
    by_contra! small
    have nz := (Finset.card_pos.mpr pos).ne'
    have fits : w.card ≤ 2 ^ s := by simpa using Finset.card_le_univ w
    have order : w.card.log2 ≤ d := Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr small)
    obtain ⟨p, deg, odd⟩ := (optimal_order nz fits).mpr order w le_rfl pos
    rw [blind p deg] at odd
    contradiction
  · obtain ⟨w, size, blind⟩ := blind_relation (Nat.succ_le_of_lt short)
    exact ⟨w, size, fun p deg => blind d p deg (Nat.lt_succ_self d)⟩

/-- Only the masks used on the empty relation's path need degree certificates. -/
theorem adaptive_blind {s R d : ℕ} (nonzero : R ≠ 0) (fits : R ≤ 2 ^ s) (short : d < R.log2)
    (reader : Reader (Bits s))
    (low : ∀ q ∈ zeroMasks reader, ∃ p : CubicEncoding.Phase (Fin s),
      CubicEncoding.degreeLE p d ∧ q = mask (CubicEncoding.eval p)) :
    ∃ w : Finset (Bits s), w.card = 2 ^ R.log2 ∧ w.Nonempty ∧ w.card ≤ R ∧
      transcript w reader = transcript ∅ reader ∧ verdict reader w = verdict reader ∅ := by
  have bits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le nonzero).trans fits)
  obtain ⟨w, size, blind⟩ := blind_relation bits
  refine ⟨w, size, Finset.card_pos.mp (by rw [size]; exact pow_pos (by decide) _),
    size ▸ Nat.log2_self_le nonzero, ?_⟩
  induction reader with
  | leaf => exact ⟨rfl, rfl⟩
  | node q lo hi ih _ =>
    obtain ⟨p, deg, rfl⟩ := low q List.mem_cons_self
    have zero := blind d p deg short
    have rest := ih (fun a ha => low a (List.mem_cons_of_mem _ ha))
    simpa [transcript, verdict, PhaseLeafCount.Tree.eval, zero] using rest

end PhysicalPnp.PinningOrder
