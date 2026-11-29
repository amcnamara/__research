import Std.Tactic

/-! Signed single-color moves of a complete folded right scope, after token recognition. -/
namespace FoldedMaskCycle

variable {ι : Type} [DecidableEq ι]

abbrev Mask (ι : Type) := ι → Bool

def empty : Mask ι := fun _ => false
def point (z : ι) : Mask ι := fun i => decide (i = z)
def indicator (xs : List ι) : Mask ι := fun i => decide (i ∈ xs)
def add (a b : Mask ι) : Mask ι := fun i => a i ^^ b i

/-- The finite binary dot product on the named color universe. -/
def dot : List ι → Mask ι → Mask ι → Bool
  | [], _, _ => false
  | i :: rest, c, a => (c i && a i) ^^ dot rest c a

private theorem distribute (c a b x y : Bool) :
    ((c && (a ^^ b)) ^^ (x ^^ y)) = (((c && a) ^^ x) ^^ ((c && b) ^^ y)) := by
  cases c <;> cases a <;> cases b <;> cases x <;> cases y <;> rfl

omit [DecidableEq ι] in
theorem dot_add (u : List ι) (c a b : Mask ι) :
    dot u c (add a b) = (dot u c a ^^ dot u c b) := by
  induction u with
  | nil => rfl
  | cons i us ih => simpa only [dot, add, ih] using distribute (c i) (a i) (b i) (dot us c a) (dot us c b)

omit [DecidableEq ι] in
private theorem dot_empty (u : List ι) (c : Mask ι) : dot u c empty = false := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [dot, empty, ih]

omit [DecidableEq ι] in
private theorem dot_comm (u : List ι) (a b : Mask ι) : dot u a b = dot u b a := by
  induction u with
  | nil => rfl
  | cons i us ih => simp only [dot, ih, Bool.and_comm (a i) (b i)]

private theorem dot_point (u : List ι) (simple : u.Nodup) (c : Mask ι) (z : ι) :
    dot u c (point z) = (if z ∈ u then c z else false) := by
  induction u with
  | nil => simp [dot]
  | cons i us ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp simple
    by_cases h : i = z
    · subst i
      simp [dot, point, ih tail, fresh]
    · simp [dot, point, h, Ne.symm h, ih tail]

omit [DecidableEq ι] in
private theorem add_empty (a : Mask ι) : add empty a = a := by
  funext i
  simp [empty, add]

private theorem toggle_cons (z : ι) (xs : List ι) (fresh : z ∉ xs) :
    add (indicator xs) (point z) = indicator (z :: xs) := by
  funext i
  by_cases h : i = z
  · subst i
    simp [add, point, indicator, fresh]
  · simp [add, point, indicator, h]

/-- In the printer, top is the excluded maximum in the canonical representation. -/
structure Domain (ι : Type) where
  top : ι
  lower : Mask ι

def Valid (u : List ι) (d : Domain ι) : Prop :=
  d.top ∈ u ∧ d.lower d.top = false ∧ ∀ i, d.lower i = true → i ∈ u

def Has (d : Domain ι) (z : ι) : Prop := z = d.top ∨ d.lower z = true
def Canon (d : Domain ι) (a : Mask ι) : Prop := ∀ i, a i = true → d.lower i = true

/-- A top toggle folds back by complementing every lower entry of this domain. -/
def step (d : Domain ι) (a : Mask ι) (z : ι) : Mask ι :=
  add a (if z = d.top then d.lower else point z)

def domainParity (u : List ι) (d : Domain ι) (c : Mask ι) : Bool :=
  c d.top ^^ dot u c d.lower

abbrev Tokens (ι : Type) := Mask ι → Mask ι → ι → Bool → Prop

/-- A physical gauge changes the literal parity at both endpoints of a marked token. -/
def Marked (ds : List (Domain ι)) (g : Mask ι → Bool) : Tokens ι :=
  fun a b z h => ∃ d ∈ ds, Canon d a ∧ Has d z ∧ b = step d a z ∧
    h = ((!decide (z = d.top)) ^^ g a ^^ g b)

def Fits (edges : Tokens ι) (c : Mask ι) (p : Mask ι → Bool) : Prop :=
  ∀ a b z h, edges a b z h → (p a ^^ p b) = ((!h) ^^ c z)

private def Steps (ds : List (Domain ι)) (c : Mask ι) (p : Mask ι → Bool) : Prop :=
  ∀ d ∈ ds, ∀ a, Canon d a → ∀ z, Has d z →
    (p a ^^ p (step d a z)) = (decide (z = d.top) ^^ c z)

private theorem gauge_bits (a b ga gb foldBit c : Bool) :
    ((a ^^ b) = ((!((!foldBit) ^^ ga ^^ gb)) ^^ c)) ↔
    (((a ^^ ga) ^^ (b ^^ gb)) = (foldBit ^^ c)) := by
  cases a <;> cases b <;> cases ga <;> cases gb <;> cases foldBit <;> cases c <;> decide

private theorem remove_gauge (ds : List (Domain ι)) (g : Mask ι → Bool) (c : Mask ι)
    (p : Mask ι → Bool) :
    Fits (Marked ds g) c p ↔ Steps ds c (fun a => p a ^^ g a) := by
  constructor
  · intro fit d hd a ha z hz
    apply (gauge_bits _ _ _ _ _ _).mp
    exact fit a _ z _ ⟨d, hd, ha, hz, rfl, rfl⟩
  · intro steps a b z h edge
    obtain ⟨d, hd, ha, hz, rfl, rfl⟩ := edge
    exact (gauge_bits _ _ _ _ _ _).mpr (steps d hd a ha z hz)

private theorem cancel_left (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

private theorem extend_value (p q b c : Bool) (hs : (p ^^ q) = c) :
    p = b → q = (b ^^ c) := by
  intro h
  subst b
  cases p <;> cases q <;> cases c <;> simp_all

private theorem evaluation_steps (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (c : Mask ι)
    (odd : ∀ d ∈ ds, domainParity u d c = true) : Steps ds c (dot u c) := by
  intro d hd a _ z hz
  rw [step, dot_add, cancel_left]
  by_cases h : z = d.top
  · subst z
    have eqn := odd d hd
    simp only [domainParity] at eqn
    simp only [if_pos rfl, decide_true, Bool.true_xor]
    cases h₁ : c d.top <;> cases h₂ : dot u c d.lower <;> simp_all
  · have lower : d.lower z = true := hz.resolve_left h
    simp [h, dot_point u simple c, (valid d hd).2.2 z lower]

private theorem partial_evaluation (u : List ι) (simple : u.Nodup) (d : Domain ι)
    (valid : Valid u d) (c : Mask ι) (p : Mask ι → Bool)
    (moves : ∀ a, Canon d a → ∀ z, Has d z →
      (p a ^^ p (step d a z)) = (decide (z = d.top) ^^ c z))
    (xs : List ι) (hs : xs.Nodup) (inside : ∀ i ∈ xs, d.lower i = true) :
    p (indicator xs) = (p empty ^^ dot u c (indicator xs)) := by
  induction xs with
  | nil =>
    have e : indicator ([] : List ι) = empty := by funext i; simp [indicator, empty]
    simp [e, dot_empty]
  | cons z xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hs
    have lower := inside z (by simp)
    have notTop : z ≠ d.top := by
      intro eqn
      subst z
      simp [valid.2.1] at lower
    have rest : ∀ i ∈ xs, d.lower i = true := by
      intro i hi
      exact inside i (by simp [hi])
    have canon : Canon d (indicator xs) := by
      intro i hi
      exact rest i (by simpa [indicator] using hi)
    have change := moves (indicator xs) canon z (Or.inr lower)
    have next : step d (indicator xs) z = indicator (z :: xs) := by
      simpa [step, notTop] using toggle_cons z xs fresh
    rw [next] at change
    simp only [notTop, decide_false, Bool.false_xor] at change
    have val := extend_value _ _ _ _ change (ih tail rest)
    rw [← toggle_cons z xs fresh, dot_add, dot_point u simple c, if_pos (valid.2.2 z lower)]
    rw [← toggle_cons z xs fresh] at val
    simpa only [Bool.xor_assoc] using val

private theorem evaluation_from_root (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (c : Mask ι) (p : Mask ι → Bool) (moves : Steps ds c p)
    (d : Domain ι) (hd : d ∈ ds) (a : Mask ι) (canon : Canon d a) :
    p a = (p empty ^^ dot u c a) := by
  have repr : indicator (u.filter a) = a := by
    funext i
    cases h : a i with
    | false => simp [indicator, h]
    | true => simp [indicator, h, (valid d hd).2.2 i (canon i h)]
  rw [← repr]
  apply partial_evaluation u simple d (valid d hd) c p (moves d hd) _ (simple.filter _)
  intro i hi
  exact canon i (List.mem_filter.mp hi).2

private theorem odd_from_steps (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (c : Mask ι) (p : Mask ι → Bool) (moves : Steps ds c p) :
    ∀ d ∈ ds, domainParity u d c = true := by
  intro d hd
  have root : Canon d empty := by intro i hi; simp [empty] at hi
  have fold := moves d hd empty root d.top (Or.inl rfl)
  have value := evaluation_from_root u simple ds valid c p moves d hd d.lower (fun _ hi => hi)
  simp only [step, if_pos rfl, if_true, add_empty, decide_true, Bool.true_xor] at fold
  rw [value, cancel_left] at fold
  unfold domainParity
  rw [fold]
  cases c d.top <;> rfl

/-- Precisely one affine parity equation per contributing domain. -/
theorem compatible_iff_odd (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (g : Mask ι → Bool) (c : Mask ι) :
    (∃ p, Fits (Marked ds g) c p) ↔ ∀ d ∈ ds, domainParity u d c = true := by
  constructor
  · rintro ⟨p,hp⟩
    exact odd_from_steps u simple ds valid c _ ((remove_gauge ds g c p).mp hp)
  · intro odd
    refine ⟨fun a => dot u c a ^^ g a, (remove_gauge ds g c _).mpr ?_⟩
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using
      evaluation_steps u simple ds valid c odd

private theorem solve_gauge (a g v : Bool) (h : (a ^^ g) = v) : a = (g ^^ v) := by
  cases a <;> cases g <;> cases v <;> simp_all

/-- All physical bits on canonical masks, including the arbitrary common root value. -/
theorem word_on_canonical (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (g : Mask ι → Bool) (c : Mask ι) (p : Mask ι → Bool)
    (fit : Fits (Marked ds g) c p) (d : Domain ι) (hd : d ∈ ds) (a : Mask ι) (ha : Canon d a) :
    p a = (g a ^^ ((p empty ^^ g empty) ^^ dot u c a)) := by
  exact solve_gauge _ _ _ (evaluation_from_root u simple ds valid c _
    ((remove_gauge ds g c p).mp fit) d hd a ha)

private theorem root_difference (g b i j x : Bool) :
    (g ^^ ((i ^^ b) ^^ x)) = ((g ^^ ((j ^^ b) ^^ x)) ^^ (i ^^ j)) := by
  cases g <;> cases b <;> cases i <;> cases j <;> cases x <;> rfl

theorem unique_up_to_complement (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (g : Mask ι → Bool) (c : Mask ι) (p q : Mask ι → Bool)
    (fp : Fits (Marked ds g) c p) (fq : Fits (Marked ds g) c q) :
    ∃ flip : Bool, ∀ d ∈ ds, ∀ a, Canon d a → p a = (q a ^^ flip) := by
  refine ⟨p empty ^^ q empty, ?_⟩
  intro d hd a ha
  rw [word_on_canonical u simple ds valid g c p fp d hd a ha,
      word_on_canonical u simple ds valid g c q fq d hd a ha]
  exact root_difference _ _ _ _ _

/-- A unit color passes the received cycle tests precisely for a common label. -/
theorem singleton_compatible (u : List ι) (simple : u.Nodup) (ds : List (Domain ι))
    (valid : ∀ d ∈ ds, Valid u d) (g : Mask ι → Bool) (z : ι) (hz : z ∈ u) :
    (∃ p, Fits (Marked ds g) (point z) p) ↔ ∀ d ∈ ds, Has d z := by
  rw [compatible_iff_odd u simple ds valid]
  have unit : ∀ d ∈ ds, domainParity u d (point z) = true ↔ Has d z := by
    intro d hd
    rw [domainParity, dot_comm, dot_point u simple, if_pos hz]
    by_cases ht : z = d.top
    · subst z
      simp [point, Has, (valid d hd).2.1]
    · simp [point, Has, ht, Ne.symm ht]
  exact ⟨fun h d hd => (unit d hd).mp (h d hd), fun h d hd => (unit d hd).mpr (h d hd)⟩

theorem step_canonical (d : Domain ι) (a : Mask ι) (ha : Canon d a) (z : ι) (hz : Has d z) :
    Canon d (step d a z) := by
  intro i hi
  cases hv : a i with
  | true => exact ha i hv
  | false =>
    by_cases ht : z = d.top
    · simpa [step, ht, add, hv] using hi
    · have eqn : i = z := by simpa [step, ht, add, hv, point] using hi
      exact eqn ▸ hz.resolve_left ht

def Incident (edges : Tokens ι) (a : Mask ι) (z : ι) : Prop :=
  ∃ b h, edges a b z h ∨ edges b a z h

/-- Incident colors give the union of all domains realizing this named mask. -/
theorem incident_iff (ds : List (Domain ι)) (g : Mask ι → Bool) (a : Mask ι) (z : ι) :
    Incident (Marked ds g) a z ↔ ∃ d ∈ ds, Canon d a ∧ Has d z := by
  constructor
  · rintro ⟨b,h,edge | edge⟩
    · obtain ⟨d,hd,ha,hz,_,_⟩ := edge
      exact ⟨d,hd,ha,hz⟩
    · obtain ⟨d,hd,hb,hz,rfl,_⟩ := edge
      exact ⟨d,hd,step_canonical d b hb z hz,hz⟩
  · rintro ⟨d,hd,ha,hz⟩
    exact ⟨_,_,Or.inl ⟨d,hd,ha,hz,rfl,rfl⟩⟩

def content (d : Domain ι) (z : ι) : Bool := decide (z = d.top) || d.lower z

private theorem content_true (d : Domain ι) (z : ι) : content d z = true ↔ Has d z := by
  simp [content, Has]

/-- At the single-domain cardinality, every domain at the mask equals the observed color list. -/
theorem domain_at_exact_count (u : List ι) (ds : List (Domain ι)) (g : Mask ι → Bool)
    (a : Mask ι) (seen : Mask ι) (observed : ∀ z, seen z = true ↔ Incident (Marked ds g) a z)
    (d : Domain ι) (hd : d ∈ ds) (ha : Canon d a)
    (size : (u.filter seen).length = (u.filter (content d)).length) :
    u.filter (content d) = u.filter seen := by
  have incl (z : ι) (hz : content d z = true) : seen z = true :=
    (observed z).mpr ((incident_iff ds g a z).mpr ⟨d,hd,ha,(content_true d z).mp hz⟩)
  have rule : (fun z => content d z && seen z) = content d := by
    funext z
    cases h : content d z <;> simp_all
  have sub := List.filter_sublist (p := content d) (l := u.filter seen)
  rw [List.filter_filter, rule] at sub
  exact sub.eq_of_length size.symm

abbrev NamedTokens (ν ι : Type) := ν → ν → ι → Bool → Prop

/-- Exact content of the upstream token recognition and name identification premise. -/
def Recognizes {ν : Type} (E : NamedTokens ν ι) (ds : List (Domain ι))
    (name : Mask ι → ν) (g : ν → Bool) : Prop :=
  ∀ x y z h, E x y z h ↔
    ∃ a b, name a = x ∧ name b = y ∧ Marked ds (fun s => g (name s)) a b z h

def NamedFits {ν : Type} (E : NamedTokens ν ι) (c : Mask ι) (word : ν → Bool) : Prop :=
  ∀ x y z h, E x y z h → (word x ^^ word y) = ((!h) ^^ c z)

private theorem named_pullback {ν : Type} (ds : List (Domain ι)) (name : Mask ι → ν)
    (g : ν → Bool) (E : NamedTokens ν ι) (recognized : Recognizes E ds name g)
    (c : Mask ι) (word : ν → Bool) (fits : NamedFits E c word) :
    Fits (Marked ds (fun a => g (name a))) c (fun a => word (name a)) := by
  intro a b z h edge
  exact fits _ _ z h ((recognized _ _ _ _).mpr ⟨a,b,rfl,rfl,edge⟩)

/-- Sufficiency and necessity on arbitrary received names. Only used masks need decode exactly. -/
theorem named_compatible_iff_odd {ν : Type} (u : List ι) (simple : u.Nodup)
    (ds : List (Domain ι)) (valid : ∀ d ∈ ds, Valid u d)
    (name : Mask ι → ν) (decode : ν → Mask ι)
    (inverse : ∀ d ∈ ds, ∀ a, Canon d a → decode (name a) = a)
    (g : ν → Bool) (E : NamedTokens ν ι) (recognized : Recognizes E ds name g) (c : Mask ι) :
    (∃ word, NamedFits E c word) ↔ ∀ d ∈ ds, domainParity u d c = true := by
  have decoded := compatible_iff_odd u simple ds valid (fun a => g (name a)) c
  constructor
  · rintro ⟨p,fit⟩
    exact decoded.mp ⟨_,named_pullback ds name g E recognized c p fit⟩
  · intro odd
    obtain ⟨p,fit⟩ := decoded.mpr odd
    refine ⟨fun v => p (decode v), ?_⟩
    intro x y z h token
    obtain ⟨a,b,rfl,rfl,edge⟩ := (recognized x y z h).mp token
    obtain ⟨d,hd,ha,hz,rfl,literal⟩ := edge
    dsimp only
    rw [inverse d hd a ha, inverse d hd _ (step_canonical d a ha z hz)]
    exact fit _ _ _ _ ⟨d,hd,ha,hz,rfl,literal⟩

theorem named_word_on_canonical {ν : Type} (u : List ι) (simple : u.Nodup)
    (ds : List (Domain ι)) (valid : ∀ d ∈ ds, Valid u d) (name : Mask ι → ν)
    (g : ν → Bool) (E : NamedTokens ν ι) (recognized : Recognizes E ds name g)
    (c : Mask ι) (word : ν → Bool) (fits : NamedFits E c word)
    (d : Domain ι) (hd : d ∈ ds) (a : Mask ι) (ha : Canon d a) :
    word (name a) = (g (name a) ^^ ((word (name empty) ^^ g (name empty)) ^^ dot u c a)) :=
  word_on_canonical u simple ds valid _ c _ (named_pullback ds name g E recognized c word fits) d hd a ha

structure Move (ι : Type) where
  domain : Domain ι
  color : ι

def isFold (e : Move ι) : Bool := decide (e.color = e.domain.top)

def follow : List (Move ι) → Mask ι → Mask ι
  | [], a => a
  | e :: es, a => follow es (step e.domain a e.color)

def colorSum : List (Move ι) → Mask ι
  | [] => empty
  | e :: es => add (point e.color) (colorSum es)

def foldedDomains : List (Move ι) → Mask ι
  | [] => empty
  | e :: es => add (fun i => isFold e && content e.domain i) (foldedDomains es)

private theorem color_step (e : Move ι) (separate : e.domain.lower e.domain.top = false)
    (a : Mask ι) (i : ι) :
    point e.color i = ((a i ^^ step e.domain a e.color i) ^^ (isFold e && content e.domain i)) := by
  by_cases top : e.color = e.domain.top
  · by_cases here : i = e.domain.top
    · subst i
      simp [point, step, isFold, content, add, top, separate]
    · simp only [point, step, isFold, content, add, top, here, decide_false, decide_true,
        if_true, Bool.false_or, Bool.true_and]
      cases a i <;> cases e.domain.lower i <;> rfl
  · simp [step, add, isFold, top, cancel_left]

private theorem splice (a b c s t : Bool) :
    ((a ^^ b ^^ s) ^^ (b ^^ c ^^ t)) = ((a ^^ c) ^^ (s ^^ t)) := by
  cases a <;> cases b <;> cases c <;> cases s <;> cases t <;> rfl

theorem color_path (moves : List (Move ι))
    (separate : ∀ e ∈ moves, e.domain.lower e.domain.top = false) (a : Mask ι) (i : ι) :
    colorSum moves i = ((a i ^^ follow moves a i) ^^ foldedDomains moves i) := by
  induction moves generalizing a with
  | nil => simp [colorSum, follow, foldedDomains, empty]
  | cons e es ih =>
    have tail := ih (fun f hf => separate f (by simp [hf])) (step e.domain a e.color)
    simp only [colorSum, add, follow, foldedDomains]
    rw [color_step e (separate e (by simp)) a i, tail]
    exact splice _ _ _ _ _

/-- The observed color incidence of a closed walk is the sum of its actual folded domains.
    The walk may repeat tokens or follow any surviving subgraph. -/
theorem closed_color_sum (moves : List (Move ι))
    (separate : ∀ e ∈ moves, e.domain.lower e.domain.top = false)
    (a : Mask ι) (closed : follow moves a = a) : colorSum moves = foldedDomains moves := by
  funext i
  simpa [closed] using color_path moves separate a i

#print axioms compatible_iff_odd
#print axioms word_on_canonical
#print axioms unique_up_to_complement
#print axioms singleton_compatible
#print axioms incident_iff
#print axioms domain_at_exact_count
#print axioms named_compatible_iff_odd
#print axioms named_word_on_canonical
#print axioms closed_color_sum

end FoldedMaskCycle
