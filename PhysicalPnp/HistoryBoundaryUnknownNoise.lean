import PhysicalPnp.HistoryBoundaryCodeNoise

/-! A receipt may have r flips in total, with arbitrary directions. For an
increasing reader the two pure receipts on either side determine the answer
on the whole rectangle of up to r additions and up to r removals. -/
namespace PhysicalPnp.HistoryBoundaryUnknownNoise

open HistoryBoundaryCodeCapacity (Cells Upward Increasing)
open HistoryBoundaryCodeNoise (directed Received)

variable {S : Type} {b : ℕ}

def Mixed (r : ℕ) (sent x : Cells b) : Prop := directed sent x + directed x sent ≤ r

theorem received {r : ℕ} {a x : Cells b} (h : Mixed r a x) : Received r r a x := by
  unfold Mixed at h
  exact ⟨by omega,by omega⟩

/-- The lower corner drops only bits. The upper corner adds only bits. -/
theorem corners {r : ℕ} {a x : Cells b} (h : Received r r a x) :
    Mixed r a (a ∩ x) ∧ Mixed r a (a ∪ x) := by
  constructor
  · simpa [Mixed,directed,Finset.sdiff_inter_self_left,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.inter_subset_left (s₁:=a) (s₂:=x))] using h.1
  · simpa [Mixed,directed,Finset.union_sdiff_left,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_union_left (s₁:=a) (s₂:=x))] using h.2

/-- The same decoder works for both models with the same prescribed output. -/
theorem read_iff (r : ℕ) (a : Cells b) (read : Cells b → Bool) (up : Upward read) (answer : Bool) :
    (∀ x, Mixed r a x → read x=answer) ↔ (∀ x, Received r r a x → read x=answer) := by
  constructor
  · intro correct x near
    obtain ⟨low,high⟩ := corners near
    cases answer with
    | false =>
      apply Bool.eq_false_iff.mpr
      intro yes
      have top := up (Finset.subset_union_right (s₁:=a)) yes
      rw [correct (a ∪ x) high] at top
      contradiction
    | true => exact up Finset.inter_subset_right (correct _ low)
  · exact fun correct x near => correct x (received near)

/-- Three independently perturbed input cells have common lower and upper
evaluations, so inclusion fixes every output port of the same local rule. -/
theorem update_iff (r : ℕ) (a b' c answer : Cells b) (step : Rule (Cells b)) (up : Increasing step) :
    (∀ x y z, Mixed r a x → Mixed r b' y → Mixed r c z → step x y z=answer) ↔
      (∀ x y z, Received r r a x → Received r r b' y → Received r r c z → step x y z=answer) := by
  constructor
  · intro correct x y z hx hy hz
    obtain ⟨lx,hx'⟩ := corners hx
    obtain ⟨ly,hy'⟩ := corners hy
    obtain ⟨lz,hz'⟩ := corners hz
    have lo := @up (a ∩ x) (b' ∩ y) (c ∩ z) x y z
      Finset.inter_subset_right Finset.inter_subset_right Finset.inter_subset_right
    have hi := @up x y z (a ∪ x) (b' ∪ y) (c ∪ z)
      Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right
    rw [correct _ _ _ lx ly lz] at lo
    rw [correct _ _ _ hx' hy' hz'] at hi
    exact Finset.Subset.antisymm hi lo
  · exact fun correct x y z hx hy hz => correct x y z (received hx) (received hy) (received hz)

def AllReads (code : S → Cells b) (r : ℕ) : Prop :=
  ∀ f : S → Bool, ∃ read : Cells b → Bool, Upward read ∧ ∀ i x, Mixed r (code i) x → read x=f i

def Universal (code : S → Cells b) (r : ℕ) : Prop :=
  AllReads code r ∧ ∀ R : Rule S, ∃ step : Rule (Cells b), Increasing step ∧
    ∀ i j k x y z, Mixed r (code i) x → Mixed r (code j) y → Mixed r (code k) z →
      step x y z=code (R i j k)

theorem reads_rectangle (code : S → Cells b) (r : ℕ) :
    AllReads code r ↔ HistoryBoundaryCodeNoise.AllReads code r r := by
  constructor <;> intro all_ f <;> obtain ⟨read,up,correct⟩ := all_ f
  · exact ⟨read,up,fun i => (read_iff r _ read up _).mp (correct i)⟩
  · exact ⟨read,up,fun i => (read_iff r _ read up _).mpr (correct i)⟩

theorem universal_rectangle (code : S → Cells b) (r : ℕ) :
    Universal code r ↔ HistoryBoundaryCodeNoise.Universal code r r := by
  constructor
  · rintro ⟨reads,tables⟩
    refine ⟨(reads_rectangle code r).mp reads,fun R => ?_⟩
    obtain ⟨step,up,correct⟩ := tables R
    exact ⟨step,up,fun i j k => (update_iff r _ _ _ _ step up).mp (correct i j k)⟩
  · rintro ⟨reads,tables⟩
    refine ⟨(reads_rectangle code r).mpr reads,fun R => ?_⟩
    obtain ⟨step,up,correct⟩ := tables R
    exact ⟨step,up,fun i j k => (update_iff r _ _ _ _ step up).mpr (correct i j k)⟩

theorem universal_iff [Fintype S] (code : S → Cells b) (r : ℕ) :
    Universal code r ↔ ∀ i j, i≠j → 2*r < directed (code i) (code j) := by
  rw [universal_rectangle,HistoryBoundaryCodeNoise.universal_iff]
  simp only [HistoryBoundaryCodeNoise.Distance,two_mul]

/-- The direction may change across cells and updates. With the universal
code the physical readout still returns the exact logical trajectory. -/
theorem observed [Fintype S] [DecidableEq S] (code : S → Cells b) (r : ℕ) (works : Universal code r)
    (R : Rule S) (start : ℤ → S) (rows : ℕ → ℤ → Cells b)
    (load : ∀ i, Mixed r (code (start i)) (rows 0 i))
    (faults : ∀ t i, Mixed r (tickLine (HistoryBoundaryCodeNoise.transition code r R) (rows t) i) (rows (t+1) i))
    (f : S → Bool) (t : ℕ) (i : ℤ) :
    HistoryBoundaryCodeNoise.read code r f (rows t i) = f (evolve R start t i) := by
  have good := (HistoryBoundaryCodeNoise.universal_iff code r r).mp ((universal_rectangle code r).mp works)
  exact HistoryBoundaryCodeNoise.observed_evolution code good R start rows
    ⟨fun j => received (load j),fun u j => received (faults u j)⟩ f t i

open scoped symmDiff

private theorem flips (x y : Cells b) : directed x y + directed y x = (x ∆ y).card := by
  have disj : Disjoint (x \ y) (y \ x) := Finset.disjoint_left.mpr
    (fun i hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  exact (Finset.card_union_of_disjoint disj).symm

private theorem exclusive_total (x y : Cells b) : directed x y + directed y x ≤ b := by
  simpa only [flips,Fintype.card_fin] using Finset.card_le_univ (x ∆ y)

/-- Different codewords have disjoint sets of t-flip neighbors, even for
t between the allowed physical radius r and the packing radius 2r. -/
theorem packing {q b : ℕ} (code : Fin q → Cells b) (r t : ℕ) (works : Universal code r)
    (radius : t ≤ 2*r) : q*b.choose t ≤ 2^b := by
  let visit (p : Fin q × ClauseTriplePins.Position b t) := code p.1 ∆ p.2.val
  have cost (i : Fin q) (s : ClauseTriplePins.Position b t) :
      directed (code i) (visit (i,s)) + directed (visit (i,s)) (code i) = t := by
    simpa only [flips,visit,symmDiff_symmDiff_cancel_left] using s.property
  have injective : Function.Injective visit := by
    rintro ⟨i,s⟩ ⟨j,u⟩ equal
    have same : i=j := by
      by_contra ij
      have dist := (universal_iff code r).mp works
      have f := dist i j ij
      have g := dist j i (Ne.symm ij)
      have left := cost i s
      have right := cost j u
      rw [←equal] at right
      have forward := HistoryBoundaryCodeNoise.directed_triangle (code i) (visit (i,s)) (code j)
      have reverse := HistoryBoundaryCodeNoise.directed_triangle (code j) (visit (i,s)) (code i)
      omega
    subst j
    exact Prod.ext rfl (Subtype.ext (symmDiff_right_injective (code i) equal))
  simpa [ClauseTriplePins.position_count] using Fintype.card_le_of_injective visit injective

/-- The same 100-bit logical alphabet already needs more than 111 ports
when the direction of a single flip is unknown. -/
theorem hundred_lower (code : Fin (2^100) → Cells b) (works : Universal code 1) : 113≤b := by
  have bits : 100≤b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by simpa using packing code 1 0 works (by decide))
  by_contra! below
  have volume := (Nat.mul_le_mul_left (2^100) (Nat.choose_le_choose 2 bits)).trans
    ((packing code 1 2 works (by decide)).trans (Nat.pow_le_pow_right (by decide) (by omega : b≤112)))
  have numerical : 2^112 < 2^100*(Nat.choose 100 2) := by rw [Nat.choose_eq_fast_choose]; decide
  exact Nat.not_le_of_lt numerical volume

/-- The two words use complementary sets of ports. The first t coordinates
form one word, and all remaining coordinates form the other. -/
def splitCode {b t : ℕ} (fits : t≤b) (bit : Bool) : Cells b :=
  let left := Finset.univ.map (Fin.castLEEmb fits)
  if bit then left else leftᶜ

theorem boolean_rectangle (b e s : ℕ) :
    (∃ code : Bool → Cells b, HistoryBoundaryCodeNoise.Universal code e s) ↔ 2*(e+s+1)≤b := by
  constructor
  · rintro ⟨code,works⟩
    have dist := (HistoryBoundaryCodeNoise.universal_iff code e s).mp works
    have f := dist false true (by decide)
    have t := dist true false (by decide)
    have total := exclusive_total (code false) (code true)
    omega
  · intro enough
    have fits : e+s+1≤b := by omega
    let left : Cells b := Finset.univ.map (Fin.castLEEmb fits)
    have width : left.card=e+s+1 := by simp [left]
    have cap : left.card + leftᶜ.card=b := by simp
    have onlyLeft : directed left leftᶜ=left.card := by
      rw [directed,Finset.sdiff_eq_self_of_disjoint disjoint_compl_right]
    have onlyRight : directed leftᶜ left=leftᶜ.card := by
      rw [directed,Finset.sdiff_eq_self_of_disjoint disjoint_compl_left]
    refine ⟨splitCode fits,(HistoryBoundaryCodeNoise.universal_iff _ _ _).mpr ?_⟩
    intro i j ne
    cases i <;> cases j
    · exact False.elim (ne rfl)
    · change e+s < directed leftᶜ left
      rw [onlyRight]
      omega
    · change e+s < directed left leftᶜ
      rw [onlyLeft,width]
      omega
    · exact False.elim (ne rfl)

theorem boolean_mixed (b r : ℕ) :
    (∃ code : Bool → Cells b, Universal code r) ↔ 2*(2*r+1)≤b := by
  simp only [universal_rectangle,boolean_rectangle,two_mul]

theorem one_flip (b : ℕ) :
    ((∃ code : Bool → Cells b, Universal code 1) ↔ 6≤b) ∧
    ((∃ code : Bool → Cells b, HistoryBoundaryCodeNoise.Universal code 1 0) ↔ 4≤b) :=
  ⟨boolean_mixed b 1,boolean_rectangle b 1 0⟩

end PhysicalPnp.HistoryBoundaryUnknownNoise
