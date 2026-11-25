import PhysicalPnp.FoldedPulseMixtureProbe
import PhysicalPnp.Transmission
import PhysicalPnp.UniqueProbeSharp

/-! Matching finite-precision probes using uniform mixtures of pulse
midpoints. The construction permits a fresh admissible error after every
query, depending on the entire prior transcript. -/

namespace PhysicalPnp.FoldedSAT.Pulse.MixtureProbe

open MeasureTheory
open scoped ENNReal
open RobustRibbon (Interval)
open ProbeFiles (Signs word)
open UniqueProbeTranscript (Tree scan)

noncomputable section

def center (s : Signs (n+1)) : Interval :=
  pack (n+1) s ⟨1/2,by norm_num⟩

theorem center_value (s t : Signs (n+1)) (b : Bool) :
    field (word s b) (center t) = if t=s ∧ b=true then 1 else 0 := by
  rw [center,field_pack]
  norm_num [height]

/-- Uniform finite mixture of an indexed tuple of atoms, with repetitions
allowed. -/
def atoms (b : ℕ) (positive : 0<b) (points : Fin b → Interval) : Query := by
  refine ⟨(b:ℝ≥0∞)⁻¹ • ∑ j,Measure.dirac (points j),⟨?_⟩⟩
  rw [Measure.smul_apply,Measure.finset_sum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast positive.ne') (by simp)

theorem mean_atoms (w : Word) (b : ℕ) (positive : 0<b) (points : Fin b → Interval) :
    mean w (atoms b positive points) = (∑ j,field w (points j))/b := by
  change (∫ x,field w x ∂((b:ℝ≥0∞)⁻¹ • ∑ j,Measure.dirac (points j))) = _
  rw [integral_smul_measure,integral_finset_sum_measure (fun _ _ => integrable_dirac)]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

/-- Consecutive blocks in the public binary enumeration. Unused addresses
in the last block repeat the all-false label. -/
def slot (n b g j : ℕ) : Signs (n+1) :=
  if h : g*b+j < 2^(n+1) then (Transmission.wordIndex (n+1)).symm ⟨g*b+j,h⟩ else fun _ => false

def group (n b : ℕ) (positive : 0<b) (g : ℕ) : Query :=
  atoms b positive (fun j => center (slot n b g j.val))

theorem group_contains (n b q : ℕ) (positive : 0<b) (room : 2^(n+1) ≤ b*q) (s : Signs (n+1)) :
    ∃ g < q, ∃ j : Fin b, slot n b g j.val=s := by
  let index := Transmission.wordIndex (n+1) s
  refine ⟨index.val/b,(Nat.div_lt_iff_lt_mul positive).mpr
    (index.isLt.trans_le (room.trans_eq (Nat.mul_comm b q))),⟨index.val%b,Nat.mod_lt _ positive⟩,?_⟩
  have reconstruct : index.val/b*b+index.val%b = index.val := by
    rw [Nat.mul_comm (index.val/b),Nat.div_add_mod]
  simp only [slot,reconstruct,index.isLt,↓reduceDIte]
  exact (Transmission.wordIndex (n+1)).symm_apply_apply s

theorem group_signal (s : Signs (n+1)) (b : ℕ) (positive : 0<b) (g : ℕ)
    (j : Fin b) (hit : slot n b g j.val=s) : 1/(b:ℝ) ≤ mean (word s true) (group n b positive g) := by
  rw [group,mean_atoms]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  let f (i : Fin b) := field (word s true) (center (slot n b g i.val))
  have nn (i : Fin b) : 0 ≤ f i := (bounds _ _).1
  have one : f j = 1 := by simp [f,hit,center_value]
  exact one ▸ Finset.single_le_sum (s := Finset.univ) (f := f) (fun i _ => nn i) (Finset.mem_univ j)

abbrev History := List (Query × ℝ)
abbrev Response := History → Query → ℝ

/-- The latest query/reply pair is at the head of the stored history. -/
def observe (reply : Response) : Reader → History → Bool × ℕ
  | .leaf b, _ => (b,0)
  | .ask μ next, h =>
    let y := reply h μ
    let result := observe reply (next y) ((μ,y)::h)
    (result.1,result.2+1)

theorem observe_fixed (read : Query → ℝ) (T : Reader) (h : History) :
    observe (fun _ => read) T h = (T.run read,T.cost read) := by
  induction T generalizing h with
  | leaf _ => rfl
  | ask μ next ih =>
    simp only [observe,ih,Tree.run,Tree.cost,Tree.trace,List.length_cons]

def Reliable (n : ℕ) (ε : ℝ) (T : Reader) : Prop :=
  ∀ (s : Signs (n+1)) (b : Bool) (reply : Response),
    (∀ h,Within ε (word s b) (reply h)) → (observe reply T []).1=b

theorem reliable_correct (T : Reader) (safe : Reliable n ε T) : Correct n ε T := by
  intro s b read allowed
  simpa only [observe_fixed] using safe s b (fun _ => read) (fun _ => allowed)

def reader (n b q : ℕ) (positive : 0<b) (ε : ℝ) : Reader :=
  scan (group n b positive) (fun _ a => decide (ε < a)) (List.range q)

private theorem scan_cap (queries : ℕ → Query) (test : ℕ → ℝ → Bool) (gs : List ℕ)
    (reply : Response) (h : History) : (observe reply (scan queries test gs) h).2 ≤ gs.length := by
  induction gs generalizing h with
  | nil => exact le_rfl
  | cons g gs ih =>
    cases r : test g (reply h (queries g)) <;> simp [scan,observe,r,ih]

private theorem scan_reject (queries : ℕ → Query) (test : ℕ → ℝ → Bool) (gs : List ℕ)
    (reply : Response) (h : History) (no : ∀ g h,test g (reply h (queries g))=false) :
    (observe reply (scan queries test gs) h).1=false := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih => simp [scan,observe,no,ih]

private theorem scan_accept (queries : ℕ → Query) (test : ℕ → ℝ → Bool) (gs : List ℕ)
    (reply : Response) (h : History) (yes : ∃ g∈gs,∀ h,test g (reply h (queries g))=true) :
    (observe reply (scan queries test gs) h).1=true := by
  induction gs generalizing h with
  | nil => simp at yes
  | cons g gs ih =>
    obtain ⟨i,mem,detects⟩ := yes
    by_cases pass : test g (reply h (queries g))=true
    · simp [scan,observe,pass]
    · have tail : i∈gs := (List.mem_cons.mp mem).resolve_left (fun eq => pass (eq ▸ detects h))
      simpa [scan,observe,pass] using ih ((queries g,reply h (queries g))::h) ⟨i,tail,detects⟩

/-- One mixture tests a block of b labels with a strict signal margin.
The query count applies to arbitrary adaptive reply histories. -/
theorem reader_spec (n b q : ℕ) (positive : 0<b) (ε : ℝ)
    (margin : 2*ε*(b:ℝ)<1) (room : 2^(n+1) ≤ b*q) :
    Reliable n ε (reader n b q positive ε) ∧
      ∀ reply h,(observe reply (reader n b q positive ε) h).2 ≤ q := by
  constructor
  · intro s truth reply admissible
    cases truth
    · apply scan_reject
      intro g h
      apply decide_eq_false
      have bound := (abs_le.mp (admissible h (group n b positive g))).2
      rw [mean_no,sub_zero] at bound
      exact not_lt_of_ge bound
    · apply scan_accept
      obtain ⟨g,within,j,hit⟩ := group_contains n b q positive room s
      refine ⟨g,List.mem_range.mpr within,?_⟩
      intro h
      apply decide_eq_true
      have signal := group_signal s b positive g j hit
      have separate : 2*ε < 1/(b:ℝ) := (lt_div_iff₀ (by exact_mod_cast positive)).mpr margin
      have bound := (abs_le.mp (admissible h (group n b positive g))).1
      linarith
  · intro reply h
    simpa only [reader,List.length_range] using
      scan_cap (group n b positive) (fun _ a => decide (ε<a)) (List.range q) reply h

/-- This product inequality specifies the exact least worst-case query
budget, including the partially filled final batch. -/
theorem optimal_iff (n b q : ℕ) (positive : 0<b) (ε : ℝ) (nonnegative : 0≤ε)
    (margin : 2*ε*(b:ℝ)<1) (maximal : 1≤2*ε*((b:ℝ)+1)) :
    (∃ T : Reader, Reliable n ε T ∧ ∀ reply h,(observe reply T h).2 ≤ q) ↔
      2^(n+1) ≤ b*q := by
  constructor
  · rintro ⟨T,safe,cost⟩
    have lower := decision_lower n b ε nonnegative maximal T (reliable_correct T safe)
    have cap := cost (fun _ _ => ε) []
    rw [observe_fixed] at cap
    exact lower.trans (Nat.mul_le_mul_left b cap)
  · intro room
    exact ⟨reader n b q positive ε,reader_spec n b q positive ε margin room⟩

/-- Charging only the common admissible NO transcript already gives the
same optimal budget. This version quantifies over fixed response oracles. -/
theorem baseline_budget_iff (n b q : ℕ) (positive : 0<b) (ε : ℝ) (nonnegative : 0≤ε)
    (margin : 2*ε*(b:ℝ)<1) (maximal : 1≤2*ε*((b:ℝ)+1)) :
    (∃ T : Reader, Correct n ε T ∧ T.cost (fun _ => ε) ≤ q) ↔ 2^(n+1) ≤ b*q := by
  constructor
  · rintro ⟨T,ok,cost⟩
    exact (decision_lower n b ε nonnegative maximal T ok).trans (Nat.mul_le_mul_left b cost)
  · intro room
    obtain ⟨T,safe,budget⟩ := (optimal_iff n b q positive ε nonnegative margin maximal).mpr room
    exact ⟨T,reliable_correct T safe,by simpa only [observe_fixed] using budget (fun _ _ => ε) []⟩

theorem eighth_iff (n q : ℕ) :
    (∃ T : Reader, Reliable n (1/8) T ∧ ∀ reply h,(observe reply T h).2 ≤ q) ↔
      2^(n+1) ≤ 3*q :=
  optimal_iff n 3 q (by decide) (1/8) (by norm_num) (by norm_num) (by norm_num)

/-- With exact replies a single uniform mixture over all centers suffices. -/
theorem exact_one (n : ℕ) :
    ∃ T : Reader, Reliable n 0 T ∧ ∀ reply h,(observe reply T h).2 ≤ 1 :=
  ⟨reader n (2^(n+1)) 1 (by positivity) 0,
    reader_spec n (2^(n+1)) 1 (by positivity) 0 (by norm_num) (by simp)⟩

end
end PhysicalPnp.FoldedSAT.Pulse.MixtureProbe
