import PhysicalPnp.NoisyOutput
import PhysicalPnp.WarmReadout
import Mathlib.Data.List.OfFn

/-! How much certificate information can actually reach a sequential verifier
before its deadline? Positions are measured on the repository's binary input tape. -/

namespace PhysicalPnp.WitnessHorizon

def visible (n p : ℕ) := p-(n+1)

private structure Agree (M : Machine) (limit : ℤ) (u v : M.Config) : Prop where
  pos : u.pos = v.pos
  ctrl : u.control = v.control
  tape : ∀ j, j < limit → u.tape j = v.tape j

private theorem step_agree (M : Machine) {limit : ℤ} {u v : M.Config}
    (h : Agree M limit u v) (inside : u.pos < limit) : Agree M limit (M.step u) (M.step v) := by
  have val : u.tape u.pos = v.tape v.pos := (h.tape _ inside).trans (congrArg v.tape h.pos)
  have action : M.action u.control (u.tape u.pos) = M.action v.control (v.tape v.pos) := by
    rw [h.ctrl, val]
  refine ⟨by change u.pos + _ = v.pos + _; rw [action, h.pos],
    by simp only [Machine.step, action], ?_⟩
  intro j hj
  change Function.update u.tape u.pos _ j = Function.update v.tape v.pos _ j
  rw [action, h.pos]
  by_cases hit : j = v.pos
  · subst j; simp
  · simpa only [Function.update_of_ne hit] using h.tape j hj

private theorem run_agree (M : Machine) {u v : M.Config} {limit : ℤ} (h : Agree M limit u v)
    (p : ℕ) (reach : u.pos + (p:ℤ) ≤ limit) : Agree M limit (M.run u p) (M.run v p) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    have earlier := ih (by omega)
    have head := (M.head_range u p).2
    exact step_agree M earlier (by omega)

private theorem layout_take (x w : Word) (p : ℕ) (i : ℤ) (inside : i < p) :
    layout x (w.take (visible x.length p)) i = layout x w i := by
  by_cases neg : i < 0
  · simp [layout, neg]
  · have idx : i.toNat < p := by omega
    simp only [layout, neg, if_false, ← List.append_assoc]
    by_cases left : i.toNat < (x.map Mark.bit ++ [Mark.delimiter]).length
    · rw [List.getElem?_append_left left, List.getElem?_append_left left]
    · have right := Nat.le_of_not_gt left
      have hj : i.toNat - (x.map Mark.bit ++ [Mark.delimiter]).length < visible x.length p := by
        simp only [List.length_append, List.length_map, List.length_singleton, visible] at left ⊢
        omega
      rw [List.getElem?_append_right right, List.getElem?_append_right right]
      simp only [List.getElem?_map, List.getElem?_take_of_lt hj]

/-- A p-step run reads only the first max(0,p−n−1) certificate bits. The bound
accounts for the input, delimiter, and the fact that the final head position is not read yet. -/
theorem truncate_run (V : Machine) (x w : Word) (p : ℕ) :
    (V.run (V.initial x (w.take (visible x.length p))) p).control =
      (V.run (V.initial x w) p).control := by
  exact (run_agree V (u := V.initial x (w.take (visible x.length p))) (v := V.initial x w)
    (limit := (p:ℤ)) ⟨rfl, rfl, fun i hi =>
    congrArg Sum.inl (layout_take x w p i hi)⟩ p (by simp [Machine.initial])).ctrl

theorem trim_certificate_bound (V : Machine) (x : Word) (s p : ℕ) :
    Thermal.Accepts V x s p ↔ Thermal.Accepts V x (min s (visible x.length p)) p := by
  constructor
  · rintro ⟨w, hw, hit⟩
    refine ⟨w.take (visible x.length p), ?_, (truncate_run V x w p).trans hit⟩
    rw [List.length_take]
    exact min_le_min (le_refl _) hw |>.trans_eq (min_comm ..)
  · rintro ⟨w, hw, hit⟩
    exact ⟨w, hw.trans (min_le_left ..), hit⟩

theorem no_certificate_reached (V : Machine) (x : Word) (s p : ℕ) (early : p ≤ x.length+1) :
    Thermal.Accepts V x s p ↔ (V.run (V.initial x []) p).control = .halt true := by
  rw [trim_certificate_bound]
  have eq : min s (visible x.length p) = 0 := by simp [visible, Nat.sub_eq_zero_of_le early]
  rw [eq]
  constructor
  · rintro ⟨w, len, yes⟩
    have : w = [] := by simpa using len
    simpa [this] using yes
  · intro yes
    exact ⟨[], by simp, yes⟩

/-- Total verifiers that finish before the first witness bit can be read give
ordinary deterministic P deciders, preserving their exact machine and clock. -/
theorem early_verification_inP {L : Language} (V : Machine) (s p : Polynomial ℕ)
    (total : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length))
    (correct : ∀ x, L x = true ↔ Thermal.Accepts V x (s.eval x.length) (p.eval x.length))
    (early : ∀ n, p.eval n ≤ n+1) : InP L := by
  refine ⟨V, p, fun x => ?_⟩
  obtain ⟨b, halt⟩ := total x [] (Nat.zero_le _)
  have bit := (correct x).trans (no_certificate_reached V x _ _ (early x.length))
  rw [halt, Control.halt.injEq] at bit
  exact (Bool.eq_iff_iff.mpr bit) ▸ halt

/-- If acceptance is already achieved by a prefix reaching the visibility
limit, every extension of that prefix also accepts at the same deadline. -/
theorem extensions_accept (V : Machine) (x u : Word) (p : ℕ)
    (length : u.length = visible x.length p)
    (hit : (V.run (V.initial x u) p).control = .halt true) (suffix : Word) :
    (V.run (V.initial x (u++suffix)) p).control = .halt true := by
  have eq := truncate_run V x (u++suffix) p
  rw [List.take_left' length] at eq
  exact eq.symm.trans hit

theorem many_extensions (V : Machine) (x u : Word) (s p : ℕ)
    (length : u.length = visible x.length p) (room : u.length ≤ s)
    (hit : (V.run (V.initial x u) p).control = .halt true) :
    2^(s-u.length) ≤ Fintype.card (Thermal.AcceptingCertificates V x s p) := by
  let extend (suffix : Fin (s-u.length) → Bool) : Thermal.AcceptingCertificates V x s p :=
    ⟨Thermal.encodeWord (u ++ List.ofFn suffix) (by simp; omega), by
      rw [Thermal.word_encode]
      exact extensions_accept V x u p length hit _⟩
  have inj : Function.Injective extend := by
    intro a b same
    have words := congrArg (fun c : Thermal.AcceptingCertificates V x s p => Thermal.word c.val) same
    simp only [extend, Thermal.word_encode, List.append_cancel_left_eq] at words
    exact List.ofFn_injective words
  simpa using Fintype.card_le_of_injective extend inj

/-- Ranging only over visible certificate prefixes gives an ensemble for the same
decision with the shorter temperature budget. Its multiplicities can change. -/
theorem visible_sample (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    {z : ℚ} (hz : 0 < z) :
    let r := min s (visible x.length p)
    let t := p+p+1
    z ≤ Thermal.fugacity (NoisyOutput.sampleBits V r t) →
    (Thermal.Accepts V x s p → 3/4 ≤ NoisyOutput.groundProbability V x r t z) ∧
    (¬Thermal.Accepts V x s p → NoisyOutput.groundProbability V x r t z = 0) := by
  dsimp only
  intro cold
  have h := NoisyOutput.sample_success V x _ p
    (fun w hw => total w (hw.trans (min_le_left ..))) hz cold
  simpa only [← trim_certificate_bound V x s p] using h

theorem visible_warm_residue (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let r := min s (visible x.length p)
    let t := p+p+1
    0 < Warm.numerator (@Thermal.cost V x r t) (Verification.terms t) (Warm.modulus r) %
      Warm.modulus r ↔ Thermal.Accepts V x s p :=
  (Warm.residue_decides V x _ p (fun w hw => total w (hw.trans (min_le_left ..)))).trans
    (trim_certificate_bound V x s p).symm

end PhysicalPnp.WitnessHorizon
