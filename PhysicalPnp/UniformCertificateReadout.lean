import PhysicalPnp.UniformBoundaryReadout

/-! Project the equilibrium readout onto the certificate's presence and data tracks.
Checking that record and rerunning the raw verifier needs no sampled tableau. -/

namespace PhysicalPnp.UniformCertificateReadout

open UniformBoundaryReadout (Bits)
open IsingCertificatePins (Vars Track record coordinate)
open IsingPinnedFeasibility (read)
open Thermal (Certificate AcceptingCertificates)
open HistoryCNF (numbering siteCount present dataBit cell)

abbrev Tracks (w : ℕ) := Track w → Bool
abbrev Grid (V : Machine) (t : ℕ) := LocalCNF.Grid (siteCount V) (t+t+1)

def tracks (V : Machine) (w t : ℕ) (a : Bits (Vars V w t)) (i : Track w) := a (coordinate V w t i)

private def combine (V : Machine) (w t : ℕ) (p : Tracks w × (Grid V t → Bool)) (i : Fin (Vars V w t)) : Bool :=
  match (numbering (siteCount V) w (t+t+1)).symm i with
  | .inl j => p.1 (false,j)
  | .inr (.inl j) => p.1 (true,j)
  | .inr (.inr g) => p.2 g

def assignmentEquiv (V : Machine) (w t : ℕ) : Bits (Vars V w t) ≃ Tracks w × (Grid V t → Bool) where
  toFun a := (tracks V w t a,fun g => a (numbering (siteCount V) w (t+t+1) (cell g)))
  invFun := combine V w t
  left_inv a := by
    funext i
    obtain ⟨q,rfl⟩ := (numbering (siteCount V) w (t+t+1)).surjective i
    rcases q with j|j|g <;> simp [combine,tracks,coordinate,present,dataBit,cell]
  right_inv := by
    rintro ⟨bits,grid⟩
    apply Prod.ext
    · funext p
      obtain ⟨b,i⟩ := p
      cases b <;> simp [tracks,coordinate,combine,present,dataBit]
    · funext g
      simp [combine,cell]

noncomputable def trackProbability (V : Machine) (x : Word) (w t : ℕ) (event : Tracks w → Prop) : ℝ := by
  classical
  exact GibbsPatterns.probability (IsingTwoTrackVerifier.energy (ParsimoniousCNF.verifierCNF V x w t)) (1:ℝ)
    (fun s => event (tracks V w t (read (ParsimoniousCNF.verifierCNF V x w t) s)))

theorem track_probability (V : Machine) (x : Word) (w t : ℕ) (event : Tracks w → Prop) [DecidablePred event] :
    trackProbability V x w t event = (Fintype.card {q : Tracks w // event q}:ℝ)/(2:ℝ)^(2*w) := by
  rw [trackProbability,UniformBoundaryReadout.uniform_event _ (fun a => event (tracks V w t a))]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,IsingCertificatePins.track_count,Nat.cast_pow,Nat.cast_ofNat] using
    UniformBoundaryReadout.projection_ratio (tracks V w t) (assignmentEquiv V w t) (fun _ => rfl) event

/-- Arbitrary flags produce a valid bounded candidate. Canonical flags are true exactly on its prefix. -/
def length (q : Tracks w) : Fin (w+1) :=
  let active := Finset.univ.filter (fun i => q (false,i)=true)
  ⟨active.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ active)⟩

private def assemble (len : Fin (w+1)) (q : Tracks w) : Certificate w :=
  ⟨len,fun i => q (true,Fin.castLE (Nat.le_of_lt_succ len.isLt) i)⟩

def candidate (q : Tracks w) : Certificate w := assemble (length q) q

theorem length_record (c : Certificate w) : length (record c)=c.1 := by
  apply Fin.ext
  change (Finset.univ.filter (fun i => record c (false,i)=true)).card = c.1.val
  simp only [record,Bool.false_eq_true,if_false,decide_eq_true_eq]
  rw [← Fintype.card_subtype]
  let e : {i : Fin w // i.val < c.1.val} ≃ Fin c.1.val :=
    ⟨fun i => ⟨i.val.val,i.property⟩,fun j => ⟨⟨j.val,by have := j.isLt; have := c.1.isLt; omega⟩, j.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr e

theorem candidate_record (c : Certificate w) : candidate (record c)=c := by
  rw [candidate,length_record]
  rcases c with ⟨len,data⟩
  unfold assemble
  congr 1
  funext j
  simp [record,j.isLt]

def rerun (V : Machine) (x : Word) (t : ℕ) (q : Tracks w) : Bool :=
  decide ((V.run (V.initial x (Thermal.word (candidate q))) t).control = .halt true)

theorem rerun_sound (V : Machine) (x : Word) (t : ℕ) (q : Tracks w) (yes : rerun V x t q=true) :
    Thermal.Accepts V x w t :=
  ⟨Thermal.word (candidate q),Thermal.word_bound _,of_decide_eq_true yes⟩

def canonicalCheck (V : Machine) (x : Word) (t : ℕ) (q : Tracks w) : Bool :=
  decide (record (candidate q)=q) && rerun V x t q

theorem check_spec (V : Machine) (x : Word) (t : ℕ) (q : Tracks w) :
    canonicalCheck V x t q=true ↔ record (candidate q)=q ∧
      (V.run (V.initial x (Thermal.word (candidate q))) t).control = .halt true := by simp [canonicalCheck,rerun]

def acceptingEquiv (V : Machine) (x : Word) (w t : ℕ) :
    {q : Tracks w // canonicalCheck V x t q=true} ≃ AcceptingCertificates V x w t where
  toFun q := ⟨candidate q.val,((check_spec V x t q.val).mp q.property).2⟩
  invFun c := ⟨record c.val, (check_spec _ _ _ _).mpr (by rw [candidate_record]; exact ⟨rfl,c.property⟩)⟩
  left_inv q := Subtype.ext (((check_spec V x t _).mp q.property).1)
  right_inv c := Subtype.ext (candidate_record c.val)

theorem certificate_rate (V : Machine) (x : Word) (w t : ℕ) :
    trackProbability V x w t (fun q => canonicalCheck V x t q=true) =
      (Fintype.card (AcceptingCertificates V x w t):ℝ)/(2:ℝ)^(2*w) := by
  rw [track_probability,Fintype.card_congr (acceptingEquiv V x w t)]

def historyBits (V : Machine) (t : ℕ) := (t+t+1+1)*((2*(t+t+1)+1)*siteCount V)

/-- Reading the sampled history contributes one fair-bit factor for every auxiliary
coordinate when compared with rerunning the same canonical bounded certificate. -/
theorem auxiliary_factor (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    UniformBoundaryReadout.formulaCheck (ParsimoniousCNF.verifierCNF V x w t) =
      trackProbability V x w t (fun q => canonicalCheck V x t q=true)/(2:ℝ)^historyBits V t := by
  have size : Vars V w t = 2*w+historyBits V t := by
    simp only [Vars,HistoryCNF.variableCount,historyBits]
    omega
  rw [UniformBoundaryReadout.verifier_rate V x w t total,certificate_rate,size,pow_add,div_div]

theorem control_canonical (b : Bool) (k : ℕ) :
    trackProbability FirstSymbolControl.verifier (FirstSymbolControl.input b k) (k+1) 1
      (fun q => canonicalCheck FirstSymbolControl.verifier (FirstSymbolControl.input b k) 1 q=true) =
      if b then ((2^(k+1+1)-1:ℕ):ℝ)/(2:ℝ)^(2*(k+1)) else 0 := by
  rw [certificate_rate,FirstSymbolControl.certificate_count]
  cases b <;> simp [FirstSymbolControl.language,FirstSymbolControl.input]

theorem control_candidate (b : Bool) (k : ℕ) (q : Tracks w) :
    rerun FirstSymbolControl.verifier (FirstSymbolControl.input b k) 1 q = b := by
  simp only [rerun,FirstSymbolControl.one_step,FirstSymbolControl.language,FirstSymbolControl.input]
  cases b <;> rfl

/-- For this one-transition control every legal candidate suffices on the true
input. Rerunning such a candidate accepts every sample on true and none on false. -/
theorem control_rerun (b : Bool) (k : ℕ) :
    trackProbability FirstSymbolControl.verifier (FirstSymbolControl.input b k) (k+1) 1
      (fun q => rerun FirstSymbolControl.verifier (FirstSymbolControl.input b k) 1 q=true) =
      if b then 1 else 0 := by
  rw [track_probability]
  cases b <;> simp [control_candidate,Fintype.card_subtype,Tracks,IsingCertificatePins.track_count]

end PhysicalPnp.UniformCertificateReadout
