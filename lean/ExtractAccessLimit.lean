import ExtractPolarity
import ExtractPhysical

/-! Any number of cells, prepared in parallel, still misses the polarity
until the original pin address can be reached. This lower bound charges
the joint waiting time and is compatible with a very fast consumer. -/
namespace PublicExtraction.Loop.Prepared
open Machine Schedule Source Circuit
noncomputable section

variable {n : ℕ} (F : Form (Fin n)) (P C : Code)

theorem simultaneous (s : History n) (h : Mask n) (z : Bit)
    {t : ℕ} (ht : t ≤ Print.lastPin n) :
    panel P (Print.serial (question F s h z)) t =
      panel P (Print.serial (question F s h 0)) t := by
  funext d i j k
  unfold panel Code.out
  apply congrArg P.halt
  apply congrArg Config.state
  apply Print.before
  intro a u v w hu
  simp only [addressed,Print.serial_prefix F s h z 0 a u v w (hu.trans_le ht)]

theorem joint_blind : Print.BlindAt F (reader P C) (Print.lastPin n) := by
  intro s h z w
  simp only [reader,simultaneous F P s h z le_rfl]

variable (V : View) (E : Tag) {c : ℕ} {D B W : ℕ → ℕ}

theorem unavoidable (hd : Delivery P C V E c D B) (hn : 3 ≤ n)
    (hc : c ≤ n) (ho : Ordered F) (hx : (solutions F).Nonempty) :
    (Print.answer n:ℝ) * (1/(D n:ℝ)) ≤ B n := by
  have hm := mass_pos E hn F hx
  have law := recoverLaw P C V E hd n hn hc F ho hx
  exact Print.delay F _ E (joint_blind F P C) (by rw [Print.weight_eq]; exact hm)
    ((Reader.conditional_iff _ _ _ _ hm _ _).mp law)

theorem shared_clock (hp : Effective P V W) (he : Performance C V E c D B)
    (hn : 3 ≤ n) (hc : c ≤ n) (ho : Ordered F) (hx : (solutions F).Nonempty) :
    (Print.answer n:ℝ) * (1/(D n:ℝ)) ≤ (B n:ℝ) + W n := by
  simpa using unavoidable F P C V E (combine P C V E hp he) hn hc ho hx

#print axioms simultaneous
#print axioms unavoidable
#print axioms shared_clock
end
end PublicExtraction.Loop.Prepared
