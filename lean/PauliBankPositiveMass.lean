import PackedTriangleComparison
import PauliBankCutoffTransfer

namespace PauliBank

namespace Row

theorem zero_pos (n : Nat) : positive (zero n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [zero,positive] using ih

theorem add_pos {n : Nat} (p q : Row n) (hp : positive p=true) (hq : positive q=true) :
    positive (add p q)=true := by
  induction p with
  | base a => cases q with | base b =>
    simpa [add,positive] using add_nonneg (by simpa [positive] using hp : 0≤a)
      (by simpa [positive] using hq : 0≤b)
  | next a p ih => cases q with | next b q =>
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp hq
    simpa only [add,positive,Bool.and_eq_true,decide_eq_true_eq]
      using And.intro (add_nonneg hp.1 hq.1) (ih q hp.2 hq.2)

theorem scale_pos {n : Nat} (a : Int) (ha : 0≤a) (p : Row n) (hp : positive p=true) :
    positive (scale a p)=true := by
  induction p with
  | base d => simpa [scale,positive] using mul_nonneg ha (by simpa [positive] using hp : 0≤d)
  | next d p ih =>
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp
    simpa only [scale,positive,Bool.and_eq_true,decide_eq_true_eq]
      using And.intro (mul_nonneg ha hp.1) (ih hp.2)

theorem timesZ_pos {n : Nat} (p : Row n) (hp : positive p=true) :
    positive (timesZ p)=true := by
  induction p with
  | base a => simpa [positive,timesZ] using hp
  | next a p ih => simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp
                   simpa [timesZ,positive,hp.1] using ih hp.2

end Row

namespace Triangle

theorem zero_pos (n : Nat) : positive (zero n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zero,positive,Row.zero_pos,ih]

theorem add_pos {n : Nat} (p q : Triangle n) (hp : positive p=true) (hq : positive q=true) :
    positive (add p q)=true := by
  induction p with
  | base a => cases q with | base b =>
    simpa [add,positive] using add_nonneg (by simpa [positive] using hp : 0≤a)
      (by simpa [positive] using hq : 0≤b)
  | next r p ih => cases q with | next s q =>
    simp only [positive,Bool.and_eq_true] at hp hq
    simpa only [add,positive,Bool.and_eq_true]
      using And.intro (Row.add_pos r s hp.1 hq.1) (ih q hp.2 hq.2)

theorem scale_pos {n : Nat} (a : Int) (ha : 0≤a) (p : Triangle n) (hp : positive p=true) :
    positive (scale a p)=true := by
  induction p with
  | base d => simpa [scale,positive] using mul_nonneg ha (by simpa [positive] using hp : 0≤d)
  | next r p ih =>
    simp only [positive,Bool.and_eq_true] at hp
    simpa only [scale,positive,Bool.and_eq_true] using And.intro (Row.scale_pos a ha r hp.1) (ih hp.2)

theorem shifts_pos {n : Nat} (p : Triangle n) (hp : positive p=true) :
    positive (timesX p)=true ∧ positive (timesY p)=true ∧ positive (timesZ p)=true := by
  induction p with
  | base a => simpa [positive,timesX,timesY,timesZ,Row.positive,Row.zero_pos] using hp
  | next r p ih =>
    simp only [positive,Bool.and_eq_true] at hp
    obtain ⟨_,hy,hz⟩ := ih hp.2
    simp [timesX,timesY,timesZ,positive,Row.positive,Row.zero_pos,Row.timesZ_pos _ hp.1,hp,hy,hz]

end Triangle

def Linear.isPositive (l : Linear) := 0≤l.x ∧ 0≤l.y ∧ 0≤l.z

instance (l : Linear) : Decidable l.isPositive :=
  inferInstanceAs (Decidable (0≤l.x ∧ 0≤l.y ∧ 0≤l.z))

theorem Linear.power_pos (l : Linear) (hl : l.isPositive) {d : Nat} (p : Triangle d)
    (hp : p.positive=true) (n : Nat) : (l.power p n).positive=true := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨hx,hy,hz⟩ := Triangle.shifts_pos _ ih
    exact Triangle.add_pos _ _ (Triangle.scale_pos _ hl.1 _ hx) (Triangle.add_pos _ _
      (Triangle.scale_pos _ hl.2.1 _ hy) (Triangle.scale_pos _ hl.2.2 _ hz))

theorem sum_pos {n k : Nat} (f : Fin k → Triangle n) (hf : ∀ i, (f i).positive=true) :
    (triangleSum f).positive=true := by
  have helper (ps : List (Triangle n)) (h : ∀ p∈ps, p.positive=true) :
      (ps.foldr Triangle.add (Triangle.zero n)).positive=true := by
    induction ps with
    | nil => exact Triangle.zero_pos n
    | cons p ps ih => exact Triangle.add_pos _ _ (h p (by simp)) (ih (by aesop))
  apply helper
  simpa using hf

theorem weighted_pos {d : Nat} (h m : Linear) (hh : h.isPositive) (hm : m.isPositive)
    (i : Bin) (p : Triangle d) (hp : p.positive=true) : (weightedTerm h m i p).positive=true := by
  have recast {d e : Nat} (h : d=e) (p : Triangle d) : (h ▸ p : Triangle e).positive = p.positive := by
    cases h; rfl
  unfold weightedTerm
  rw [recast]
  exact Triangle.scale_pos _ (by exact_mod_cast (Nat.zero_le _)) _
    (m.power_pos hm _ (h.power_pos hh _ hp _) _)

theorem cost_pos (h m h' m' : Linear) (hp : h.isPositive) (mp : m.isPositive)
    (hp' : h'.isPositive) (mp' : m'.isPositive) : (costTriangle h m h' m').positive=true := by
  apply sum_pos
  intro i
  apply weighted_pos _ _ hp mp
  apply sum_pos
  intro j
  exact Triangle.scale_pos _ (by exact_mod_cast (Nat.zero_le _)) _
    (weighted_pos _ _ hp' mp' _ _ rfl)

def leftMass : Triangle 30 := Triangle.scale (240*originNum) (common.power (.base 1) 30)
def rightMass (t : Int) : Triangle 30 :=
  let mass28 := common.power (.base 1) 28
  let square := Triangle.add (large.apply (large.apply mass28)) (small.apply (small.apply mass28))
  Triangle.add (Triangle.add (atSigns 1 t) (atSigns (-1) (-t))) (Triangle.scale (120*slopeNum) square)

theorem left_pos : leftMass.positive=true :=
  Triangle.scale_pos _ (by decide) _ (common.power_pos (by decide +revert) _ rfl 30)

theorem right_pos (t : Int) (ht : t=1 ∨ t= -1) : (rightMass t).positive=true := by
  have cost (s a : Int) (hs : s=1 ∨ s= -1) (ha : a=1 ∨ a= -1) : (atSigns s a).positive=true := by
    rcases hs with rfl|rfl <;> rcases ha with rfl|rfl <;> apply cost_pos <;> decide +revert
  have applyPos (l : Linear) (hl : l.isPositive) {d : Nat} (p : Triangle d) (hp : p.positive=true) :
      (l.apply p).positive=true := l.power_pos hl p hp 1
  have hm := common.power_pos (by decide +revert) (.base 1) (by rfl) 28
  have big := applyPos large (by decide +revert) _ (applyPos large (by decide +revert) _ hm)
  have little := applyPos small (by decide +revert) _ (applyPos small (by decide +revert) _ hm)
  exact Triangle.add_pos _ _ (Triangle.add_pos _ _ (cost 1 t (Or.inl rfl) ht)
    (cost (-1) (-t) (Or.inr rfl) (by rcases ht with rfl|rfl <;> decide)))
    (Triangle.scale_pos _ (by decide) _ (Triangle.add_pos _ _ big little))

end PauliBank
