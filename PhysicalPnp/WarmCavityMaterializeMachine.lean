import PhysicalPnp.WarmCavityMaterializeInput

/-! A bit-priced list model for the original signed-bond input. Site labels and
the inverse accuracy request are binary words. Scalar message arithmetic is
the executable ripple/shift-and-add code. The setup pass reads the binary
precision and the input length, and computes the required register width.

The price is a conservative allowance per record, control or arithmetic
primitive. It includes label width, data registers and address/counter space.
It measures a binary random-access list model with explicit copies. This
module does not identify the running time of Lean's native compiler with a
particular Turing-machine transition count. -/

namespace PhysicalPnp.WarmCavityMaterialize
namespace Word

def equal : (x y : Word n) → Work Bool
  | .nil,.nil => ⟨true,1⟩
  | .bit a x,.bit b y =>
    let rest := equal x y
    ⟨(a==b) && rest.value,rest.ticks+4⟩

theorem equal_iff (x y : Word n) : (equal x y).value=true ↔ x=y := by
  induction x with
  | nil => cases y; simp [equal]
  | bit a x ih => cases y with | bit b y => simp [equal,ih]

theorem equal_ticks (x y : Word n) : (equal x y).ticks=4*n+1 := by
  induction x with
  | nil => cases y; rfl
  | bit a x ih => cases y with | bit b y => simp only [equal,ih]; omega

instance (j : ℕ) : DecidableEq (Word j) := fun x y =>
  if h : (equal x y).value=true then isTrue ((equal_iff ..).mp h) else isFalse (fun eq => h ((equal_iff ..).mpr eq))

theorem value_injective (n : ℕ) : Function.Injective (@value n) := by
  intro a b h
  induction a with
  | nil => cases b; rfl
  | bit u a ih =>
    cases b with
    | bit v b =>
      simp only [value] at h
      cases u <;> cases v <;> simp only [Bool.toNat_true,Bool.toNat_false] at h <;>
        first | (congr 1; exact ih (by omega)) | omega

def indexEquiv (j : ℕ) : Word j ≃ Fin (2^j) where
  toFun w := ⟨w.value,fits w⟩
  invFun x := ofNat j x.val
  left_inv w := value_injective _ (exact_of_mod _ (ofNat_mod ..) (fits w))
  right_inv x := Fin.ext (exact_of_mod _ (ofNat_mod ..) x.isLt)

instance (j : ℕ) : Fintype (Word j) := Fintype.ofEquiv _ (indexEquiv j).symm

/-- An ordinary bounded vertex number needs only its binary label width. -/
def label (v : Fin n) : Word (n.log2+1) := ofNat _ v.val

theorem label_injective (n : ℕ) : Function.Injective (@label n) := by
  intro v w h
  have exact (u : Fin n) : (label u).value=u.val :=
    exact_of_mod _ (ofNat_mod ..) (u.isLt.trans (Nat.lt_log2_self (n:=n)))
  exact Fin.ext ((exact v).symm.trans ((congrArg Word.value h).trans (exact w)))

/-- Read the most significant one via a single scan; leading zeros are allowed. -/
def exponent : Word k → Work (Bool×ℕ)
  | .nil => ⟨(false,0),1⟩
  | .bit b high =>
    let s := exponent high
    ⟨if s.value.1 then (true,s.value.2+1) else (b,0),s.ticks+5⟩

theorem exponent_value (q : Word k) :
    q.exponent.value = (decide (0<q.value),q.value.log2) := by
  induction q with
  | nil => simp [exponent,value,Nat.log2_zero]
  | bit b q ih =>
    by_cases zero : q.value=0
    · cases b <;> simp [exponent,ih,value,zero,Nat.log2]
    · have h (a : Bool) : (a.toNat+2*q.value).log2=q.value.log2+1 := by
        have hi : 2≤a.toNat+2*q.value := by omega
        have div : (a.toNat+2*q.value)/2=q.value := by cases a <;> simp; omega
        rw [Nat.log2,if_pos hi,div]
      have pre : 0 < q.value := by omega
      have post : 0 < b.toNat+2*q.value := by omega
      simp [exponent,ih,value,pre,post,h]

theorem exponent_ticks (q : Word k) : q.exponent.ticks=5*k+1 := by
  induction q with | nil => rfl | bit b q ih => simp only [exponent,ih]; omega

end Word

def lengthCharge : List A → Work ℕ
  | [] => ⟨0,1⟩
  | _::xs => let h := lengthCharge xs; ⟨h.value+1,h.ticks+3⟩

theorem length_charge (L : List A) : (lengthCharge L).value=L.length ∧ (lengthCharge L).ticks=3*L.length+1 := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a L ih =>
    constructor
    · exact congrArg (·+1) ih.1
    · simp only [lengthCharge,List.length_cons,ih.2]; omega

def five : ℕ → Work ℕ
  | 0 => ⟨1,1⟩
  | k+1 => let r := five k; ⟨5*r.value,r.ticks+4⟩

theorem five_value (d : ℕ) : (five d).value=5^d ∧ (five d).ticks=4*d+1 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    constructor
    · simp only [five,ih.1,pow_succ']
    · simp only [five,ih.2]; omega

def schedule (m : ℕ) (q : Word k) : Work (ℕ×ℕ) :=
  let bits := q.exponent
  let d := 2*(bits.value.2+3)+1
  let p := five d
  ⟨(d,(2*m+12)*p.value+2),bits.ticks+p.ticks+14⟩

theorem schedule_value (m : ℕ) (q : Word k) :
    (schedule m q).value = (WarmCavityMessages.levels q.value,width m (WarmCavityMessages.levels q.value)) := by
  simp [schedule,Word.exponent_value,five_value,width,WarmCavityMessages.levels]

theorem schedule_ticks (m : ℕ) (q : Word k) (pos : 0<q.value) :
    (schedule m q).ticks ≤ 13*k+44 := by
  have hi : q.value.log2 < k := (Nat.log2_lt pos.ne').mpr (Word.fits q)
  simp only [schedule,Word.exponent_ticks,Word.exponent_value,(five_value _).2]
  omega

structure Packet where
  width : ℕ
  words : Word width × Word width

def solve [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) (v : WarmIsingInfluence.Free (pinSet P)) (q : Word Q) :
    Work Packet :=
  let m := lengthCharge L
  let s := schedule m.value q
  let g := compile P L
  let result := fraction s.value.2 s.value.1 (g.value,v)
  ⟨⟨s.value.2,result.value⟩,m.ticks+s.ticks+g.ticks+result.ticks+6⟩

theorem solve_value [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) (v : WarmIsingInfluence.Free (pinSet P))
    (q : Word Q) : (solve P L v q).value =
      ⟨width L.length (WarmCavityMessages.levels q.value),(raw P L v q.value).value⟩ := by
  have s : (schedule (lengthCharge L).value q).value =
      (WarmCavityMessages.levels q.value,width L.length (WarmCavityMessages.levels q.value)) := by
    rw [(length_charge L).1,schedule_value]
  unfold solve
  dsimp only
  rw [s]
  rfl

def visitLimit (m p Q K : ℕ) := 200*(m+5)*(8^7*K^6)+m*(10*p+21)+13*Q+56

theorem solve_ticks [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) (v : WarmIsingInfluence.Free (pinSet P))
    (degree : ∀ u,(GibbsPatterns.neighbors (network L) u).card≤4) (q : Word Q) (pos : 0<q.value) :
    (solve P L v q).ticks ≤ visitLimit L.length P.length Q q.value := by
  have count := raw_ticks P L v degree q.value pos
  have sch := schedule_ticks L.length q pos
  simp only [raw] at count
  have s : (schedule (lengthCharge L).value q).value =
      (WarmCavityMessages.levels q.value,width L.length (WarmCavityMessages.levels q.value)) := by
    rw [(length_charge L).1,schedule_value]
  simp only [solve,s,(length_charge L).1,(length_charge L).2,schedule_value,visitLimit]
  rw [show (schedule (lengthCharge L).value q).value.2 = width L.length (WarmCavityMessages.levels q.value)
    from congrArg Prod.snd s]
  nlinarith only [count,sch]

/-- A record has at most two site labels, two three-bit primitive coefficients
and constant tag data. A width-W primitive may use a quadratic carry-gate
allowance. The extra term permits address/control data and setup counters. -/
def price (J W extra : ℕ) := 64*(J+W+extra+10)^2

theorem price_covers (x y : Word J) (v : Word W) (extra : ℕ) :
    (Word.equal x y).ticks ≤ price J W extra ∧ 2*J+10 ≤ price J W extra ∧
    Word.addCost W ≤ price J W extra ∧ Word.mulCost W v ≤ price J W extra := by
  have h := Word.primitive_budget W v
  have w : 40*(W+1)^2 ≤ price J W extra := by
    unfold price
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by omega) 2)
  rw [Word.equal_ticks]
  have j : (J+10)^2 ≤ price J W extra := by
    unfold price
    exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨(by nlinarith only [j]),(by nlinarith only [j]),h.1.trans w,h.2.trans w⟩

/-- Precharged bit work in the binary list/random-access model. Counter and
address allowance includes original input lengths and the charged visit count.
Writing both output words adds exactly two register widths. -/
def bitWork (J Q m p : ℕ) (r : Work Packet) :=
  r.ticks*price J r.value.width (Q+m+p+r.ticks)+2*r.value.width

def bitBudget (J Q m p K : ℕ) :=
  let W := (2*m+12)*(8^7*K^6)+2
  let T := visitLimit m p Q K
  T*price J W (Q+m+p+T)+2*W

/-- The input labels themselves are explicit binary words. All costs and
widths are polynomials in label width, record and pin count, precision-word
length, and inverse requested error. -/
theorem end_to_end (P : List (Word J×Bool)) (L : List (Bond (Word J))) (v : WarmIsingInfluence.Free (pinSet P))
    (degree : ∀ u,(GibbsPatterns.neighbors (network L) u).card≤4) (q : Word Q) (pos : 0<q.value) :
    |interpreted (solve P L v q).value.words - GibbsPatterns.probability
      (WarmIsingInfluence.pinnedEnergy (network L) (pinSet P) (fixed P)) (3/4:ℚ) (fun x => x v=false)| ≤ 1/q.value ∧
    bitWork J Q L.length P.length (solve P L v q) ≤ bitBudget J Q L.length P.length q.value := by
  constructor
  · rw [solve_value]
    exact raw_error P L v degree q.value pos
  · have visits := solve_ticks P L v degree q pos
    have cap : (solve P L v q).value.width ≤ (2*L.length+12)*(8^7*q.value^6)+2 := by
      rw [solve_value]
      exact word_width_polynomial _ _ pos
    apply Nat.add_le_add (Nat.mul_le_mul visits _) (Nat.mul_le_mul_left 2 cap)
    unfold price
    exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2)

end PhysicalPnp.WarmCavityMaterialize
