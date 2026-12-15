import ExtractPins

/-! Two public trial lists and one compact source vector. Preparation
of the deterministic body from this input belongs to the reader. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


namespace Print

def width (n : ℕ) := n + 8*n.choose 3 + answer n + 1

/-- One unary size header. One ordered activation bit per signed triple.
The two pin lists include the two different answer bits. -/
def data (P : Query) : Machine.Bus := fun d i j k =>
  if j=0 ∧ k=0 then
    if d.val=0 then mark (i<P.N)
    else if d.val=1 then activation P.formula i
    else if d.val=2 then trial P 0 i
    else if d.val=3 then trial P 1 i
    else 0
  else 0

def serial (P : Query) : Machine.Bus := Machine.restrict (width P.N) (data P)

theorem serial_source {N} (F : Form (Fin N)) (s : History N) (h : Mask N) (z : Bit)
    (i j k : Fin N) (a b c : Bit) (hi : i<j) (hj : j<k) :
    serial (question F s h z) 1 (place N i.val j.val k.val a b c) 0 0 = 1 ↔
      F i j k a b c := by
  have hw := fits hi hj k.isLt a b c
  have h₁ : place N i.val j.val k.val a b c < width N := by unfold width; omega
  have h₂ : 0 < width N := by unfold width; omega
  rw [serial,Machine.restrict,if_pos ⟨h₁,h₂,h₂⟩]
  exact at_address F hi hj _ _ _

theorem serial_trials (P : Query) (i : ℕ) (hi : i ≤ answer P.N) :
    serial P 2 i 0 0 = trial P 0 i ∧ serial P 3 i 0 0 = trial P 1 i := by
  have h : i < width P.N ∧ 0 < width P.N ∧ 0 < width P.N := by unfold width; omega
  simp only [serial,Machine.restrict,h,if_true]
  exact ⟨rfl,rfl⟩

end Print

variable {n K l o c y i j k : X → ℕ}

theorem Has.w (hn : Has r n) : Has r fun x => Print.w (n x) :=
  (hn.add (Has.const 2)).clog

theorem Has.maskBase (hn : Has r n) : Has r fun x => Print.maskBase (n x) :=
  ((Has.const 2).mul hn.w).add ((hn.q.minus (Has.const 1)).mul (hn.add (Has.const 1)))

theorem Has.lastPin (hn : Has r n) : Has r fun x => Print.lastPin (n x) :=
  hn.maskBase.add hn.width

theorem Has.answer (hn : Has r n) : Has r fun x => Print.answer (n x) :=
  hn.lastPin.add (Has.const 1)

theorem Has.printWidth (hn : Has r n) : Has r fun x => Print.width (n x) :=
  ((hn.add ((Has.const 8).mul hn.three)).add hn.answer).add (Has.const 1)

variable {p : ∀ x, Fin (widthTag (count (r x).n (K x)))}

theorem ReadLine (hK : Has r K) (hl : Has r l) (ho : Has r o) (hc : Has r c)
    (hy : Has r y) (hp : Idx r p) (hi : Has r i) :
    Reads r fun x => Print.line (request (r x) (K x) (l x) (o x) (c x) (y x) (p x))
      (i x) := by
  have hn := (Has.size r).count hK
  have h₂ := (Has.const 2).mul hn.w
  have h₀ : Has r (fun _ => 0) := Has.const 0
  have hR := (hi.minus h₂).div (hn.add (Has.const 1))
  have hC := (hi.minus h₂).mod (hn.add (Has.const 1))
  have h := hn.header ho
  unfold Print.line
  apply Reads.choose (hi.lt hn.w) (h.1.testBit hi).bit
  apply Reads.choose (hi.lt h₂) (h.2.testBit (hi.minus hn.w)).bit
  apply Reads.choose (hi.lt hn.maskBase)
  · apply Reads.choose (hC.eq h₀)
    · exact publicData (d := fun _ => 11) hK hl ho hc hy hp (Has.const _) hR h₀ h₀
    · exact publicData (d := fun _ => 12) hK hl ho hc hy hp (Has.const _) hR
        (hC.minus (Has.const 1)) h₀
  apply Reads.choose (hi.lt hn.lastPin)
  · exact publicData (d := fun _ => 13) hK hl ho hc hy hp (Has.const _)
      (hi.minus hn.maskBase) h₀ h₀
  exact Reads.choose (hi.eq hn.lastPin) (Reads.stream hy) (Reads.const 0)

theorem ReadPrint {d : X → Fin 15} (hK : Has r K) (hl : Has r l) (ho : Has r o)
    (hc : Has r c) (hy : Has r y) (hp : Idx r p) (hd : Has r fun x => (d x).val)
    (hi : Has r i) (hj : Has r j) (hk : Has r k) :
    Reads r fun x => Print.data (request (r x) (K x) (l x) (o x) (c x) (y x) (p x))
      (d x) (i x) (j x) (k x) := by
  have hn := (Has.size r).count hK
  have ha := ReadLine hK hl ho hc hy hp hi
  have hz : Has r (fun _ => 0) := Has.const 0
  unfold Print.data
  apply Reads.choose ((hj.eq hz).and (hk.eq hz)) _ (Reads.const 0)
  apply Reads.choose (hd.eq hz) (hi.lt hn).bit
  apply Reads.choose (hd.eq (Has.const 1)) (activation_read hK hi)
  apply Reads.choose (hd.eq (Has.const 2)) (Reads.choose (hi.eq hn.answer) (Reads.const 0) ha)
  exact Reads.choose (hd.eq (Has.const 3)) (Reads.choose (hi.eq hn.answer) (Reads.const 1) ha)
    (Reads.const 0)

#print axioms ReadPrint

namespace Print

def reader (C : Machine.Code) : Reader Query where
  run p t w := C.out (serial p) (Layout.extend w) t
  stable := by
    intro p t u h w b done
    refine C.sticky (serial p) (Layout.extend w) h ?_
    unfold Machine.Code.out at done ⊢
    rw [← C.prefix_eq (serial p) (Layout.extend (cut h w)) (Layout.extend w) t (by
      intro i hi
      simp [Layout.extend,hi,lt_of_lt_of_le hi h,cut])]
    exact done


theorem invoke (C : Machine.Code) (p : X → Query) {t : X → ℕ}
    (v : ∀ x, Bits (t x)) (f : X → Bit)
    (hp : Has r fun x => width (p x).N) (ht : Has r t)
    (bus : Reads (ports r) fun u => data (p u.1) u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
    (tape : Reads (bind r t) fun y => v y.1 y.2)
    (hf : Reads r f) :
    Reads r fun x => ((reader C).run (p x) (t x) (v x)).getD (f x) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := ht
  obtain ⟨D,hD⟩ := bus
  obtain ⟨L,hL⟩ := tape
  obtain ⟨F,hF⟩ := hf
  refine ⟨.invoke C A B D L F,?_⟩
  intro x
  have hm : (fun d : Fin 15 => fun i j k : ℕ =>
      (D.eval ((r x).cell d.val i j k) : Bit)) = data (p x) := by
    funext d i j k
    have he := hD (x,d,i,j,k)
    exact (congrArg (fun m : ℕ => (m:Bit)) he).trans (ZMod.natCast_zmod_val _)
  have hr : (fun i : Fin (t x) => (L.eval ((r x).push i.val) : Bit)) = v x := by
    funext i
    have he := hL ⟨x,i⟩
    exact (congrArg (fun m : ℕ => (m:Bit)) he).trans (ZMod.natCast_zmod_val _)
  rw [Expr.eval,hB]
  simp only [hA,hF,invokeAt,hm,hr,ZMod.natCast_zmod_val]
  rfl

theorem timedBit (C : Machine.Code) {K l o c w t : X → ℕ}
    {p : ∀ x, Fin (widthTag (count (r x).n (K x)))}
    (hK : Has r K) (hl : Has r l) (ho : Has r o) (hc : Has r c) (hw : Has r w)
    (ht : Has r t) (hp : Idx r p) :
    Reads r fun x => (reader C).call
      (fun z => question (active (r x).matrix (K x))
        ((Layout.history _).get (r x).stream (o x))
        (maskAt (r x).stream _ (l x) (o x) (c x) (p x)) z)
      ((Layout.privateTape (t x)).get (r x).stream (w x)) := by
  have hk := (Has.size r).count hK
  have hh := ((hw.add (Has.const 1)).add ht)
  apply Reads.add _ (Reads.stream hw)
  refine invoke C (fun x => request (r x) (K x) (l x) (o x) (c x) (w x) (p x)) _ _
    hk.printWidth ht ?_ ?_ (Reads.stream hh)
  · exact ReadPrint hK.port hl.port ho.port hc.port hw.port hp.port
      (Has.channel _) (Has.row _) (Has.column _) (Has.page _)
  · exact ((hw.add (Has.const 1)).up.word Idx.arg)


def caller (C : Machine.Code) : Capped where
  reader := reader C
  answer hK hl ho hc hw ht hp := timedBit C hK hl ho hc hw ht hp

end Print

#print axioms Print.serial_source
#print axioms Print.serial_trials
#print axioms Print.caller

namespace Print

theorem serial_size (P : Query) (i : ℕ) :
    serial P 0 i 0 0 = 1 ↔ i < P.N := by
  unfold serial Machine.restrict
  split
  · change mark (i<P.N) = 1 ↔ _
    exact mark_iff _
  · have hx : ¬ i<P.N := by unfold width at *; omega
    simp [hx]

theorem no_alias {N : ℕ} {F G : Form (Fin N)} {u v : Draw N}
    (hF : Ordered F) (hG : Ordered G)
    (h : serial (question F u.1 u.2.1 u.2.2) = serial (question G v.1 v.2.1 v.2.2)) :
    F = G ∧ u = v := by
  let P := question F u.1 u.2.1 u.2.2
  let Q := question G v.1 v.2.1 v.2.2
  have same : F = G := by
    funext i j k a b c
    apply propext
    by_cases hi : i<j ∧ j<k
    · rw [← serial_source F u.1 u.2.1 u.2.2 i j k a b c hi.1 hi.2,h]
      exact serial_source _ _ _ _ _ _ _ _ _ _ hi.1 hi.2
    exact iff_of_false (mt (hF _ _ _ _ _ _) hi) (mt (hG _ _ _ _ _ _) hi)
  refine ⟨same,?_⟩
  apply pin_inj F
  funext i
  have h₁ : line P i.val = line Q i.val := by
    rw [← trial_pin P 0 i.isLt, ← trial_pin Q 0 i.isLt,
      ← (serial_trials P _ i.isLt.le).1,← (serial_trials Q _ i.isLt.le).1]
    exact congrFun (congrFun (congrFun (congrFun h 2) i.val) 0) 0
  change pins F u i = pins G v i at h₁
  rw [same] at h₁ ⊢
  exact h₁

end Print
#print axioms Print.no_alias

end Loop
end
end PublicExtraction
