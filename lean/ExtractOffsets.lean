import ExtractSiteIndex

/-! Read individual addresses of the flat fair tape. In particular each
history width is read in binary, and each affine mask column is available
without enumerating the mask space. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


variable {n m b c o : X → ℕ}

theorem low_sum {a : ℕ} (x : Bits a) :
    value x = ∑ i : Fin a, 2^i.val * (x i).val := by
  have he (k : ℕ) : low x k = ∑ i ∈ range k, 2^i * digit x i := by
    induction k with
    | zero => simp [low]
    | succ k ih => rw [low,ih,sum_range_succ,add_comm]
  unfold value
  rw [he,← Fin.sum_univ_eq_sum_range]
  simp

theorem Has.word (ho : Has r o) {i : ∀ x, Fin (n x)} (hi : Idx r i) :
    Reads r (fun x => (Layout.word (n x)).get (r x).stream (o x) (i x)) :=
  Reads.stream (ho.add hi.val)

theorem Has.index (ho : Has r o) (hn : Has r n)
    (hp : Has r fun x => 2^(n x)) :
    Has r (fun x => ((Layout.index (n x)).get (r x).stream (o x)).val) := by
  change Has r (fun x => value ((Layout.word (n x)).get (r x).stream (o x)))
  simp_rw [low_sum]
  apply hn.sum
  have hh : ∀ y : Σ x, Fin (n x), 2^y.2.val ≤ 2^n y.1 :=
    fun y => Nat.pow_le_pow_right (by decide) y.2.isLt.le
  exact ((Has.arg r n).boundedPower hp.up hh).mul (ho.up.word Idx.arg).val

theorem Has.header (hn : Has r n) (ho : Has r o) :
    Has r (fun x => ((Layout.history (n x)).get (r x).stream (o x)).1.1.val) ∧
    Has r (fun x => ((Layout.history (n x)).get (r x).stream (o x)).1.2.val) := by
  have hl := (hn.add (Has.const 2)).clog
  exact ⟨ho.index hl hn.q,(ho.add hl).index hl hn.q⟩

theorem Has.constantRow (hn : Has r n) (ho : Has r o)
    {i : ∀ x, Fin (Schedule.q (n x)-1)} (hi : Idx r i) :
    Reads r (fun x => ((Layout.history (n x)).get (r x).stream (o x)).2.1 (i x)) := by
  have hl := (hn.add (Has.const 2)).clog
  exact (ho.add (hl.add hl)).word hi

theorem Has.slopeRow (hn : Has r n) (ho : Has r o)
    {i : ∀ x, Fin (Schedule.q (n x)-1)} {j : ∀ x, Fin (n x)} (hi : Idx r i) (hj : Idx r j) :
    Reads r (fun x => ((Layout.history (n x)).get (r x).stream (o x)).2.2 (j x) (i x)) := by
  have hl := (hn.add (Has.const 2)).clog
  have len := hn.q.minus (Has.const 1)
  exact (((ho.add (hl.add hl)).add len).add (len.mul hj.val)).word hi

theorem Has.affine (hn : Has r n) (hm : Has r m) (ho : Has r o) (hc : Has r c)
    {i : ∀ x, Fin (m x)} (hi : Idx r i) :
    Reads r (fun x => eval ((Layout.rows (n x) (m x)).get (r x).stream (o x))
      (PublicExtraction.unpack (n x) (c x)) (i x)) := by
  unfold eval
  refine (ho.word hi).add (hn.sumBit ?_)
  refine (hc.up.unpack (Has.arg r n)).mul ?_
  exact ((ho.add hm).up.add (hm.up.mul (Has.arg _ _))).word hi.up

theorem Has.affine_shift (hn : Has r n) (hm : Has r m) (ho : Has r o) (hc : Has r c)
    {i j : ∀ x, Fin (m x)} (hi : Idx r i) (hj : Idx r j) :
    Reads r (fun x => (eval ((Layout.rows (n x) (m x)).get (r x).stream (o x))
      (PublicExtraction.unpack (n x) (c x)) + delta (j x)) (i x)) := by
  refine (hn.affine hm ho hc hi).add ?_
  exact (hi.eq hj).bit.congr fun _ => by simp [mark,delta]

def maskAt (s : Stream) (N l o c : ℕ) (j : Fin (widthTag N)) : Mask N :=
  eval ((Layout.rows l (widthTag N)).get s (o+(Layout.history N).length))
    (unpack l c) + delta j

def coinBase (N l t o : ℕ) (j : Fin (widthTag N)) (c : ℕ) :=
  (o + (Layout.history N).length + (Layout.rows l (widthTag N)).length) +
    (Layout.privateTape t).length * (c + 2^l*j.val)

theorem Has.maskAt (hn : Has r n) (hm : Has r m) (ho : Has r o) (hc : Has r c)
    {i j : ∀ x, Fin (widthTag (n x))} (hi : Idx r i) (hj : Idx r j) :
    Reads r (fun x => Loop.maskAt (r x).stream (n x) (m x) (o x) (c x) (j x) (i x)) :=
  hm.affine_shift hn.width (ho.add hn.historyLength) hc hi hj

theorem Has.coinBase (hn : Has r n) (hm : Has r m) (hl : Has r fun x => 2^m x)
    (hb : Has r b) (ho : Has r o) (hc : Has r c)
    {j : ∀ x, Fin (widthTag (n x))} (hj : Idx r j) :
    Has r (fun x => Loop.coinBase (n x) (m x) (b x) (o x) (j x) (c x)) :=
  ((ho.add hn.historyLength).add (hm.rowLength hn.width)).add
    (((Has.const 1).add (hb.add (Has.const 1))).mul (hc.add (hl.mul hj.val)))

#print axioms Has.header
#print axioms Has.maskAt
end Loop
end
end PublicExtraction
