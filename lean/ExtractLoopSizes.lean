import ExtractRealizes

/-! Construct all sizes by finite expressions. The only exponential
enumeration is over ell-bit vectors, whose count is a rounded polynomial. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


variable {a b : X → ℕ}

theorem Has.q (ha : Has r a) : Has r fun x => Schedule.q (a x) :=
  (ha.add (Has.const 2)).round

theorem Has.width (ha : Has r a) : Has r fun x => widthTag (a x) := by
  have h := (ha.eq (Has.const 3)).choose (Has.const 3) ha.round
  have j := (Has.const 3).max ((((ha.add (Has.const 1)).clog).pow 2).minus (Has.const 1))
  exact (Has.const 1).add (j.mul h)

theorem Has.price (ha : Has r a) (e : ℕ) : Has r fun x => Schedule.price e (a x) :=
  (ha.add (Has.const 2)).pow e

theorem Has.reps (ha : Has r a) (e : ℕ) : Has r fun x => Schedule.reps e (a x) :=
  ((Has.const 64).mul ha.q).mul (ha.price e)

theorem Has.steps (ha : Has r a) (e : ℕ) : Has r fun x => Schedule.steps e (a x) :=
  ((Has.const 4).mul (ha.price e)).mul (ha.price e)

theorem Has.ell (ha : Has r a) (e : ℕ) : Has r fun x => Schedule.ell e (a x) :=
  (((Has.const 4).mul ha.width).mul ((ha.reps e).pow 2)).clog

theorem Has.samples (ha : Has r a) (e : ℕ) : Has r fun x => 2^(Schedule.ell e (a x)) :=
  (((Has.const 4).mul ha.width).mul ((ha.reps e).pow 2)).round

theorem Has.limit (ha : Has r a) (c e : ℕ) : Has r fun x => Schedule.limit c e (a x) :=
  ((ha.add (Has.const c)).add (Has.const (144+79*e))).pow 2

theorem Has.D (ha : Has r a) : Has r fun x => Source.D (a x) :=
  ((Has.const 2).mul ((ha.mul (ha.add (Has.const 1))).add (Has.const 1))).add (Has.const 1)

theorem Has.count (ha : Has r a) (hb : Has r b) : Has r fun x => Source.count (a x) (b x) := by
  have hs := hb.D.mul hb.D
  have hn := ha.add (Has.const 1)
  exact (Has.const 3).add (ha.add ((ha.mul hn).add
    ((hs.mul (hn.mul hb.D)).add (hs.mul ha))))

theorem Has.extent (ha : Has r a) : Has r fun x => Machine.extent (a x) :=
  (ha.add ha.q).add ha.width

theorem Has.entries (ha : Has r a) (hb : Has r b) :
    Has r fun x => 2*a x * (Source.D (b x) * Source.D (b x)) :=
  ((Has.const 2).mul ha).mul (hb.D.mul hb.D)

theorem Has.rowLength (ha : Has r a) (hb : Has r b) :
    Has r fun x => (Layout.rows (a x) (b x)).length := hb.add (ha.mul hb)

theorem Has.historyLength (ha : Has r a) :
    Has r fun x => (Layout.history (a x)).length :=
  have h := (ha.add (Has.const 2)).clog
  (h.add h).add (ha.rowLength (ha.q.minus (Has.const 1)))

theorem Has.drawLength (ha : Has r a) (e : ℕ) :
    Has r fun x =>
      (Layout.draws (Schedule.ell e (a x)) (widthTag (a x)) (Schedule.steps e (a x))).length :=
  ((ha.ell e).rowLength ha.width).add
    ((ha.width.mul (ha.samples e)).mul
      ((Has.const 1).add ((ha.steps e).add (Has.const 1))))

theorem Has.randLength (ha : Has r a) (c e : ℕ) :
    Has r fun x => randomLength c e (a x) := by
  have h := ha.count (ha.limit c e)
  exact (h.reps e).mul (h.historyLength.add (h.drawLength e))

theorem Has.boundedPower (ha : Has r a) (hb : Has r b) (h : ∀ x, 2^a x ≤ b x) :
    Has r fun x => 2^a x :=
  (Has.op .limited ha hb).congr fun x => min_eq_left (h x)

/-- If a numerical quantity has a realization from the root size then it
has a polynomial bound independent of the reader and the inputs. -/
theorem poly_of_size {f : ℕ → ℕ} (h : Has (fun n => Env.init (n := n)
    (fun _ _ _ => false) (fun _ => 0)) f) : Poly f := by
  obtain ⟨a,ha⟩ := h
  apply a.polynomial.smaller
  intro n
  rw [← ha n]
  exact a.fits _ _ ⟨le_rfl,fun _ => Nat.zero_le _⟩

theorem random_poly (c e : ℕ) : Poly (randomLength c e) :=
  poly_of_size ((Has.size _).randLength c e)

#print axioms random_poly
end Loop
end
end PublicExtraction
