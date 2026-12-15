import ExtractBus

/-! Metered observations, affine guesses and majority, all computed
from a single flat random tape. None of the guesses uses a tag. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


open Walsh

theorem majority_code {l : ℕ} (v : Bits l → Bit) :
    majority v =
      mark (2^l < 2 * (univ.filter (fun i : Fin (2^l) => v ((digits l).symm i) = 1)).card) := by
  have h : (univ.filter (fun i : Fin (2^l) => v ((digits l).symm i) = 1)).card =
      (univ.filter (fun u => v u = 1)).card := by
    rw [card_filter,card_filter]
    exact Equiv.sum_comp (digits l).symm (fun u => if v u = 1 then (1:ℕ) else 0)
  rw [h,majority]
  simp only [Bits,word_card,Fintype.card_fin]
  unfold mark
  split <;> split <;> first | rfl | omega

theorem loop_majority {l : X → ℕ} {v : ∀ x, Bits (l x) → Bit}
    (h : Has r fun x => 2^l x)
    (hd : Reads (bind r (fun x => 2^l x)) (fun y => v y.1 ((digits _).symm y.2))) :
    Reads r fun x => majority (v x) := by
  have hc := h.bitCount (p := fun x i => v x ((digits _).symm i) = 1)
    (hd.eq (.const _))
  exact (h.lt ((Has.const 2).mul hc)).bit.congr (fun _ => (majority_code _).symm)

variable {K l t o : X → ℕ} {j : ∀ x, Fin (widthTag (count (r x).n (K x)))}

def observations (C : Machine.Code) (b : Env) (K l t o : ℕ) :
    Fin (widthTag (count b.n K)) → Bits l → Bit :=
  let N := count b.n K
  let seed := (Layout.history N).get b.stream o
  let table := (Layout.draws l (widthTag N) t).get b.stream (o+(Layout.history N).length)
  ask (fun h w => C.reader.call (question (active b.matrix K) seed h) w) table

theorem observation_eq (C : Machine.Code) (b : Env) (K l t o : ℕ)
    (j : Fin (widthTag (count b.n K))) (i : Fin (2^l)) :
    observations C b K l t o j ((digits l).symm i) =
      C.reader.call (fun z => question (active b.matrix K)
        ((Layout.history _).get b.stream o) (maskAt b.stream _ l o i.val j) z)
        ((Layout.privateTape t).get b.stream (coinBase _ l t o j i.val)) := by
  let N := count b.n K
  have h (u : Bits l) : observations C b K l t o j u =
      C.reader.call (fun z => question (active b.matrix K)
        ((Layout.history _).get b.stream o)
        (eval ((Layout.rows l (widthTag N)).get b.stream (o+(Layout.history N).length)) u +
          delta j) z)
        ((Layout.privateTape t).get b.stream (coinBase N l t o j (digits l u).val)) := rfl
  rw [h, Equiv.apply_symm_apply,digits_inverse]
  rfl

theorem measured (C : Machine.Code) (hK : Has r K) (hl : Has r l)
    (hL : Has r fun x => 2^l x) (ht : Has r t) (ho : Has r o) (hj : Idx r j)
    {i : ∀ x, Fin (2^l x)} (hi : Idx r i) :
    Reads r fun x => observations C (r x) (K x) (l x) (t x) (o x) (j x)
      ((digits _).symm (i x)) := by
  have hn := (Has.size r).count hK
  have hw := hn.coinBase hl hL ht ho hi.val hj
  exact (timedBit C hK hl ho hi.val hw ht hj).congr (fun _ => (observation_eq ..).symm)

theorem guess_bit {i j : ∀ x, Fin (2^l x)} {a : X → Bit}
    (hl : Has r l) (hi : Idx r i) (hj : Idx r j) (ha : Reads r a) :
    Reads r (fun x => adjust (a x,(digits (l x)).symm (j x)) ((digits (l x)).symm (i x))) := by
  simp_rw [adjust,digits_inverse,inner]
  apply ha.add
  apply hl.sumBit
  exact (hi.val.up.unpack (Has.arg r _)).mul (hj.val.up.unpack (Has.arg r _))

set_option maxRecDepth 2048 in
theorem decode_bit (C : Machine.Code) (hK : Has r K) (hl : Has r l)
    (hL : Has r fun x => 2^l x) (ht : Has r t) (ho : Has r o) (hj : Idx r j)
    {i : ∀ x, Fin (2^l x)} {a : X → Bit} (hi : Idx r i) (ha : Reads r a) :
    Reads r fun x => decode (observations C (r x) (K x) (l x) (t x) (o x))
      (a x,(digits _).symm (i x)) (j x) := by
  unfold decode
  apply loop_majority hL
  exact (measured C hK.up hl.up hL.up ht.up ho.up hj.up Idx.arg).add
    (guess_bit hl.up Idx.arg hi.up ha.up)

#print axioms measured
#print axioms decode_bit

abbrev Choices (l K : ℕ) := 2 * 2^l * (D K * D K)

def trialWord (C : Machine.Code) (e : ℕ) (b : Env) (K : ℕ)
    (i : Fin (reps e (count b.n K))) (j : Fin (Choices (ell e (count b.n K)) K)) :
    Bits b.n :=
  (solver C.reader b.matrix K e).candidate (((Layout.all e _).get b.stream 0) i)
    ((menuCode _ _).symm j)

def drawAt (e N : ℕ) (i : Fin (reps e N)) :=
  0 + ((Layout.history N).length +
    (Layout.draws (ell e N) (widthTag N) (steps e N)).length)*i.val

theorem trialWord_eq (C : Machine.Code) (e : ℕ) (b : Env) (K : ℕ)
    (i : Fin (reps e (count b.n K))) (j : Fin (Choices (ell e (count b.n K)) K))
    (s : Fin b.n) :
    trialWord C e b K i j s = decode
      (observations C b K (ell e (count b.n K)) (steps e (count b.n K))
        (drawAt e _ i))
      (j.divNat.divNat, (digits _).symm j.divNat.modNat)
      (location b.n K (j.modNat.divNat,j.modNat.modNat) (some s)) := rfl

theorem Idx.div {a b : X → ℕ} {u : ∀ x, Fin (a x * b x)}
    (hu : Idx r u) (hb : Has r b) :
    Idx (n := a) r fun x => (u x).divNat := hu.val.div hb

theorem Idx.mod {a b : X → ℕ} {u : ∀ x, Fin (a x * b x)}
    (hu : Idx r u) (hb : Has r b) :
    Idx (n := b) r fun x => (u x).modNat := hu.val.mod hb

set_option maxRecDepth 4096 in
theorem trial_bit (C : Machine.Code) (e : ℕ) (hK : Has r K)
    {a : ∀ x, Fin (reps e (count (r x).n (K x)))}
    {b : ∀ x, Fin (Choices (ell e (count (r x).n (K x))) (K x))}
    {s : ∀ x, Fin (r x).n}
    (ha : Idx r a) (hb : Idx r b) (hs : Idx r s) :
    Reads r fun x => trialWord C e (r x) (K x) (a x) (b x) (s x) := by
  have hn := (Has.size r).count hK
  have hd := hK.D.mul hK.D
  have hq := hn.samples e
  have ho := (Has.const 0).add ((hn.historyLength.add (hn.drawLength e)).mul ha.val)
  have hw := hb.mod hd
  have hu := hb.div hd
  have hh := Num.location (Has.size r) hK
    (d := fun x => ((b x).modNat.divNat,(b x).modNat.modNat))
    ⟨hw.div hK.D,hw.mod hK.D⟩ hs
  simp_rw [trialWord_eq]
  exact decode_bit C hK (hn.ell e) hq (hn.steps e) ho hh (hu.mod hq) (hu.div hq).val

theorem trial_accept (C : Machine.Code) (e : ℕ) (hK : Has r K)
    {a : ∀ x, Fin (reps e (count (r x).n (K x)))}
    {b : ∀ x, Fin (Choices (ell e (count (r x).n (K x))) (K x))}
    (ha : Idx r a) (hb : Idx r b) :
    Knows r fun x => verify (r x).matrix (trialWord C e (r x) (K x) (a x) (b x)) = true := by
  simp only [verify,decide_eq_true_eq]
  apply (Has.size r).all
  apply (Has.size _).ex
  exact Has.input _ _ (Idx.arg.up).val Idx.arg.val
    (trial_bit C e hK.up.up ha.up.up hb.up.up Idx.arg)

#print axioms trial_accept

end Loop
end
end PublicExtraction
