import ExtractFetch

/-! Only the cells actually requested on a running path must answer.
A prefix of length t sees no address at distance t or greater. -/
namespace PublicExtraction
open Loop
namespace Machine.Fetch
noncomputable section

variable (C : Code)

theorem truncate (p : Bus) (s : Stream) (t : ℕ) {b : ℕ} (ht : t ≤ b) :
    C.exec (restrict b p) s t = C.exec p s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Code.exec,Code.exec,ih (by omega)]
    obtain ⟨_,_,hi,hj,hk⟩ := C.storage p s t
    have h : (C.exec p s t).i < b ∧ (C.exec p s t).j < b ∧ (C.exec p s t).k < b := by
      omega
    simp only [Code.advance,restrict,h,if_true,true_and]

variable {p q : Panel} {r s : Stream} {t u : ℕ}

def refines (p q : Panel) :=
  ∀ d i j k b, p d i j k = some b → q d i j k = some b

theorem memory (h : refines p q) (x y : Config C.n) (b : Bit)
    (e : next C p x b = some y) : next C q x b = some y := by
  unfold next at *
  cases hc : C.halt x.state with
  | some a => simp_all only
  | none =>
    rw [hc] at e
    cases hn : p (C.port x.state) x.i x.j x.k with
    | none => simp [hn] at e
    | some a => rw [hn] at e; rw [h _ _ _ _ _ hn]; exact e

theorem unchanged (h : refines p q) (hs : ∀ i, i < t → r i = s i)
    (x : Config C.n) (hx : run C p r t = some x) :
    run C q s t = some x := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih =>
    rw [run] at hx ⊢
    cases he : run C p r t with
    | none => rw [he] at hx; contradiction
    | some y =>
      rw [he,Option.some_bind] at hx
      rw [ih (fun i hi => hs i (by omega)) _ he,← hs _ (by omega)]
      exact memory C h _ _ _ hx

theorem stable (h : refines p q) (ht : t ≤ u) (hs : ∀ i, i < t → r i = s i)
    {b : Bit} (hb : result C p r t = some b) :
    result C q s u = some b := by
  unfold result at hb ⊢
  cases he : run C p r t with
  | none => rw [he] at hb; contradiction
  | some x =>
    rw [he] at hb
    change C.halt x.state = some b at hb
    have hz : run C q s u = some x := by
      induction u,ht using Nat.le_induction with
      | base => exact unchanged C h hs x he
      | succ i _ ih => simp [run,ih,next,hb]
    rw [hz]
    exact hb

/-- Agreement is required only before actual nonterminal transitions
of the original reader, including transitions chosen by earlier bits. -/
def reached (v : Bus) (p : Panel) (s : Stream) (t : ℕ) :=
  ∀ i, i < t → let x := C.exec v s i
    C.halt x.state = none →
      p (C.port x.state) x.i x.j x.k = some (v (C.port x.state) x.i x.j x.k)

theorem trace (v : Bus) (h : reached C v p s t) :
    run C p s t = some (C.exec v s t) := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [run,Code.exec,ih (fun j hj => h j (by omega))]
    cases hx : C.halt (C.exec v s i).state with
    | none =>
      have hu := h i (by omega) hx
      simp only [Option.some_bind,next,hx,hu,Code.advance]
    | some b => simp [next,hx,Code.advance]

theorem coincides (v : Bus) (h : reached C v p s t) :
    result C p s t = C.out v s t := by
  rw [result,trace C v h]
  rfl

#print axioms coincides
#print axioms stable
end
end Machine.Fetch
end PublicExtraction
