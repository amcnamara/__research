import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Matchgate identities in characteristic two. A finite graph is specified by
the sockets at each vertex and an arbitrary pairing of internal sockets.
Contracting an edge sums its absent and present states with its binary weight. -/

namespace PhysicalPnp.FermionParity

abbrev F := ZMod 2
abbrev Bits (α : Type*) := α → Bool
abbrev Signature (α : Type*) := Bits α → F

def flip {α} [DecidableEq α] (x : Bits α) (i : α) : Bits α :=
  fun j => if j=i then !(x j) else x j

def pairing {α} [Fintype α] [DecidableEq α] (f g : Signature α) (x y : Bits α) : F :=
  ∑ i, if x i ≠ y i then f (flip x i) * g (flip y i) else 0

/-- The characteristic-two matchgate identities on all pairs of boundary strings. -/
def Wick {α} [Fintype α] [DecidableEq α] (f : Signature α) := ∀ x y, pairing f f x y = 0

def put {α} (u v : Bool) (x : Bits α) : Bits (Bool ⊕ α) :=
  Sum.elim (fun b => if b then v else u) x

private theorem flip_first {α} [DecidableEq α] (u v : Bool) (x : Bits α) :
    flip (put u v x) (.inl false) = put (!u) v x := by
  funext z
  cases z with
  | inl b => cases b <;> rfl
  | inr _ => rfl

private theorem flip_second {α} [DecidableEq α] (u v : Bool) (x : Bits α) :
    flip (put u v x) (.inl true) = put u (!v) x := by
  funext z
  cases z with
  | inl b => cases b <;> rfl
  | inr _ => rfl

private theorem flip_tail {α} [DecidableEq α] (u v : Bool) (x : Bits α) (i : α) :
    flip (put u v x) (.inr i) = put u v (flip x i) := by
  funext z
  cases z with
  | inl _ => rfl
  | inr _ => simp [flip, put]

def slice {α} (f : Signature (Bool ⊕ α)) (u v : Bool) : Signature α := fun x => f (put u v x)

private theorem pair_slices {α} [Fintype α] [DecidableEq α] (f : Signature (Bool ⊕ α))
    (a b c d : Bool) (x y : Bits α) :
    pairing f f (put a b x) (put c d y) =
      (if a ≠ c then slice f (!a) b x * slice f (!c) d y else 0) +
      (if b ≠ d then slice f a (!b) x * slice f c (!d) y else 0) +
      pairing (slice f a b) (slice f c d) x y := by
  unfold pairing
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [flip_first, flip_second, flip_tail, slice]
  congr 1
  exact add_comm _ _

/-- Either both ends of an internal edge are absent or both are present. -/
def close {α} (w : F) (f : Signature (Bool ⊕ α)) : Signature α :=
  fun x => slice f false false x + w * slice f true true x

private theorem pair_close {α} [Fintype α] [DecidableEq α] (w : F) (f : Signature (Bool ⊕ α))
    (x y : Bits α) :
    pairing (close w f) (close w f) x y =
      pairing (slice f false false) (slice f false false) x y +
      w * (pairing (slice f false false) (slice f true true) x y +
           pairing (slice f true true) (slice f false false) x y) +
      w^2 * pairing (slice f true true) (slice f true true) x y := by
  simp only [pairing, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [h, close]
  ring

theorem close_wick {α} [Fintype α] [DecidableEq α] (w : F) {f : Signature (Bool ⊕ α)}
    (hf : Wick f) : Wick (close w f) := by
  intro x y
  have a := hf (put false false x) (put false false y)
  have b := hf (put true true x) (put true true y)
  have c := hf (put false false x) (put true true y)
  have d := hf (put true true x) (put false false y)
  simp [pair_slices] at a b c d
  have same : pairing (slice f false false) (slice f true true) x y =
      pairing (slice f true true) (slice f false false) x y := by linear_combination c - d
  rw [pair_close, a, b, same, ← two_mul, show (2:F)=0 by decide]
  ring

theorem slice_wick {α} [Fintype α] [DecidableEq α] {f : Signature (Bool ⊕ α)}
    (hf : Wick f) (a b : Bool) : Wick (slice f a b) := by
  intro x y
  simpa [pair_slices] using hf (put a b x) (put a b y)

/-- Insert any one-particle state on two modes. Its coefficients may vanish. -/
def feed {α} (a b : F) (f : Signature (Bool ⊕ α)) : Signature α :=
  fun x => a * slice f false true x + b * slice f true false x

theorem feed_wick {α} [Fintype α] [DecidableEq α] (a b : F) {f : Signature (Bool ⊕ α)}
    (hf : Wick f) : Wick (feed a b f) := by
  intro x y
  let u := slice f false true
  let v := slice f true false
  have h1 := slice_wick hf false true x y
  have h2 := slice_wick hf true false x y
  have h3 := hf (put false true x) (put true false y)
  have h4 := hf (put true false x) (put false true y)
  simp [pair_slices] at h3 h4
  have h : pairing u v x y = pairing v u x y := by
    dsimp [u, v]
    linear_combination h3 - h4
  calc
    _ = a^2 * pairing u u x y + (a*b) * (pairing u v x y + pairing v u x y) +
          b^2 * pairing v v x y := by
      simp only [pairing, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x i = y i <;> simp [hi, feed, u, v]
      ring
    _ = _ := by rw [h1, h2, h, ← two_mul, show (2:F)=0 by decide]; ring

def tensor {α β} (f : Signature α) (g : Signature β) : Signature (α ⊕ β) :=
  fun z => f (z ∘ Sum.inl) * g (z ∘ Sum.inr)

theorem tensor_wick {α β} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {f : Signature α} {g : Signature β} (hf : Wick f) (hg : Wick g) : Wick (tensor f g) := by
  intro x y
  let xl : Bits α := x ∘ Sum.inl
  let yl : Bits α := y ∘ Sum.inl
  let xr : Bits β := x ∘ Sum.inr
  let yr : Bits β := y ∘ Sum.inr
  calc
    _ = pairing f f xl yl * (g xr*g yr) + (f xl*f yl) * pairing g g xr yr := by
      unfold pairing
      rw [Fintype.sum_sum_type, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        by_cases h : x (.inl i) = y (.inl i) <;>
          simp [tensor, flip, xl, yl, xr, yr, Function.comp_def, h]
        unfold flip
        ring
      · apply Finset.sum_congr rfl
        intro i _
        by_cases h : x (.inr i) = y (.inr i) <;>
          simp [tensor, flip, xl, yl, xr, yr, Function.comp_def, h]
        unfold flip
        ring
    _ = _ := by rw [hf, hg]; simp

def relabel {α β} (e : α ≃ β) (f : Signature α) : Signature β := fun x => f (x ∘ e)

theorem relabel_wick {α β} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {f : Signature α} (hf : Wick f) : Wick (relabel e f) := by
  intro x y
  apply Eq.trans _ (hf (x ∘ e) (y ∘ e))
  unfold pairing
  symm
  apply Fintype.sum_equiv e
  intro i
  simp [relabel, flip, Function.comp_def]
  rfl

def occupied {α} [Fintype α] (x : Bits α) : Finset α := Finset.univ.filter (fun i => x i)

def vertex {α} [Fintype α] : Signature α := fun x => if (occupied x).card = 1 then 1 else 0

private theorem occupy_flip {α} [Fintype α] [DecidableEq α] (x : Bits α) (i : α) :
    occupied (flip x i) = if x i then (occupied x).erase i else insert i (occupied x) := by
  ext j
  by_cases h : j=i
  · subst j; cases b : x i <;> simp [b, occupied, flip]
  · cases b : x i <;> simp [b, occupied, flip, h]

private theorem vertex_on {α} [Fintype α] [DecidableEq α] (x : Bits α) (i : α) (hi : x i = true) :
    vertex (flip x i) = if (occupied x).card-1 = 1 then 1 else 0 := by
  have member : i ∈ occupied x := by simp [occupied, hi]
  simp [vertex, occupy_flip, hi, Finset.card_erase_of_mem member]

private theorem vertex_off {α} [Fintype α] [DecidableEq α] (x : Bits α) (i : α) (hi : x i = false) :
    vertex (flip x i) = if (occupied x).card = 0 then 1 else 0 := by
  have absent : i ∉ occupied x := by simp [occupied, hi]
  simp [vertex, occupy_flip, hi, Finset.card_insert_of_not_mem absent]

private theorem pair_symmetric {α} [Fintype α] [DecidableEq α] (f : Signature α) (x y : Bits α) :
    pairing f f x y = pairing f f y x := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [h, Ne.symm, mul_comm]

private theorem vertex_empty {α} [Fintype α] [DecidableEq α] (x y : Bits α)
    (empty : (occupied x).card = 0) : pairing vertex vertex x y = 0 := by
  have bits (i : α) : x i = false := by
    cases h : x i with
    | false => rfl
    | true =>
      have elem : i ∈ occupied x := by simp [occupied, h]
      rw [Finset.card_eq_zero.mp empty] at elem
      simp at elem
  by_cases two : (occupied y).card = 2
  · have tally : (∑ i, if y i then (1:F) else 0) = ((occupied y).card : F) := by
      simp only [occupied, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    calc
      _ = ∑ i, if y i then (1:F) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        cases v : y i <;> simp [bits, v, vertex_on, vertex_off, empty, two]
      _ = _ := by rw [tally, two]; decide
  · apply Finset.sum_eq_zero
    intro i _
    have bad : (occupied y).card-1 ≠ 1 := by omega
    cases v : y i <;> simp [bits, v, vertex_on, bad]

/-- An arbitrary-degree vertex forces exactly one of its incident sockets
to be used. If one string is empty and the other has two bits, the two
possible flips cancel in the two-element field. -/
theorem vertex_wick (α : Type*) [Fintype α] [DecidableEq α] : Wick (@vertex α _) := by
  intro x y
  by_cases hx : (occupied x).card = 0
  · exact vertex_empty x y hx
  by_cases hy : (occupied y).card = 0
  · rw [pair_symmetric]; exact vertex_empty y x hy
  apply Finset.sum_eq_zero
  intro i _
  cases a : x i <;> cases b : y i <;> simp [a, b, vertex_off, hx, hy]

/-- The list declares the number of incident half-edges at each vertex. -/
def Sockets : List ℕ → Type
  | [] => Empty
  | n::ns => Fin n ⊕ Sockets ns

instance socketsFinite : (ns : List ℕ) → Fintype (Sockets ns)
  | [] => inferInstanceAs (Fintype Empty)
  | n::ns => letI := socketsFinite ns; inferInstanceAs (Fintype (Fin n ⊕ Sockets ns))

instance socketsEq : (ns : List ℕ) → DecidableEq (Sockets ns)
  | [] => inferInstanceAs (DecidableEq Empty)
  | n::ns => letI := socketsEq ns; inferInstanceAs (DecidableEq (Fin n ⊕ Sockets ns))

def vertices : (ns : List ℕ) → Signature (Sockets ns)
  | [] => fun _ => 1
  | n::ns => tensor (@vertex (Fin n) _) (vertices ns)

theorem vertices_wick (ns : List ℕ) : Wick (vertices ns) := by
  induction ns with
  | nil => intro x y; exact Finset.sum_empty
  | cons n ns ih => exact tensor_wick (vertex_wick (Fin n)) ih

/-- Pair the first 2m positions into internal edges and leave α as the boundary. -/
def Paired (α : Type*) : ℕ → Type _
  | 0 => α
  | m+1 => Bool ⊕ Paired α m

instance pairedFinite (α : Type*) [Fintype α] : (m : ℕ) → Fintype (Paired α m)
  | 0 => inferInstanceAs (Fintype α)
  | m+1 => letI := pairedFinite α m; inferInstanceAs (Fintype (Bool ⊕ Paired α m))

instance pairedEq (α : Type*) [DecidableEq α] : (m : ℕ) → DecidableEq (Paired α m)
  | 0 => inferInstanceAs (DecidableEq α)
  | m+1 => letI := pairedEq α m; inferInstanceAs (DecidableEq (Bool ⊕ Paired α m))

def eliminate {α : Type*} : (m : ℕ) → (Fin m → F) → Signature (Paired α m) → Signature α
  | 0, _, f => f
  | m+1, w, f => eliminate m (Fin.tail w) (close (w 0) f)

theorem eliminate_wick {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) (w : Fin m → F)
    {f : Signature (Paired α m)} (hf : Wick f) : Wick (eliminate m w f) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact ih (Fin.tail w) (close_wick (w 0) hf)

def edgeBits {α : Type*} : (m : ℕ) → Bits (Fin m) → Bits α → Bits (Paired α m)
  | 0, _, x => x
  | m+1, choices, x => put (choices 0) (choices 0) (edgeBits m (Fin.tail choices) x)

private theorem sum_head {m : ℕ} (g : Bits (Fin (m+1)) → F) :
    (∑ a, g a) = ∑ a : Bits (Fin m), (g (Fin.cons false a) + g (Fin.cons true a)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp g, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib]
  exact add_comm _ _

/-- An internal-edge assignment uses both of its incident half-edges or
neither. After vertex factors are inserted this is the weighted sum of
perfect matchings with the prescribed exposed terminals. -/
theorem eliminate_sum {α : Type*} (m : ℕ) (w : Fin m → F) (f : Signature (Paired α m)) (x : Bits α) :
    eliminate m w f x = ∑ choices : Bits (Fin m),
      (∏ i, if choices i then w i else 1) * f (edgeBits m choices x) := by
  induction m with
  | zero => simp [eliminate, edgeBits]
  | succ m ih =>
    rw [eliminate, ih, sum_head]
    apply Finset.sum_congr rfl
    intro choices _
    simp only [edgeBits, Fin.cons_zero, Fin.tail_cons, close, slice, Fin.prod_univ_succ,
      Fin.cons_succ, Bool.false_eq_true, if_false, if_true, one_mul, Fin.tail]
    ring

/-- Every vertex contributes an exactly-one factor. An unrestricted
bijection specifies the two ports of each edge and every external terminal. -/
def graph {α : Type*} (degrees : List ℕ) (m : ℕ) (wiring : Sockets degrees ≃ Paired α m)
    (weights : Fin m → F) : Signature α :=
  eliminate m weights (relabel wiring (vertices degrees))

theorem graph_wick {α : Type*} [Fintype α] [DecidableEq α] (degrees : List ℕ) (m : ℕ)
    (wiring : Sockets degrees ≃ Paired α m) (weights : Fin m → F) :
    Wick (graph degrees m wiring weights) :=
  eliminate_wick m weights (relabel_wick wiring (vertices_wick degrees))

end PhysicalPnp.FermionParity
