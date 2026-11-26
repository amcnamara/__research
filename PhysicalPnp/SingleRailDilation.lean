import PhysicalPnp.SingleRailSAT

/-! Changing the required junction sum to a natural number k gives an integer
cover at scale k. On the full compiler image every scale from two onwards
is feasible. At scale one, feasibility is equivalent to the source SAT bit. -/
namespace PhysicalPnp.SingleRailDilation
open SharingCircle WiringNinePhase WiringTripleRouting WiringSingleRail

def Feasible (e p : Order n) (k : ℕ) : Prop :=
  ∃ x : Fin n → ℤ, (∀ i, 0 ≤ x i) ∧ ∀ i, x i + x (e i) + x (p i) = (k : ℤ)

/-- Adding two routed assignments gives a wire weight between zero and two. The sum stays in the same interval under complementation. -/
private def BoundedSum {α : Type*} (x y : α → ℤ) : Prop :=
  ∀ i, 0 ≤ x i + y i ∧ x i + y i ≤ 2

private theorem routed_sum {V : Type} (F : List (Triple V)) (x y : V → ℤ)
    (h : BoundedSum x y) : BoundedSum (integerLift F x) (integerLift F y) := by
  intro i
  unfold integerLift Function.comp
  rcases (number F.length).symm i with ⟨o,a,t⟩|o
  · have hn := h (name F o)
    fin_cases t <;> simp [integerAt] <;> omega
  · exact h _

private theorem installed_sum (e : Order n) (x y : Fin n → ℤ) (h : BoundedSum x y) :
    BoundedSum (installInt e x) (installInt e y) := by
  intro i
  rcases hq : parts i with ⟨j,l⟩
  have h0 := h j
  have h1 := h (e j)
  unfold installInt
  rw [hq]
  fin_cases l <;> dsimp <;> omega

/-- If s is the compiler's signed assignment on its first board, both s
and 1 - 2s satisfy the unit equations. Their sum 1 - s is in [0, 2].
Routing each assignment and adding preserves this bound and doubles
every junction sum. -/
theorem scale_two (w : Word) : Feasible (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) 2 := by
  let F := WiringSATTriples.board w
  let x := WiringSATTriples.integerSetting w
  let y := fun i => 1 - 2*x i
  have hx : IntegerSolution F x := WiringSATTriples.integer_rows w
  have hy : IntegerSolution F y := by
    intro t ht
    have rows := hx t ht
    dsimp only [y]
    omega
  have bounds : BoundedSum x y := by
    intro i
    have b : -1 ≤ x i ∧ x i ≤ 1 := WiringSATTriples.integer_range w i
    dsimp only [y]
    omega
  let lift := fun v : ℕ → ℤ => installInt (rail F) (integerLift F v)
  have hrows (v : ℕ → ℤ) (hv : IntegerSolution F v) :
      Affine ℤ (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) (lift v) :=
    affine (rail F) (copy F) _ (integerLift_rows F v hv)
  have hbound : BoundedSum (lift x) (lift y) := installed_sum _ _ _ (routed_sum F x y bounds)
  refine ⟨fun i => lift x i + lift y i, fun i => (hbound i).1, ?_⟩
  intro i
  have a := hrows x hx i
  have b := hrows y hy i
  dsimp only
  omega

private theorem at_three (e p : Order n) : Feasible e p 3 :=
  ⟨fun _ => 1, fun _ => (by decide : (0 : ℤ) ≤ 1), fun _ => rfl⟩

private theorem add (e p : Order n) {a b : ℕ} (ha : Feasible e p a) (hb : Feasible e p b) :
    Feasible e p (a+b) := by
  obtain ⟨x,hx,rx⟩ := ha
  obtain ⟨y,hy,ry⟩ := hb
  refine ⟨fun i => x i+y i, fun i => add_nonneg (hx i) (hy i), ?_⟩
  intro i
  dsimp only
  rw [Nat.cast_add]
  linarith [rx i,ry i]

/-- Two and three generate every natural number greater than one. -/
theorem all_stretches (w : Word) (k : ℕ) (hk : 2 ≤ k) :
    Feasible (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases two : k=2
    · subst k; exact scale_two w
    by_cases three : k=3
    · subst k; exact at_three _ _
    have sub : 2 ≤ k-2 := by omega
    have prior := ih (k-2) (by omega) sub
    simpa only [Nat.sub_add_cancel hk] using add _ _ prior (scale_two w)

/-- Nonnegative integer weights summing to one at a station are Boolean. -/
theorem scale_one (w : Word) :
    Feasible (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) 1 ↔ HistoryCNF.BinarySAT w := by
  rw [←SingleRailSAT.file_iff w, SingleRailSAT.file_eq, SharingCircle.word_iff]
  constructor
  · rintro ⟨x,hx,rows⟩
    have digit (i) : x i = 0 ∨ x i = 1 := by
      have r := rows i
      have s := hx ((SingleRailSAT.program w) i)
      have t := hx (rot (SingleRailSAT.stations w) i)
      have u := hx i
      omega
    refine ⟨fun i => decide (x i = 1), ?_⟩
    intro i
    have toNat (j) : ((decide (x j = 1)).toNat : ℤ) = x j := by
      rcases digit j with a|a <;> simp [a]
    have h := rows i
    change (decide (x i=1)).toNat + (decide (x (rot _ i)=1)).toNat +
      (decide (x (SingleRailSAT.program w i)=1)).toNat=1
    exact_mod_cast (show (((decide (x i = 1)).toNat : ℤ)) + ((decide (x (rot _ i) = 1)).toNat : ℤ) +
      ((decide (x (SingleRailSAT.program w i) = 1)).toNat : ℤ) = 1 by simpa only [toNat] using h)
  · rintro ⟨x,ok⟩
    refine ⟨fun i => (x i).toNat, fun i => by positivity, fun i => ?_⟩
    dsimp only
    exact_mod_cast ok i

/-- Complete support of the dilation degrees, including the empty cover. -/
theorem scale_profile (w : Word) (k : ℕ) :
    Feasible (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) k ↔
      k ≠ 1 ∨ HistoryCNF.BinarySAT w := by
  by_cases one : k = 1
  · subst k
    simp only [ne_self_iff_false, false_or, scale_one]
  have feasible : Feasible (rot (SingleRailSAT.stations w)) (SingleRailSAT.program w) k := by
    by_cases zero : k = 0
    · subst k
      exact ⟨fun _ => 0, fun _ => le_rfl, fun _ => rfl⟩
    exact all_stretches w k (by omega)
  exact iff_of_true feasible (Or.inl one)

/-- Choose the first layer at a wire of a doubled solution.
A value of two forces both layers, and a value of one leaves a choice. -/
def layer (v : Fin 3) (colour : Bool) : ℕ :=
  if v.val = 2 then 1 else if v.val = 1 then colour.toNat else 0

/-- Two Boolean layers on a doubled row require opposite colours precisely
for pairs of wires whose weights are both one. -/
theorem split_row : ∀ (a b c : Fin 3) (u v w : Bool), a.val+b.val+c.val=2 →
    ((layer a u+layer b v+layer c w=1 ∧
      (a.val-layer a u)+(b.val-layer b v)+(c.val-layer c w)=1) ↔
    ((a=1 ∧ b=1 → u≠v) ∧ (a=1 ∧ c=1 → u≠w) ∧ (b=1 ∧ c=1 → v≠w))) := by
  decide +kernel


private theorem layer_from_split : ∀ (z : Fin 3) (a b : Bool), a.toNat+b.toNat=z.val →
    layer z a=a.toNat ∧ z.val-layer z a=b.toNat := by
  decide +kernel

private theorem layer_bits : ∀ (z : Fin 3) (c : Bool),
    (decide (layer z c=1)).toNat=layer z c ∧
    (decide (z.val-layer z c=1)).toNat=z.val-layer z c ∧
    layer z c+(z.val-layer z c)=z.val := by
  decide +kernel

/-- In the graph on weight-one wires, every junction of weights (1,1,0)
adds an edge between the two unit wires. A proper two-colouring gives
both Boolean covers, and every decomposition gives such a colouring. -/
theorem split_iff_two_colours (e p : Order n) (z : Fin n → Fin 3)
    (doubled : ∀ i, (z i).val+(z (e i)).val+(z (p i)).val=2) :
    (∃ a b : Fin n → Bool, Reduced e p a ∧ Reduced e p b ∧
      ∀ i, (a i).toNat+(b i).toNat=(z i).val) ↔
    ∃ c : Fin n → Bool, ∀ i,
      (z i=1 ∧ z (e i)=1 → c i≠c (e i)) ∧
      (z i=1 ∧ z (p i)=1 → c i≠c (p i)) ∧
      (z (e i)=1 ∧ z (p i)=1 → c (e i)≠c (p i)) := by
  constructor
  · rintro ⟨a,b,ha,hb,total⟩
    refine ⟨a, fun i => (split_row _ _ _ _ _ _ (doubled i)).mp ?_⟩
    have atWire (j) := layer_from_split (z j) (a j) (b j) (total j)
    constructor
    · rw [(atWire i).1,(atWire (e i)).1,(atWire (p i)).1]
      exact ha i
    · rw [(atWire i).2,(atWire (e i)).2,(atWire (p i)).2]
      exact hb i
  · rintro ⟨c,proper⟩
    let a := fun i => decide (layer (z i) (c i)=1)
    let b := fun i => decide ((z i).val-layer (z i) (c i)=1)
    have h₁ (i) : (a i).toNat=layer (z i) (c i) := (layer_bits _ _).1
    have h₂ (i) : (b i).toNat=(z i).val-layer (z i) (c i) := (layer_bits _ _).2.1
    have both (i) := (split_row _ _ _ _ _ _ (doubled i)).mpr (proper i)
    refine ⟨a,b,?_,?_,?_⟩
    · intro i
      simpa only [h₁] using (both i).1
    · intro i
      simpa only [h₂] using (both i).2
    · intro i
      rw [h₁,h₂]
      exact (layer_bits _ _).2.2

/-- The first board's doubled assignment has anchor weights 0,1,1,1. -/
theorem source_anchor_weights (F : LocalReferenceSpin.Formula n) : ∀ i : Fin 4,
    1-WiringSATTriples.integerExtend F (WiringSATTriples.fixed F i) = (![0,1,1,1] : Fin 4 → ℤ) i := by
  intro i
  fin_cases i <;> rfl

/-- The three weight-one anchor wires in the displayed scale-two witness
are pairwise adjacent. A first Boolean layer would two-colour this triangle. -/
theorem anchor_triangle :
    ¬∃ a b c : Bool, a.toNat+b.toNat=1 ∧ a.toNat+c.toNat=1 ∧ b.toNat+c.toNat=1 := by
  decide +kernel

end PhysicalPnp.SingleRailDilation
