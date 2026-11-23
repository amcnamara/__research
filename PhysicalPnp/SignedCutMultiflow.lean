import Mathlib.Tactic

/-! Unit-demand fractional multicommodity flow on an undirected supply network. Each
edge has a reference orientation. Currents are unrestricted real numbers with the usual
vertex balances. Opposite signed currents of distinct commodities share capacity by
their absolute magnitudes. -/
namespace PhysicalPnp.SignedCutMultiflow

structure Network (V E D : Type*) where
  tail : E → V
  head : E → V
  source : D → V
  sink : D → V

def delta [DecidableEq V] (v u : V) : ℝ := if v=u then 1 else 0

def divergence [Fintype E] [DecidableEq V] (G : Network V E D) (f : E→ℝ) (v : V) :=
  ∑ e,(delta v (G.tail e)-delta v (G.head e))*f e

structure Flow [Fintype E] [DecidableEq V] (G : Network V E D) where
  value : D → E → ℝ
  balance : ∀ d v,divergence G (value d) v = delta v (G.source d)-delta v (G.sink d)

def Flow.load [Fintype E] [Fintype D] [DecidableEq V] {G : Network V E D} (F : Flow G) (e : E) :=
  ∑ d,|F.value d e|

def cross (a b : Bool) : ℕ := if a=b then 0 else 1

theorem exchange [Fintype V] [Fintype E] [DecidableEq V] (G : Network V E D) (f : E→ℝ) (p : V→ℝ) :
    (∑ v,p v*divergence G f v) = ∑ e,(p (G.tail e)-p (G.head e))*f e := by
  simp only [divergence,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [delta,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,mul_ite]

theorem pairing [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E D} (F : Flow G) (d : D) (p : V→ℝ) :
    p (G.source d)-p (G.sink d) = ∑ e,(p (G.tail e)-p (G.head e))*F.value d e := by
  rw [← exchange]
  simp [F.balance,delta,mul_sub,Finset.sum_sub_distrib,mul_ite]

theorem potential_bound [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E D}
    (F : Flow G) (d : D) (p : V→ℝ) :
    |p (G.source d)-p (G.sink d)| ≤ ∑ e,|p (G.tail e)-p (G.head e)| * |F.value d e| := by
  rw [pairing F d p]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun e => (p (G.tail e)-p (G.head e))*F.value d e) Finset.univ

/-- Any feasible flow bounds every cut even with arbitrary real capacities. -/
theorem cut_sound [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] {G : Network V E D}
    (F : Flow G) (cap : E→ℝ) (fits : ∀ e,F.load e≤cap e) (x : V→Bool) :
    (∑ d,(cross (x (G.source d)) (x (G.sink d)):ℝ)) ≤
      ∑ e,(cross (x (G.tail e)) (x (G.head e)):ℝ)*cap e := by
  let height (b : Bool) : ℝ := if b then 1 else 0
  have span (a b : Bool) : |height a-height b|=(cross a b:ℝ) := by cases a <;> cases b <;> norm_num [height,cross]
  have each (d) := potential_bound F d (fun v => height (x v))
  simp only [span] at each
  calc _ ≤ ∑ d,∑ e,(cross (x (G.tail e)) (x (G.head e)):ℝ)*|F.value d e| :=
         Finset.sum_le_sum (fun d _ => each d)
       _ = ∑ e,(cross (x (G.tail e)) (x (G.head e)):ℝ)*F.load e := by
         rw [Finset.sum_comm]; simp only [Flow.load,Finset.mul_sum]
       _ ≤ _ := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (fits e) (by positivity))

/-- The usual two-arc model is covered. Vertex balance is on forward minus backward
flow; cancellation of a commodity on one edge can only reduce the undirected load. -/
def fromArcs [Fintype E] [DecidableEq V] {G : Network V E D} (forward backward : D→E→ℝ)
    (balance : ∀ d v,divergence G (fun e => forward d e-backward d e) v =
      delta v (G.source d)-delta v (G.sink d)) : Flow G :=
  ⟨fun d e => forward d e-backward d e,balance⟩

theorem arc_load [Fintype E] [Fintype D] [DecidableEq V] {G : Network V E D} (forward backward : D→E→ℝ)
    (bal : ∀ d v,divergence G (fun e => forward d e-backward d e) v =
      delta v (G.source d)-delta v (G.sink d)) (f : ∀ d e,0≤forward d e) (b : ∀ d e,0≤backward d e) (e : E) :
    (fromArcs forward backward bal).load e ≤ ∑ d,(forward d e+backward d e) := by
  unfold Flow.load
  apply Finset.sum_le_sum
  intro d _
  change |forward d e-backward d e| ≤ _
  exact abs_le.mpr ⟨by linarith [f d e],by linarith [b d e]⟩

end PhysicalPnp.SignedCutMultiflow
