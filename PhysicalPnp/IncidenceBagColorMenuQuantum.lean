import PhysicalPnp.IncidenceBagColorMenuBorn
import PhysicalPnp.IncidenceBagColorSATMenuChannel

/-! Source messages are arbitrary mixed states on one fixed-dimensional
register. A receiver can interleave finite quantum readouts and binary
source replies. The positive operators below are the effects pulled back
to the initial register at the node's previous measurement outcomes.
Quantum outcomes refine an effect by a positive decomposition. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum

open QuantumSearchMixedAdvice (Density)
open Channel (MenuList)
noncomputable section

def wins (ps : MenuList t) (s : Bits k) : Bool :=
  Channel.succeeds (q:=0) (⟨fun _=>(),fun _=>.done ps⟩ : Channel.Protocol Unit 0 t) s

theorem list_size (ps : MenuList t) : (Finset.univ.filter (fun s : Bits k=>wins ps s=true)).card≤t := by
  simpa [Channel.covered,wins] using
    Channel.covered_card k (⟨fun _=>(),fun _=>.done ps⟩ : Channel.Protocol Unit 0 t)

inductive Read (J : Type*) [Fintype J] (t : ℕ) : ℕ → Positive J → Type _ where
  | stop {q E} (ps : MenuList t) : Read J t q E
  | reply {q E} (ask : Word → Bool) (next : Bool → Read J t q E) : Read J t (q+1) E
  | measure {q E m} (effects : Fin m→Positive J) (total : (∑o,(effects o).val)=E.val)
      (next : ∀o,Read J t q (effects o)) : Read J t q E

variable {J : Type*} [Fintype J] [DecidableEq J]

def chance {E : Positive J} (reader : Read J t q E) (s : Bits k) (ρ : Density J) : ℝ :=
  match reader with
  | .stop ps => if wins ps s then born ρ E else 0
  | .reply ask next => chance (next (ask (file s))) s ρ
  | .measure _ _ next => ∑o,chance (next o) s ρ

theorem chance_bounds {E : Positive J} (r : Read J t q E) (s : Bits k) (ρ : Density J) :
    0≤chance r s ρ ∧ chance r s ρ≤born ρ E := by
  induction r with
  | stop ps =>
    cases h:wins ps s <;> simp [chance,h,(born_bounds ρ _).1]
  | reply ask next ih => exact ih (ask (file s))
  | measure parts eq next ih =>
    refine ⟨Finset.sum_nonneg (fun i _=>(ih i).1),?_⟩
    exact (Finset.sum_le_sum (fun i _=>(ih i).2)).trans_eq (born_sum ρ parts _ eq)

theorem capacity {E : Positive J} (r : Read J t q E) (send : Bits k → Density J) :
    (∑ s : Bits k,chance r s (send s)) ≤ (2:ℝ)^q*t*mass E := by
  induction r with
  | @stop q E ps =>
    let yes:=Finset.univ.filter (fun s : Bits k=>wins ps s=true)
    have card : (yes.card:ℝ)≤t := by exact_mod_cast list_size (k:=k) ps
    have pos:=mass_nonneg E
    calc
      _=∑s∈yes,born (send s) E := by simp [chance,yes,Finset.sum_filter]
      _≤∑_s∈yes,mass E := Finset.sum_le_sum (fun s _=>(born_bounds (send s) E).2)
      _=yes.card*mass E := by simp
      _≤(t:ℝ)*mass E := mul_le_mul_of_nonneg_right card pos
      _≤_ := by
        have power : (1:ℝ)≤2^q:=one_le_pow₀ (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_right power (mul_nonneg (Nat.cast_nonneg t) pos)]
  | @reply q E ask next ih =>
    calc
      _≤∑s : Bits k,(chance (next false) s (send s)+chance (next true) s (send s)) := by
        apply Finset.sum_le_sum
        intro s _
        have neg := (chance_bounds (next false) s (send s)).1
        have pos := (chance_bounds (next true) s (send s)).1
        simp only [chance]
        cases ask (file s) <;> linarith
      _≤(2:ℝ)^q*t*mass E + 2^q*t*mass E := by rw [Finset.sum_add_distrib]; exact add_le_add (ih false) (ih true)
      _=_ := by rw [pow_succ]; ring
  | @measure q E m parts eq next ih =>
    simp only [chance]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun i _=>ih i)).trans_eq (by rw [←Finset.mul_sum,mass_sum parts E eq])

def average (r : Read J t q (identity J)) (send : Bits k→Density J) :=
  (∑s : Bits k,chance r s (send s))/(2:ℝ)^k

theorem average_cap (r : Read J t q (identity J)) (send : Bits k→Density J) :
    average r send ≤ min 1 ((Fintype.card J : ℝ)*2^q*t/2^k) := by
  have pos : (0:ℝ)<2^k := by positivity
  refine le_min ((div_le_iff₀ pos).mpr ?_) ((div_le_div_iff_of_pos_right pos).mpr ?_)
  · calc
      _≤∑_s : Bits k,(1:ℝ) := Finset.sum_le_sum (fun s _=>(chance_bounds r s (send s)).2.trans_eq (born_identity _))
      _=_ := by simp [Bits]
  · simpa [mass_identity,mul_comm,mul_left_comm,mul_assoc] using capacity r send

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum
