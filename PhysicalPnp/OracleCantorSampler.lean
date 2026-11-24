import PhysicalPnp.OracleCantorCode

/-! The same ideal acceptance probability has a classical fair-coin
implementation. Each attempt reads two fair coins. Unequal coins select
the current word, 00 advances to its successor, and 11 retries. -/
namespace PhysicalPnp.OracleCantorCode.Fair

open OraclePhysical (Oracle)
open private value shift interval from PhysicalPnp.OracleCantorCode

abbrev Pair := Bool × Bool

def draw (i : ℕ) : List Pair → Option Word
  | [] => none
  | (false,false)::rest => draw (i+1) rest
  | (true,true)::rest => draw i rest
  | _::_ => some (unrank i)

def records : ℕ → List (List Pair)
  | 0 => [[]]
  | n+1 => let r := records n
    r.map ((false,false)::·) ++ r.map ((false,true)::·) ++
    r.map ((true,false)::·) ++ r.map ((true,true)::·)

theorem record_count (n : ℕ) : (records n).length = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [records,ih,pow_succ]; omega

def hits (event : Option Word → Bool) (n i : ℕ) := (records n).countP (fun s => event (draw i s))

private theorem step (event : Option Word → Bool) (n i : ℕ) : hits event (n+1) i =
    hits event n (i+1) + hits event n i + (if event (some (unrank i)) then 2*4^n else 0) := by
  simp only [hits,records,List.countP_append,List.countP_map,Function.comp_def,draw]
  cases h : event (some (unrank i)) <;> simp [h,record_count]
  ring

theorem timeout (n i : ℕ) : hits Option.isNone n i = 2^n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [step,ih,pow_succ,Nat.mul_two]

noncomputable def probability (event : Option Word → Bool) (n i : ℕ) : ℝ := hits event n i / (4:ℝ)^n

theorem timeout_probability (n i : ℕ) : probability Option.isNone n i = (1/2)^n := by
  rw [probability,timeout,Nat.cast_pow,Nat.cast_ofNat,← div_pow]
  norm_num

theorem vanishing_timeout (i : ℕ) : Filter.Tendsto (fun n => probability Option.isNone n i)
    Filter.atTop (nhds 0) := by
  simp only [timeout_probability]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Two coin tosses are made on every surviving path. Their survival-sum
converges to an expected total of exactly four individual fair tosses. -/
theorem expected_tosses (i : ℕ) : HasSum (fun n => 2 * probability Option.isNone n i) 4 := by
  simp only [timeout_probability]
  convert hasSum_geometric_two.mul_left (2:ℝ) using 1
  norm_num

def yes (a : Oracle) (r : Option Word) : Bool := r.elim false a

private noncomputable def suffix (a : Oracle) (i : ℕ) : ℝ := value (fun k => a (unrank (i+k)))

private theorem fixed (a : Oracle) (i : ℕ) : 4*suffix a i =
    suffix a (i+1) + suffix a i + (if a (unrank i) then 2 else 0) := by
  have eq := shift (fun k => a (unrank (i+k)))
  have offsets : (fun k => a (unrank (i+(k+1)))) = (fun k => a (unrank (i+1+k))) := by
    funext k; rw [show i+(k+1)=i+1+k by omega]
  rw [Nat.add_zero,offsets] at eq
  change 4*value _ = value _ + value _ + _
  cases h : a (unrank i) <;> simp only [h,Bool.false_eq_true,if_false,if_true] at eq ⊢ <;> linarith

private theorem prob_step (a : Oracle) (n i : ℕ) : 4*probability (yes a) (n+1) i =
    probability (yes a) n (i+1) + probability (yes a) n i + (if a (unrank i) then 2 else 0) := by
  rw [probability,step]
  cases h : a (unrank i) <;> simp [yes,h,probability,pow_succ] <;> field_simp <;> ring

/-- Capping the sampler at n pairs changes its acceptance probability by
at most its timeout probability. Timed-out attempts count as rejection. -/
theorem error (a : Oracle) (n i : ℕ) : 0 ≤ suffix a i - probability (yes a) n i ∧
    suffix a i - probability (yes a) n i ≤ (1/2)^n := by
  induction n generalizing i with
  | zero => simpa [probability,hits,records,draw,yes,suffix] using interval (fun k => a (unrank (i+k)))
  | succ n ih =>
    have here := ih i
    have next := ih (i+1)
    have lim := fixed a i
    have prob := prob_step a n i
    rw [pow_succ]
    constructor <;> linarith

theorem signal_error (a : Oracle) (n : ℕ) : 0 ≤ signal a - probability (yes a) n 0 ∧
    signal a - probability (yes a) n 0 ≤ (1/2)^n := by
  simpa only [suffix,Nat.zero_add] using error a n 0

/-- Operational equality of the infinite acceptance probability with the
Cantor signal, as the limit of an explicitly finite fair-coin experiment. -/
theorem limiting_probability (a : Oracle) :
    Filter.Tendsto (fun n => probability (yes a) n 0) Filter.atTop (nhds (signal a)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun n : ℕ => signal a-(1/2:ℝ)^n) (h:=fun _ : ℕ => signal a)
  · simpa using (tendsto_const_nhds (x:=signal a)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  · exact tendsto_const_nhds
  · intro n; linarith [(signal_error a n).2]
  · intro n; linarith [(signal_error a n).1]

end PhysicalPnp.OracleCantorCode.Fair
