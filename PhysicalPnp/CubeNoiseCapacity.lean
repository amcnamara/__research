import PhysicalPnp.CubeFaceZero
import PhysicalPnp.ParsimoniousCNF
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Exact zero-error capacity of a bounded real record under closed, coordinatewise
noise. The receiver may use arbitrary joint processing of all coordinates and
may decline to decode outside the noise neighborhoods of transmitted records. -/
namespace PhysicalPnp.CubeNoiseCapacity
open CubeFaceZero (Cube coordinate)

abbrev Interval := Set.Icc (0:ℝ) 1
abbrev Digits (d m : ℕ) := Fin d → Fin m

noncomputable def radius (m : ℕ) : ℝ := 1/(2*(m:ℝ))

def Near (eps : ℝ) (received sent : Cube d) : Prop :=
  ∀ i, |received.val i-sent.val i|≤eps

def Readable (A : Type*) (d : ℕ) (eps : ℝ) : Prop :=
  ∃ put : A → Cube d, ∃ read : Cube d → Option A,
    ∀ a received, Near eps received (put a) → read received=some a

private def assemble (x : Fin d → Interval) : Cube d :=
  ⟨fun i => x i,fun i => (x i).2.1,fun i => (x i).2.2⟩

/-- Assign endpoints shared by two cells to the right cell, with the exterior
endpoint 1 capped into the last cell. -/
noncomputable def bin (n : ℕ) (x : Interval) : Fin (n+1) :=
  ⟨min n ⌊((n:ℝ)+1)*x⌋₊,by exact Nat.lt_succ_of_le (min_le_left _ _)⟩

noncomputable def center (n : ℕ) (j : Fin (n+1)) : Interval :=
  ⟨((j:ℝ)+1/2)/((n:ℝ)+1),by positivity,by
    apply (div_le_one (by positivity)).2
    have h : (j:ℝ)≤n := by exact_mod_cast (show j.val≤n by omega)
    linarith⟩

private theorem midpoint_bound (a t : ℝ) (lo : a≤t) (hi : t≤a+1) :
    |a+1/2-t|≤1/2 := abs_le.mpr ⟨by linarith, by linarith⟩

theorem center_near (n : ℕ) (x : Interval) :
    |(center n (bin n x):ℝ)-(x:ℝ)|≤radius (n+1) := by
  let M : ℝ := (n:ℝ)+1
  have pos : 0<M := by dsimp [M]; positivity
  have tpos : 0≤M*x := mul_nonneg pos.le x.2.1
  have lo : ((bin n x).val:ℝ)≤M*x :=
    (Nat.cast_le.mpr (min_le_right n ⌊M*x⌋₊)).trans (Nat.floor_le tpos)
  have hi : M*x≤((bin n x).val:ℝ)+1 := by
    by_cases h : ⌊M*x⌋₊≤n
    · change M*x≤(min n ⌊M*x⌋₊:ℕ)+1
      rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
    · change M*x≤(min n ⌊M*x⌋₊:ℕ)+1
      rw [min_eq_left (Nat.le_of_not_ge h)]
      simpa [M] using mul_le_mul_of_nonneg_left x.2.2 pos.le
  have close : |((bin n x).val:ℝ)+1/2-M*x|≤1/2 :=
    midpoint_bound _ _ lo hi
  change |(((bin n x).val:ℝ)+1/2)/M-(x:ℝ)| ≤ _
  calc
    _ = |((bin n x).val:ℝ)+1/2-M*x|/M := by rw [div_sub' pos.ne',abs_div,abs_of_pos pos]
    _ ≤ (1/2)/M := div_le_div_of_nonneg_right close pos.le
    _ = radius (n+1) := by unfold radius M; rw [div_div,Nat.cast_add_one]

noncomputable def bins (n : ℕ) (x : Cube d) : Digits d (n+1) := fun i => bin n (coordinate x i)

noncomputable def centers (n : ℕ) (s : Digits d (n+1)) : Cube d := assemble (fun i => center n (s i))

theorem cover (n : ℕ) (x : Cube d) : Near (radius (n+1)) (centers n (bins n x)) x :=
  fun i => center_near n (coordinate x i)

/-- All messages falling into the same vector of bins admit the same received
record, namely the componentwise midpoint. -/
theorem upper {A : Type*} [Fintype A] {d m : ℕ} (hm : 0<m)
    (codec : Readable A d (radius m)) : Fintype.card A≤m^d := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨put,read,correct⟩ := codec
    have inj : Function.Injective (fun a => bins n (put a)) := by
      intro a b same
      have ha := correct a _ (cover n (put a))
      have hb := correct b _ (cover n (put b))
      change bins n (put a)=bins n (put b) at same
      rw [same,hb] at ha
      exact (Option.some.inj ha).symm
    simpa [Digits] using Fintype.card_le_of_injective _ inj

/-- Equally spaced levels, including both endpoints for n positive. When n is
zero there is only one digit and its level is zero. -/
noncomputable def level (n : ℕ) (j : Fin (n+1)) : Interval :=
  ⟨(j:ℝ)/n, by positivity, by
    by_cases h : n=0
    · simp [h]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      exact_mod_cast (show j.val≤n by omega)⟩

noncomputable def nearest (n : ℕ) (x : Interval) : Fin (n+1) :=
  ⟨⌊(n:ℝ)*x+1/2⌋₊,by
    apply (Nat.floor_lt (add_nonneg (mul_nonneg (Nat.cast_nonneg n) x.2.1) (by norm_num : (0:ℝ)≤1/2))).2
    have hi := mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg n : 0≤(n:ℝ))
    push_cast
    linarith⟩

theorem nearest_level (n : ℕ) (j : Fin (n+1)) (x : Interval)
    (h : |(x:ℝ)-level n j|≤radius (n+1)) : nearest n x=j := by
  have scaled : (n:ℝ)*(level n j:ℝ)=j := by
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · have hj : j.val=0 := by omega
      simp [hj]
    · change (n:ℝ)*((j:ℝ)/n)=j
      field_simp
  have margin : (n:ℝ)*radius (n+1)<1/2 := by
    rw [radius,Nat.cast_add_one,mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have close := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : 0≤(n:ℝ))).trans_lt margin
  have tight : |(n:ℝ)*x-j|<1/2 := calc
    _ = |(n:ℝ)*((x:ℝ)-level n j)| := by rw [mul_sub,scaled]
    _ < _ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]; exact close
  rw [abs_lt] at tight
  apply Fin.ext
  apply (Nat.floor_eq_iff (add_nonneg (mul_nonneg (Nat.cast_nonneg n) x.2.1) (by norm_num : (0:ℝ)≤1/2))).mpr
  exact ⟨by linarith only [tight.1],by linarith only [tight.2]⟩

noncomputable def transmit (n : ℕ) (s : Digits d (n+1)) : Cube d :=
  assemble (fun i => level n (s i))

noncomputable def receive (n : ℕ) (x : Cube d) : Digits d (n+1) :=
  fun i => nearest n (coordinate x i)

theorem receive_eq (n : ℕ) (s : Digits d (n+1)) (x : Cube d)
    (damage : Near (radius (n+1)) x (transmit n s)) : receive n x=s :=
  funext fun i => nearest_level n (s i) (coordinate x i) (damage i)

theorem capacity_iff (A : Type*) [Fintype A] (d m : ℕ) (hm : 0<m) :
    Readable A d (radius m) ↔ Fintype.card A≤m^d := by
  refine ⟨upper hm,fun limit => ?_⟩
  classical
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card A≤Fintype.card (Digits d (n+1)) by simpa [Digits] using limit)
    let decode (x : Cube d) : Option A := if h : ∃ a, embed a=receive n x then some h.choose else none
    refine ⟨fun a => transmit n (embed a),decode,fun a x damage => ?_⟩
    have recovered := receive_eq n (embed a) x damage
    have found : ∃ a, embed a=receive n x := ⟨_,recovered.symm⟩
    rw [show decode x=some found.choose from dif_pos found]
    exact congrArg some (embed.injective (found.choose_spec.trans recovered))

/-- An instrument whose error can leave the cube can clip each raw reading
to its physical range before running the same decoder. -/
def clamp (z : Fin d → ℝ) : Cube d :=
  ⟨fun i => max 0 (min 1 (z i)),fun _ => le_max_left ..,
    fun _ => max_le zero_le_one (min_le_left ..)⟩

theorem clamp_error (y : Cube d) (z : Fin d → ℝ) (i : Fin d) :
    |(clamp z).val i-y.val i|≤|z i-y.val i| := by
  have lo : 0≤y.val i := y.2.1 i
  have hi : y.val i≤1 := y.2.2 i
  change |max 0 (min 1 (z i))-y.val i|≤_
  rcases lt_or_ge (z i) 0 with neg|nonneg
  · rw [min_eq_right (by linarith),max_eq_left neg.le,
      abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  · rcases le_or_gt (z i) 1 with small|big
    · rw [min_eq_right small,max_eq_right nonneg]
    · rw [min_eq_left big.le,max_eq_right zero_le_one,
        abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      linarith

theorem ambient_iff (A : Type*) (d : ℕ) (eps : ℝ) :
    (∃ put : A → Cube d, ∃ read : (Fin d → ℝ) → Option A, ∀ a z,
      (∀ i, |z i-(put a).val i|≤eps) → read z=some a) ↔ Readable A d eps := by
  constructor
  · rintro ⟨put,read,ok⟩
    exact ⟨put,fun x => read x.val,fun a x noise => ok a x.val noise⟩
  · rintro ⟨put,read,ok⟩
    exact ⟨put,fun z => read (clamp z),fun a z noise =>
      ok a _ fun i => (clamp_error (put a) z i).trans (noise i)⟩

/-- Separate readout of every satisfying Boolean assignment, including
assignments of declared variables that a tautology need not use. -/
theorem tautology_iff {n : ℕ} (F : Std.Sat.CNF (Fin n)) (all : ∀ x,F.eval x=true) (d : ℕ) :
    Readable (ParsimoniousCNF.Models F) d (1/8) ↔ n≤2*d := by
  let models : ParsimoniousCNF.Models F ≃ (Fin n → Bool) :=
    ⟨Subtype.val,fun x => ⟨x,all x⟩,fun _ => rfl,fun _ => rfl⟩
  have rad : radius 4=1/8 := by norm_num [radius]
  rw [←rad,capacity_iff _ _ 4 (by decide),Fintype.card_congr models]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [show (4:ℕ)^d=2^(2*d) by rw [pow_mul];rfl,Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))]

private def four : (Bool × Bool) ≃ Fin 4 :=
  (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- Two rows of d Boolean model bits, paired by column. -/
def pairBits (x : Fin (2*d) → Bool) : Digits d 4 :=
  fun i => four (x (finProdFinEquiv (0,i)),x (finProdFinEquiv (1,i)))

def unpairBits (s : Digits d 4) (j : Fin (2*d)) : Bool :=
  let p := finProdFinEquiv.symm j
  let bits := four.symm (s p.2)
  if p.1=0 then bits.1 else bits.2

theorem unpair_pair (x : Fin (2*d) → Bool) : unpairBits (pairBits x)=x := by
  funext j
  obtain ⟨⟨r,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  fin_cases r <;> simp +decide [unpairBits,pairBits]

/-- The d-knob record at capacity uses levels 0, 1/3, 2/3 and 1 and a single
nearest-level decoder. -/
theorem two_bits_per_knob (x : Fin (2*d) → Bool) (y : Cube d)
    (noise : Near (1/8) y (transmit 3 (pairBits x))) :
    unpairBits (receive 3 y)=x := by
  have equal : radius 4=1/8 := by norm_num [radius]
  rw [←equal] at noise
  rw [receive_eq 3 _ _ noise,unpair_pair]

/-- A constant yes verdict for the same tautology can be recovered from the
unique zero-coordinate record for every assignment. -/
theorem tautology_verdict {n : ℕ} (F : Std.Sat.CNF (Fin n)) (all : ∀ x,F.eval x=true) :
    ∃ read : Cube 0 → Bool, ∀ x y,read y=F.eval x :=
  ⟨fun _ => true,fun x _ => (all x).symm⟩

end PhysicalPnp.CubeNoiseCapacity
