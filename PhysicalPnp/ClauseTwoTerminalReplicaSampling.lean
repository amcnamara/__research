import PhysicalPnp.ClauseTwoTerminalReplicaSamplingCounts
import PhysicalPnp.WarmMeasurement
import PhysicalPnp.ThermalShotNoise
import PhysicalPnp.PinnedChainReadout

/-! Capped independent trials on uniformly distributed trit tapes. The
reader receives only the success bit of each trial and may process the
whole transcript using private randomness. It has the same test on both
hidden terminal choices. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaSampling

open ClauseSyndrome
open Precision (ShotTest)
open private size_read from PhysicalPnp.ClauseTwoTerminalTicket

def digit : Fin 3 ≃ Choice where
  toFun := ![Choice.off,.left,.right]
  invFun | .off=>0 | .left=>1 | .right=>2
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by cases u <;> rfl

def tape (x : Fin k→Fin 3) : List Choice := List.ofFn fun i=>digit (x i)

private theorem writes_all (ks : List Choice) (h : ks.length=k) : ∃x : Fin k→Fin 3,tape x=ks := by
  subst k
  refine ⟨fun i=>digit.symm (ks.get i),?_⟩
  simp [tape,List.ofFn_get]

private theorem faithful : Function.Injective (tape (k:=k)) := by
  intro x y same
  have eq := List.ofFn_injective same
  exact funext fun i=>digit.injective (congrFun eq i)

def accepted (b : Bool) (k : ℕ) :=
  Finset.univ.filter fun x : Fin k→Fin 3=>
    reading (ReplicaFiles.replicate (panel b) k).board (tape x)=some (panel b).target

theorem accepted_card (b : Bool) (k : ℕ) : (accepted b k).card=amount b k := by
  let cs:=(ReplicaFiles.replicate (panel b) k).board
  let t:=(panel b).target
  have spec (x : Fin k→Fin 3) : x∈accepted b k ↔ reading cs (tape x)=some t := by simp [accepted,cs,t]
  let f (x : ↥(accepted b k)) : Multiplicity.Tapes cs t:= ⟨tape x.val,(spec _).mp x.property⟩
  have inj : Function.Injective f := fun _ _ same=>Subtype.ext (faithful (congrArg Subtype.val same))
  have onto : Function.Surjective f := by
    intro ks
    have len := size_read cs ks.val t ks.property
    have dim : cs.length=k := by
      rw [show cs=(ReplicaFiles.replicate (panel b) k).board from rfl,Public.board,List.length_map,ReplicaFiles.slots]
      exact Nat.mul_one _
    obtain ⟨x,eq⟩ := writes_all ks.val (len.trans dim)
    exact ⟨⟨x,(spec _).mpr (eq ▸ ks.property)⟩,Subtype.ext eq⟩
  calc
    _ = Nat.card ↥(accepted b k) := by simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = Nat.card (Multiplicity.Tapes cs t) := Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
    _ = _ := by rw [Replica.card]; simp [cs,t,amount,file]

noncomputable def chance (b : Bool) (k : ℕ) : ℝ := (amount b k:ℝ)/(3:ℝ)^k

theorem uniform_trial (b : Bool) (k : ℕ) :
    ((accepted b k).card:ℝ)/(Fintype.card (Fin k→Fin 3):ℝ)=chance b k := by
  simp only [accepted_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,chance]

theorem chance_mem (b : Bool) (k : ℕ) : chance b k∈Set.Icc (0:ℝ) 1 := by
  rw [←uniform_trial]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (accepted b k).card_le_univ)⟩

theorem flag_gap (k : ℕ) (odd : Odd k) : chance true k-chance false k=1/(3:ℝ)^k := by
  have diff : (amount true k:ℝ)=(amount false k:ℝ)+1 := by exact_mod_cast (counts k odd).2.2
  rw [chance,chance,←sub_div,diff]
  ring

/-- The same arbitrary test receives fresh success bits under either setting. -/
theorem accept_gap (k : ℕ) (odd : Odd k) {d : ℕ} (test : ShotTest d) :
    |test.accept (chance true k)-test.accept (chance false k)|≤(d:ℝ)/(3:ℝ)^k := by
  have diff:=flag_gap k odd
  have ordered : chance false k≤chance true k := sub_nonneg.mp (diff.symm ▸ (by positivity : (0:ℝ)≤1/3^k))
  simpa only [diff,mul_one_div] using WarmMeasurement.shot_gap (chance_mem true k) (chance_mem false k) ordered test

theorem shots (k : ℕ) (odd : Odd k) {d : ℕ} (test : ShotTest d)
    (yes : 2/3≤test.accept (chance true k)) (no : test.accept (chance false k)≤1/3) :
    3^(k-1)≤d := by
  have bias := le_trans (le_abs_self _) (accept_gap k odd test)
  have gain : (1:ℝ)/3≤(d:ℝ)/(3:ℝ)^k := by linarith only [yes,no,bias]
  have times := (le_div_iff₀ (by positivity : 0<(3:ℝ)^k)).mp gain
  obtain ⟨m,rfl⟩:=odd
  rw [pow_succ] at times
  simp only [Nat.add_sub_cancel]
  exact_mod_cast (by linarith only [times] : (3:ℝ)^(2*m)≤d)

/-- The rates lie on opposite sides of 1/4, and both are interior from three
copies on. The affinity bound gives a quadratic cost in the inverse gap. -/
theorem squared_budget (k : ℕ) (odd : Odd k) {d : ℕ} (test : ShotTest d)
    (yes : 2/3≤test.accept (chance true k)) (no : test.accept (chance false k)≤1/3) :
    9^k≤48*d := by
  have lower : (1:ℝ)/4≤chance true k := by
    have hc : (4:ℝ)*(amount true k:ℝ)=(3:ℝ)^k+1 := by exact_mod_cast (counts k odd).1
    exact (le_div_iff₀ (by positivity : 0<(3:ℝ)^k)).mpr (by linarith only [hc])
  have upper : chance false k≤(1:ℝ)/4 := by
    have hc : (4:ℝ)*(amount false k:ℝ)+3=(3:ℝ)^k := by exact_mod_cast (counts k odd).2.1
    exact (div_le_iff₀ (by positivity : 0<(3:ℝ)^k)).mpr (by linarith only [hc])
  have interior := mul_le_mul lower (by linarith only [upper] : (3:ℝ)/4≤1-chance false k)
    (by norm_num) (chance_mem true k).1
  have distance := ThermalShotNoise.variance_le_cross (chance_mem true k) (chance_mem false k)
  have measured := ThermalShotNoise.classical_bound (chance_mem true k) (chance_mem false k) test yes no
  have h := interior.trans (distance.trans measured)
  rw [flag_gap k odd,div_pow,one_pow] at h
  have h' : ((1:ℝ)/4*(3/4))*((3:ℝ)^k)^2≤9*d := by
    rw [←le_div_iff₀ (by positivity)]
    simpa only [mul_one_div] using h
  have square : ((3:ℝ)^k)^2=(9:ℝ)^k := by rw [←pow_mul,mul_comm k, pow_mul]; norm_num
  rw [square] at h'
  exact_mod_cast (by linarith only [h'] : (9:ℝ)^k≤48*d)

/-- This decision rule only counts the received flags. -/
def trials (k : ℕ) := 4*9^k

def cutoff (k : ℕ) := 3^k*(3^k-1)

def decideRecord (k : ℕ) (bits : List Bool) := PinnedChainReadout.decideRecord (cutoff k) bits

noncomputable def reader (k : ℕ) := PinnedChainReadout.threshold (cutoff k) (trials k)

theorem uses_flags (k : ℕ) (x : Fin (trials k)→Bool) :
    PinnedChainReadout.follow (reader k) x = if decideRecord k (List.ofFn x) then (1:ℝ) else 0 :=
  PinnedChainReadout.record_agrees _ _ _

open private threshold_lower threshold_upper from PhysicalPnp.PinnedChainReadout

/-- The explicit threshold has both errors at most one quarter after four
times nine to the replica count independent trials. -/
theorem achieved (k : ℕ) (odd : Odd k) :
    3/4≤(reader k).accept (chance true k) ∧ (reader k).accept (chance false k)≤1/4 := by
  let D : ℝ := 3^k
  have pos : 0<D := by dsimp [D]; positivity
  have units : (1:ℕ)≤3^k := Nat.one_le_pow _ _ (by decide)
  have cut : (cutoff k:ℝ)=D*(D-1) := by
    simp only [cutoff,D,Nat.cast_mul,Nat.cast_sub units,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have size : (trials k:ℝ)=4*D^2 := by
    simp only [trials,D,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [←pow_mul,mul_comm k, pow_mul]
    norm_num
  have y : 4*(amount true k:ℝ)=D+1 := by dsimp [D]; exact_mod_cast (counts k odd).1
  have z : 4*(amount false k:ℝ)+3=D := by dsimp [D]; exact_mod_cast (counts k odd).2.1
  have average (b : Bool) : (trials k:ℝ)*chance b k = D*(4*(amount b k:ℝ)) := by
    rw [size,chance]
    change 4*D^2*((amount b k:ℝ)/D)=_
    field_simp [pos.ne']
    ring
  have yesMean := (average true).trans (congrArg (D*·) y)
  have below : 4*(amount false k:ℝ)=D-3 := by linarith only [z]
  have noMean : (trials k:ℝ)*chance false k + 2*D = D*(D-1) := by rw [average,below]; ring
  have hot := threshold_lower (chance_mem true k) (show 0≤2*D by positivity) (cutoff k) (trials k)
    (by rw [cut,yesMean]; apply le_of_eq; ring)
  have cold := threshold_upper (chance_mem false k) (show 0≤2*D by positivity) (cutoff k) (trials k)
    (by rw [cut,noMean])
  have scale : (trials k:ℝ)/4=(2*D)^2*(1/4) := by rw [size]; ring
  rw [scale] at hot cold
  have den : 0<(2*D)^2 := by positivity
  change 3/4≤(PinnedChainReadout.threshold _ _).accept _ ∧ (PinnedChainReadout.threshold _ _).accept _≤1/4
  exact ⟨by linarith only [le_of_mul_le_mul_left hot den],le_of_mul_le_mul_left cold den⟩

end PhysicalPnp.ClauseTwoTerminal.ReplicaSampling
