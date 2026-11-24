import PhysicalPnp.TourSwitchLaneChannel

/-! Each bit uses three lanes. A receiver can independently change their
local order at every block. A common true bit creates a fixed point;
disjoint masks compose to a conjugate of the original full cycle. A
single queried block recovers INDEX on the same ordinary graph words. -/
namespace PhysicalPnp.TourSwitchLaneIndex

open Equiv Equiv.Perm
abbrev Block (m : ℕ) := Fin (m+1)
abbrev Dot (m : ℕ) := Fin 3 × Block m
abbrev Bits (m : ℕ) := Block m → Bool

def turn (h : Bool) : Perm (Fin 3) := if h then Equiv.swap 1 2 else 1
def twist (h : Bool) : Perm (Fin 3) := if h then finRotate 3 else 1

def sites (g : Block m → Perm (Fin 3)) : Perm (Dot m) where
  toFun u := (g u.2 u.1,u.2)
  invFun u := ((g u.2).symm u.1,u.2)
  left_inv := by rintro ⟨a,i⟩; simp
  right_inv := by rintro ⟨a,i⟩; simp

def around (m : ℕ) : Perm (Dot m) := TourSwitchLayers.lift ![1,1,finRotate (m+1)]

theorem around_cycle (m : ℕ) : (around m).IsCycleOn Set.univ := by
  rw [around,TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list]
  simpa [List.ofFn_succ,TourSwitchLayers.runList] using TourSwitchSAT.rotation_cycle (m+1)

private theorem step0 (i : Block m) : around m (0,i)=(1,i) := rfl
private theorem step1 (i : Block m) : around m (1,i)=(2,i) := rfl
private theorem step2 (i : Block m) : around m (2,i)=(0,finRotate _ i) := rfl

def orient (v : Bits m) := sites (fun i => turn (v i))
def prefixPerm (x : Bits m) := sites (fun i => twist (x i))

def route (v : Bits m) := orient v * around m * (orient v)⁻¹
def queryPerm (j : Block m) := route (fun i => decide (i=j))
def result (x : Bits m) (j : Block m) := queryPerm j * prefixPerm x

theorem route_full (v : Bits m) : (route v).IsCycleOn Set.univ := by
  simpa [route,(orient v).surjective.range_eq] using (around_cycle m).conj (g := orient v)

private theorem at_site (v : Bits m) (a : Fin 3) (i : Block m) : orient v (a,i)=(turn (v i) a,i) := rfl
private theorem at_site_inv (v : Bits m) (a : Fin 3) (i : Block m) :
    (orient v)⁻¹ (a,i)=(turn (v i) a,i) := by
  change ((turn (v i)).symm a,i)=(turn (v i) a,i)
  cases v i <;> simp [turn]
private theorem write (x : Bits m) (a : Fin 3) (i : Block m) : prefixPerm x (a,i)=(twist (x i) a,i) := rfl
private theorem home (b : Bool) : turn b 0=0 := (by decide : ∀ c : Bool, turn c 0=0) b

theorem disjoint_route (x y : Bits m) (apart : ∀i,x i=true → y i=false) :
    route y * prefixPerm x=route (fun i => x i ^^ y i) := by
  apply Equiv.ext
  rintro ⟨a,i⟩
  cases hx : x i <;> cases hy : y i
  case true.true => have bad:=apart i hx; simp [hy] at bad
  all_goals
    fin_cases a <;>
      simp [route,mul_apply,write,at_site_inv,at_site,hx,hy,twist,turn,
        step0,step1,step2,home,Equiv.swap_apply_def]
  all_goals split <;> split <;> decide

theorem common_fixed (x y : Bits m) (j : Block m) (hx : x j=true) (hy : y j=true) :
    (route y * prefixPerm x) (1,j)=(1,j) := by
  simp [route,mul_apply,write,at_site_inv,at_site,hx,hy,twist,turn,
    step0,step1,step2,Equiv.swap_apply_def]

theorem route_iff_disjoint (x y : Bits m) :
    (route y * prefixPerm x).IsCycleOn Set.univ ↔ ∀i,x i=true → y i=false := by
  constructor
  · intro full j hx
    cases hy : y j with
    | false => rfl
    | true =>
      have other := full.2 (Set.mem_univ (1,j)) (Set.mem_univ (0,j))
      have equal:=other.eq_of_left (common_fixed x y j hx hy)
      exact False.elim (by simpa using congrArg Prod.fst equal)
  · intro apart; rw [disjoint_route x y apart]; exact route_full _

private theorem singleton_iff (x : Bits m) (j : Block m) :
    (∀i,x i=true → decide (i=j)=false) ↔ x j=false := by
  constructor
  · intro h
    cases bit : x j with
    | false=>rfl
    | true=>have no:=h j bit; simp at no
  · intro zero i hx
    by_cases same : i=j
    · subst i; simp [zero] at hx
    · exact decide_eq_false same

theorem recovered_route (x : Bits m) (j : Block m) (zero : x j=false) :
    result x j=route (fun i => x i ^^ decide (i=j)) :=
  disjoint_route x _ ((singleton_iff x j).2 zero)

theorem fixed (x : Bits m) (j : Block m) (one : x j=true) : result x j (1,j)=(1,j) :=
  common_fixed x _ j one (decide_eq_true rfl)

theorem reads_bit (x : Bits m) (j : Block m) : (result x j).IsCycleOn Set.univ ↔ x j=false :=
  (route_iff_disjoint x _).trans (singleton_iff x j)

def sender (x : Bits m) : TourSwitchLaneChannel.LanePerm (3*(m+1)) :=
  finProdFinEquiv.permCongr (prefixPerm x)

def receiver (y : Bits m) : TourSwitchLaneChannel.LanePerm (3*(m+1)) :=
  finProdFinEquiv.permCongr (route y)

def suffix (j : Block m) : TourSwitchLaneChannel.LanePerm (3*(m+1)) :=
  receiver (fun i=>decide (i=j))

theorem raw_disjoint (x y : Bits m) :
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*(3*(m+1)))
      (TourSwitchLaneChannel.file (sender x) (receiver y))) ↔ ∀i,x i=true → y i=false := by
  rw [TourSwitchLaneChannel.file_tour,TourSwitchLaneChannel.Tour,←route_iff_disjoint]
  have eq : receiver y*sender x=finProdFinEquiv.permCongr (route y*prefixPerm x) := by
    apply Equiv.ext
    intro u
    simp [receiver,sender,Equiv.permCongr_apply,mul_apply]
  rw [eq]
  exact TourSwitchPresentation.conjugate_tour _ _

theorem raw_index (x : Bits m) (j : Block m) :
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*(3*(m+1)))
      (TourSwitchLaneChannel.file (sender x) (suffix j))) ↔ x j=false :=
  (raw_disjoint x _).trans (singleton_iff x j)

/-- An arbitrary device prepares a message from the first raw half. Its
suffix-dependent probability of saying yes may come from a classical or a
quantum measurement. Any worst-case error budget transfers unchanged to
recovering each chosen bit of a string from one preparation. -/
theorem random_access {S : Type*} (send : Word → S) (yes : S → Word → ℝ) (ε : ℝ)
    (reliable : ∀ p r : TourSwitchLaneChannel.LanePerm (3*(m+1)),
      let prob := yes (send (TourSwitchLaneChannel.half 0 p)) (TourSwitchLaneChannel.half 1 r)
      let tour := TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*(3*(m+1)))
        (TourSwitchLaneChannel.file p r))
      (tour → 1-ε≤prob) ∧ (¬tour → prob≤ε)) (x : Bits m) (j : Block m) :
    let prob := yes (send (TourSwitchLaneChannel.half 0 (sender x))) (TourSwitchLaneChannel.half 1 (suffix j))
    1-ε ≤ if x j then 1-prob else prob := by
  have spec := reliable (sender x) (suffix j)
  dsimp only at *
  rw [raw_index] at spec
  cases bit : x j with
  | false => exact spec.1 bit
  | true =>
    have le := spec.2 (by rw [bit]; decide)
    simp only [if_true]
    linarith

end PhysicalPnp.TourSwitchLaneIndex
