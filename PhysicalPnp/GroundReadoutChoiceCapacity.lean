import PhysicalPnp.GroundReadoutMajority

/-! Even with overlapping two-spin constraints and unlimited hidden spins,
tracing a common equilibrium ground state through literal ports cannot store
all q^b independent one-hot words in fewer than (q/2)^b cover settings. -/

namespace PhysicalPnp.GroundReadoutMajority

open SignedGroundMedian (Covers combine middle)
open SignedCut (Network)

private theorem three_off [DecidableEq X] {a b c : X} (ab : a≠b) (ac : a≠c) (bc : b≠c) (j : X) :
    middle (decide (a=j)) (decide (b=j)) (decide (c=j)) = false := by
  by_cases h : a=j
  · subst j; simp [middle,ab.symm,ac.symm]
  by_cases t : b=j
  · subst j; simp [middle,ab,bc.symm]
  simp [middle,h,t]

/-- A pin pattern and one bit per block distinguish the words when each
pin sector permits at most two labels per block. -/
private theorem count_words (tag : (Fin b → Fin q) → (Fin k → Bool))
    (limited : ∀ r i, (((Finset.univ.filter (fun u => tag u=r)).image (fun u => u i))).card ≤ 2) :
    q^b ≤ 2^(k+b) := by
  classical
  let bucket (r : Fin k→Bool) (i : Fin b) := (Finset.univ.filter (fun u => tag u=r)).image (fun u => u i)
  have member (u : Fin b→Fin q) (i : Fin b) : u i∈bucket (tag u) i := by
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  have fits (r i) : Nonempty (↥(bucket r i) ↪ Bool) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_bool] using limited r i)
  let code (r i) (a : Fin q) := if h : a∈bucket r i then (fits r i).some ⟨a,h⟩ else false
  let pack (u : Fin b→Fin q) := (tag u, fun i => code (tag u) i (u i))
  have inject : Function.Injective pack := by
    intro u v eq
    have same : tag u=tag v := congrArg Prod.fst eq
    funext i
    have digit := congrFun (congrArg Prod.snd eq) i
    change code (tag u) i (u i) = code (tag v) i (v i) at digit
    rw [← same] at digit
    have vin : v i∈bucket (tag u) i := same ▸ member v i
    simp only [code,dif_pos (member u i),dif_pos vin] at digit
    exact congrArg Subtype.val ((fits (tag u) i).some.injective digit)
  simpa [pow_add] using Fintype.card_le_of_injective pack inject

theorem choice_capacity [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (f : V → Bool → ℝ)
    (pos : ∀ e, 0≤w e) (A : ℝ) (floor : ∀ s, A≤SignedGroundMedian.energy G w f s)
    (pin : Fin k → V) (cover : Covers G pin) (checks : I → Probe V)
    (port : Fin b × Fin q → V) (frame : Fin b × Fin q → Bool)
    (encode : ∀ u : Fin b→Fin q, ∃ s, Ground G w f A checks s ∧
      ∀ i j, read port frame s (i,j)=decide (u i=j))
    (valid : ∀ s, Ground G w f A checks s → ∀ i, ∃ j, read port frame s (i,j)=true) :
    q^b ≤ 2^(k+b) := by
  classical
  choose state ground view using encode
  let tag (u : Fin b→Fin q) (j : Fin k) := state u (pin j)
  apply count_words tag
  intro r i
  by_contra! large
  obtain ⟨a,c,d,ha,hc,hd,ac,ad,cd⟩ := Finset.two_lt_card_iff.mp large
  obtain ⟨x,xs,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,ys,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z,zs,rfl⟩ := Finset.mem_image.mp hd
  have xy : tag x=tag y := (Finset.mem_filter.mp xs).2.trans (Finset.mem_filter.mp ys).2.symm
  have yz : tag y=tag z := (Finset.mem_filter.mp ys).2.trans (Finset.mem_filter.mp zs).2.symm
  have ok := merge_ground G w f pos A floor pin cover checks (state x) (state y) (state z)
    (fun j => ⟨congrFun xy j,congrFun yz j⟩) (ground x) (ground y) (ground z)
  obtain ⟨j,hj⟩ := valid _ ok i
  rw [read_middle] at hj
  simp only [combine,view,three_off ac ad cd j] at hj
  contradiction

theorem trit_price (count : 3^b ≤ 2^(k+b)) : 7*b ≤ 12*k := by
  have bound : (2:ℕ)^(19*b) ≤ 2^((k+b)*12) := calc
    _ = (2^19)^b := pow_mul _ _ _
    _ ≤ (3^12)^b := Nat.pow_le_pow_left (by decide) b
    _ = (3^b)^12 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 12 b]
    _ ≤ (2^(k+b))^12 := Nat.pow_le_pow_left count 12
    _ = 2^((k+b)*12) := (pow_mul 2 _ _).symm
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  omega

end PhysicalPnp.GroundReadoutMajority
