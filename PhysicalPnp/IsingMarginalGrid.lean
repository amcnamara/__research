import PhysicalPnp.IsingCovariance
import Mathlib.Data.Nat.Dist

/-! A square-grid integer energy obstruction for locally consistent spin
marginals. Two physical spins per site carry the row and column labels.
The copy checks use an explicit number of parallel unit-strength bonds. -/

namespace PhysicalPnp.IsingMarginalGrid

open IsingCovariance (table pairAgreement covariance)

abbrev Label (m : ℕ) := Fin (2*m+1)
abbrev Cell (m : ℕ) := Label m × Label m
abbrev Spin (m : ℕ) := Cell m × Bool
abbrev State (m : ℕ) := Spin m → Bool

def label (s : Spin m) := if s.2 then s.1.2 else s.1.1
def encode (x : Label m → Bool) : State m := x ∘ label

inductive Tie (m : ℕ)
  | row (i : Label m) (j : Fin (2*m))
  | col (i : Fin (2*m)) (j : Label m)
  | diag (i : Label m)
  deriving DecidableEq, Fintype

def tieEnds : Tie m → Spin m × Spin m
  | .row i j => (((i,j.castSucc),false),((i,j.succ),false))
  | .col i j => (((i.castSucc,j),true),((i.succ,j),true))
  | .diag i => (((i,i),false),((i,i),true))

theorem tie_label (t : Tie m) : label (tieEnds t).1=label (tieEnds t).2 := by cases t <;> rfl

def pairs (m : ℕ) := (Finset.univ : Finset (Label m)).offDiag
def bad (s : State m) := Finset.univ.filter (fun t : Tie m => s (tieEnds t).1 ≠ s (tieEnds t).2)
def like (s : State m) := (pairs m).filter (fun p => s (p,false)=s (p,true))
def energy (B : ℕ) (s : State m) := B*(bad s).card + 2*(like s).card

theorem bad_encode (x : Label m → Bool) : bad (encode x)=∅ := by
  ext t
  simp [bad,encode,tie_label]

theorem encoded_energy (B : ℕ) (x : Label m → Bool) : energy B (encode x)=2*IsingMarginals.energy x := by
  rw [energy,bad_encode,Finset.card_empty,Nat.mul_zero,Nat.zero_add]
  rfl

private theorem line {n : ℕ} (x : Fin (n+1) → Bool)
    (same : ∀ i : Fin n,x i.castSucc=x i.succ) (j : Fin (n+1)) : x j=x 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact (same j).symm.trans ih

theorem coherent (s : State m) (h : bad s=∅) : s=encode (fun i => s ((i,0),false)) := by
  have eq (t : Tie m) : s (tieEnds t).1=s (tieEnds t).2 := by
    by_contra fail
    have inBad : t∈bad s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fail⟩
    rw [h] at inBad
    simp at inBad
  have row (i j : Label m) := line (fun c => s ((i,c),false)) (fun c => eq (.row i c)) j
  have col (i j : Label m) := line (fun r => s ((r,j),true)) (fun r => eq (.col r j)) i
  funext a
  rcases a with ⟨⟨i,j⟩,b⟩
  cases b
  · exact row i j
  · exact (col i j).trans ((col j j).symm.trans ((eq (.diag j)).symm.trans (row j j)))

/-- One violated tie alone reaches the claimed floor. With every tie
satisfied the onsite interactions reproduce the complete-graph energy. -/
theorem exact_floor (m B : ℕ) (strong : 4*m^2≤B) :
    (∀ s : State m, 4*m^2 ≤ energy B s) ∧
      energy B (encode (IsingMarginals.balanced m))=4*m^2 := by
  constructor
  · intro s
    by_cases clean : bad s=∅
    · have same := coherent s clean
      conv_rhs => rw [same,encoded_energy]
      calc 4*m^2 = 2*(2*m^2) := by ring
           _ ≤ _ := Nat.mul_le_mul_left 2 (IsingMarginals.ground_lower m _)
    · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr clean)
      exact strong.trans ((Nat.le_mul_of_pos_right B pos).trans (Nat.le_add_right _ _))
  · rw [encoded_energy,IsingMarginals.ground_attained]
    ring

abbrev Bond (m B : ℕ) := Tie m × Fin B ⊕ (pairs m) × Fin 2

def endpoints : Bond m B → Spin m × Spin m
  | .inl (t,_) => tieEnds t
  | .inr (p,_) => ((p.val,false),(p.val,true))

def unitCost (s : State m) : Bond m B → ℕ
  | .inl (t,_) => if s (tieEnds t).1=s (tieEnds t).2 then 0 else 1
  | .inr (p,_) => if s (p.val,false)=s (p.val,true) then 1 else 0

theorem unit_cost_le (s : State m) (e : Bond m B) : unitCost s e ≤ 1 := by
  rcases e with ⟨t,k⟩|⟨p,k⟩ <;> simp only [unitCost] <;> split <;> decide

theorem locality (e : Bond m B) :
    Nat.dist (endpoints e).1.1.1.val (endpoints e).2.1.1.val +
      Nat.dist (endpoints e).1.1.2.val (endpoints e).2.1.2.val ≤ 1 := by
  rcases e with ⟨t,k⟩|⟨p,k⟩
  · cases t <;> simp [endpoints,tieEnds,Nat.dist]
  · simp [endpoints]

theorem site_bits (c : Cell m) : (Finset.univ.filter (fun s : Spin m => s.1=c)).card=2 := by
  let e : {s : Spin m // s.1=c} ≃ Bool :=
    ⟨fun s => s.val.2,fun b => ⟨(c,b),rfl⟩,fun s => Subtype.ext (Prod.ext s.property.symm rfl),fun _ => rfl⟩
  simpa [Fintype.card_subtype] using Fintype.card_congr e

theorem sum_unit_costs (B : ℕ) (s : State m) : (∑ e : Bond m B, unitCost s e) = energy B s := by
  change (∑ e : Tie m × Fin B ⊕ ((pairs m) × Fin 2), unitCost s e) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,energy]
  congr 1
  · simp only [unitCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,bad,Finset.card_filter,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp_all
  · simp only [unitCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,like,Finset.card_filter,
      Finset.mul_sum,Finset.sum_coe_sort]
    exact Finset.sum_coe_sort (pairs m) (fun i => 2*(if s (i,false)=s (i,true) then 1 else 0 : ℕ))

theorem bond_count (m B : ℕ) :
    Fintype.card (Bond m B) = Fintype.card (Tie m)*B + (pairs m).card*2 := by
  simp [Bond,Fintype.card_sum]

private def tieIndex (m : ℕ) : Tie m ≃ (Label m × Fin (2*m)) ⊕ (Fin (2*m) × Label m) ⊕ Label m where
  toFun
    | .row i j => .inl (i,j)
    | .col i j => .inr (.inl (i,j))
    | .diag i => .inr (.inr i)
  invFun
    | .inl (i,j) => .row i j
    | .inr (.inl (i,j)) => .col i j
    | .inr (.inr i) => .diag i
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with ⟨i,j⟩|⟨i,j⟩|i <;> rfl

theorem unit_count (m B : ℕ) :
    Fintype.card (Bond m B) = (2*(2*m+1)*(2*m)+(2*m+1))*B+2*(2*m+1)*(2*m) := by
  rw [bond_count,Fintype.card_congr (tieIndex m)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pairs,Finset.offDiag_card,Finset.card_univ]
  rw [Nat.mul_succ (2*m+1) (2*m),Nat.add_sub_cancel]
  ring

/-- A constant strength cannot enforce the clique floor on all lengths.
Opposite row and column spins pay exactly the N diagonal ties. -/
def splitState (m : ℕ) : State m := Prod.snd

theorem split_energy (m B : ℕ) : energy B (splitState m)=B*(2*m+1) := by
  have ties : bad (splitState m) = Finset.univ.image (Tie.diag : Label m → Tie m) := by
    ext t
    cases t <;> simp [bad,splitState,tieEnds]
  have inject : Function.Injective (Tie.diag : Label m → Tie m) := fun _ _ h => Tie.diag.inj h
  rw [energy,ties,Finset.card_image_of_injective _ inject]
  simp [like,splitState]

theorem necessary_strength (m B : ℕ) (enforces : ∀ s : State m, 4*m^2≤energy B s) : 2*m≤B := by
  by_contra! small
  have upper := Nat.mul_le_mul_left (2*m+1) (show B+1≤2*m by omega)
  have lower := enforces (splitState m)
  rw [split_energy] at lower
  nlinarith

private def rowBlock (i : Label m) := (Finset.univ.erase i).image (fun j => (i,j))
private def colBlock (j : Label m) := (Finset.univ.erase j).image (fun i => (i,j))

private def block : Tie m → Finset (Cell m)
  | .row i _ => rowBlock i
  | .col _ j | .diag j => colBlock j

private theorem block_size (t : Tie m) : (block t).card=2*m := by
  have row (i : Label m) : Function.Injective (fun j : Label m => (i,j)) := fun _ _ h => congrArg Prod.snd h
  have col (j : Label m) : Function.Injective (fun i : Label m => (i,j)) := fun _ _ h => congrArg Prod.fst h
  cases t <;> simp [block,rowBlock,colBlock,Finset.card_image_of_injective _ (row _),
    Finset.card_image_of_injective _ (col _)]

private def repaired (s : State m) (i : Label m) := s ((i,i),false)

private theorem undamaged (s : State m) {i j : Label m} (ne : i≠j)
    (safe : (i,j)∉(bad s).biUnion block) :
    s ((i,j),false)=repaired s i ∧ s ((i,j),true)=repaired s j := by
  have eq (t : Tie m) (inside : (i,j)∈block t) : s (tieEnds t).1=s (tieEnds t).2 := by
    by_contra fail
    exact safe (Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fail⟩,inside⟩)
  have row (c : Label m) := line (fun l => s ((i,l),false))
    (fun k => eq (.row i k) (by simp [block,rowBlock,ne.symm])) c
  have col (r : Label m) := line (fun l => s ((l,j),true))
    (fun k => eq (.col k j) (by simp [block,colBlock,ne])) r
  have diag := eq (.diag j) (by simp [block,colBlock,ne])
  exact ⟨(row j).trans (row i).symm,(col i).trans ((col j).symm.trans diag.symm)⟩

/-- Repair both tracks to their horizontal diagonal values. Each violated
tie can spoil at most N−1 onsite comparisons, each of weight two. -/
theorem repair_bound (s : State m) :
    2*IsingMarginals.energy (repaired s) ≤ 2*(like s).card + (4*m)*(bad s).card := by
  have cover : like (encode (repaired s)) ⊆ like s ∪ (bad s).biUnion block := by
    rintro ⟨i,j⟩ h
    obtain ⟨off,same⟩ := Finset.mem_filter.mp h
    by_cases hit : (i,j)∈(bad s).biUnion block
    · exact Finset.mem_union_right _ hit
    · obtain ⟨a,b⟩ := undamaged s (Finset.mem_offDiag.mp off).2.2 hit
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨off,a.trans (same.trans b.symm)⟩)
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have errors : ((bad s).biUnion block).card ≤ ∑ t ∈ bad s,(block t).card := Finset.card_biUnion_le
  simp only [block_size,Finset.sum_const,nsmul_eq_mul] at errors
  change IsingMarginals.energy (repaired s) ≤ _ at count
  nlinarith only [count,errors]

theorem linear_floor (m B : ℕ) (strong : 4*m≤B) :
    (∀ s : State m, 4*m^2≤energy B s) ∧ energy B (encode (IsingMarginals.balanced m))=4*m^2 := by
  constructor
  · intro s
    have logical := IsingMarginals.ground_lower m (repaired s)
    have repair := repair_bound s
    have pays := Nat.mul_le_mul_right (bad s).card strong
    unfold energy
    omega
  · rw [encoded_energy,IsingMarginals.ground_attained]
    ring

section Marginals

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private def signedEntry (m : ℕ) (ones zeros : Finset Y) :=
  if Disjoint ones zeros then table m ones.card zeros.card else 0

/-- Multiple physical copies of a label receive one shared value. Conflicting
prescriptions have probability zero; distinct labels use the urn mixture. -/
def pattern (m : ℕ) (ρ : X → Y) (ones zeros : Finset X) :=
  signedEntry m (ones.image ρ) (zeros.image ρ)

omit [DecidableEq X] in
theorem pattern_nonneg {m : ℕ} (hm : 0<m) (ρ : X → Y) (ones zeros : Finset X) :
    0≤pattern m ρ ones zeros := by
  unfold pattern signedEntry
  split <;> first | exact IsingCovariance.table_nonneg hm _ _ | exact le_rfl

omit [DecidableEq X] in
private theorem split_label (m : ℕ) (T A B : Finset Y) (i : Y) (room : T.card≤2*m)
    (a : A⊆T) (b : B⊆T) (hi : i∈T) :
    signedEntry m (insert i A) B + signedEntry m A (insert i B) = signedEntry m A B := by
  by_cases h : Disjoint A B
  · by_cases ia : i∈A
    · have ib : i∉B := Finset.disjoint_left.mp h ia
      simp [signedEntry,h,ia,ib,Finset.disjoint_insert_left,Finset.disjoint_insert_right]
    by_cases ib : i∈B
    · simp [signedEntry,h,ia,ib,Finset.disjoint_insert_left,Finset.disjoint_insert_right]
    have inc : insert i (A ∪ B) ⊆ T := Finset.insert_subset hi (Finset.union_subset a b)
    have limit := (Finset.card_le_card inc).trans room
    rw [Finset.card_insert_of_not_mem (by simp [ia,ib]),Finset.card_union_of_disjoint h] at limit
    simpa [signedEntry,h,ia,ib,Finset.disjoint_insert_left,Finset.disjoint_insert_right] using
      IsingCovariance.table_split m A.card B.card (by omega)
  · simp [signedEntry,h,Finset.disjoint_insert_left,Finset.disjoint_insert_right]

def extensions (m : ℕ) (ρ : X → Y) (ones zeros : Finset X) : List X → ℚ
  | [] => pattern m ρ ones zeros
  | i::rest => extensions m ρ (insert i ones) zeros rest + extensions m ρ ones (insert i zeros) rest

/-- All extensions sum back to the prescribed entry even when the queried
physical sites share labels. The size limit counts distinct logical labels. -/
theorem restrict (m : ℕ) (ρ : X → Y) (T : Finset Y) (room : T.card≤2*m) (sites : List X)
    (ones zeros : Finset X) (ho : ones.image ρ⊆T) (hz : zeros.image ρ⊆T) (ht : ∀i∈sites,ρ i∈T) :
    extensions m ρ ones zeros sites=pattern m ρ ones zeros := by
  induction sites generalizing ones zeros with
  | nil => rfl
  | cons i sites ih =>
    have hi := ht i List.mem_cons_self
    have tail j (h : j∈sites) := ht j (List.mem_cons_of_mem _ h)
    rw [extensions,ih _ _ (by simpa using Finset.insert_subset hi ho) hz tail,
      ih _ _ ho (by simpa using Finset.insert_subset hi hz) tail]
    simpa only [pattern,Finset.image_insert] using split_label m T _ _ (ρ i) room ho hz hi

theorem normalized (m : ℕ) (ρ : X → Y) (sites : List X) (fits : (sites.toFinset.image ρ).card≤2*m) :
    extensions m ρ ∅ ∅ sites=1 := by
  rw [restrict m ρ (sites.toFinset.image ρ) fits sites ∅ ∅ (by simp) (by simp)
    (fun i h => Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr h,rfl⟩)]
  simp [pattern,signedEntry,table,IsingCovariance.fair,IsingMarginals.mass]

theorem physical_context (m : ℕ) (ρ : X → Y) (sites : List X) (small : sites.length≤2*m) :
    extensions m ρ ∅ ∅ sites=1 :=
  normalized m ρ sites (Finset.card_image_le.trans (List.toFinset_card_le sites |>.trans small))

def agreement (m : ℕ) (ρ : X → Y) (i j : X) := pattern m ρ {i,j} ∅ + pattern m ρ ∅ {i,j}

theorem agreement_eq {m : ℕ} (hm : 0<m) (ρ : X → Y) (i j : X) :
    agreement m ρ i j = if ρ i=ρ j then 1 else pairAgreement m := by
  by_cases eq : ρ i=ρ j
  · simp [agreement,pattern,signedEntry,eq,(IsingCovariance.fair_site hm).1,(IsingCovariance.fair_site hm).2]
    norm_num
  · simp [agreement,pattern,signedEntry,eq,pairAgreement]

end Marginals

def pseudoCost (m : ℕ) : Bond m B → ℚ
  | .inl (t,_) => 1-agreement m label (tieEnds t).1 (tieEnds t).2
  | .inr (p,_) => agreement m label (p.val,false) (p.val,true)

theorem pseudo_energy (m B : ℕ) (hm : 0<m) : (∑ e : Bond m B,pseudoCost m e)=4*(m:ℚ)^2-1 := by
  have tie (t : Tie m) : agreement m label (tieEnds t).1 (tieEnds t).2=1 := by
    rw [agreement_eq hm,if_pos (tie_label t)]
  have off (p : pairs m) : agreement m label (p.val,false) (p.val,true)=pairAgreement m := by
    rw [agreement_eq hm]
    exact if_neg (Finset.mem_offDiag.mp p.property).2.2
  change (∑ e : Tie m × Fin B ⊕ (pairs m) × Fin 2,pseudoCost m e)=_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [pseudoCost,tie,sub_self,Finset.sum_const_zero,zero_add,off,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,Nat.cast_ofNat]
  rw [← (IsingCovariance.integer_gap hm).1]
  unfold pairs
  ring

/-- Any real linear combination of physical spins groups the coefficients
of all copies of one logical label. This proves PSD even on the entire grid. -/
theorem pullback_covariance_psd {X : Type*} [Fintype X] {m : ℕ} (hm : 0<m) (ρ : X→Label m) (c : X → ℝ) :
    0≤∑ u, ∑ v, c u*covariance m (ρ u) (ρ v)*c v := by
  let bucket (i : Label m) := ∑ u : X, if ρ u=i then c u else 0
  have group (f : Label m → ℝ) : (∑ i,bucket i*f i) = ∑ u,c u*f (ρ u) := by
    simp only [bucket,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  have groupR (f : Label m → ℝ) : (∑ i,f i*bucket i) = ∑ u,f (ρ u)*c u := by
    simpa only [mul_comm] using group f
  have same (i : Label m) : (∑ j,bucket i*covariance m i j*bucket j) =
      bucket i*(∑ v,covariance m i (ρ v)*c v) := by
    rw [← groupR (fun j => covariance m i j),Finset.mul_sum]
    simp only [mul_assoc]
  have nonneg := IsingCovariance.covariance_psd hm bucket
  simp only [same] at nonneg
  rw [group] at nonneg
  simpa only [Finset.mul_sum,mul_assoc] using nonneg

theorem covariance_psd {m : ℕ} (hm : 0<m) (c : Spin m → ℝ) :
    0≤∑ u, ∑ v, c u*covariance m (label u) (label v)*c v := pullback_covariance_psd hm label c

/-- The locally prescribed bond means cannot come from any probability
law on physical spin configurations. -/
theorem no_global_law {m : ℕ} (hm : 0<m) (B : ℕ) (strong : 4*m^2≤B) (p : State m → ℚ)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1)
    (given : ∀ e : Bond m B, (∑ s,p s*(unitCost s e:ℚ))=pseudoCost m e) : False := by
  have lower : 4*(m:ℚ)^2 ≤ ∑ s,p s*(energy B s:ℚ) := calc
    _ = ∑ s,p s*(4*(m:ℚ)^2) := by rw [← Finset.sum_mul,norm,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (exact_floor m B strong).1 s) (pos s)
  have sums (s : State m) : p s*(energy B s:ℚ) = ∑ e : Bond m B,p s*(unitCost s e:ℚ) := by
    rw [← sum_unit_costs B s,Nat.cast_sum,Finset.mul_sum]
  simp only [sums] at lower
  rw [Finset.sum_comm] at lower
  simp only [given,pseudo_energy m B hm] at lower
  linarith

end PhysicalPnp.IsingMarginalGrid
