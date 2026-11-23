import PhysicalPnp.GroundReadoutGateCorruption
import PhysicalPnp.GroundReadoutTernaryCube

/-! Resolve one majority-closed observation on a uniform ternary cube.
The same answer is certified for every member and for every one-block
fault at an unrevealed site of its final subcube. -/

namespace PhysicalPnp.GroundReadoutGateResolution

open GroundReadoutTernaryCube
open GroundReadoutGateSoundLower (Row Closed criticalWord)
open GroundReadoutGateCorruption (fault)

def Uniform (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R] (c : Cube b) : Prop :=
  ∃ answer : Bool, (∀ w∈members c, decide (R (criticalWord sign w))=answer) ∧
    ∀ w∈members c, ∀ i∈c.free, decide (R (fault sign w i))=answer

structure Points (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R] (c : Cube b) where
  piece : TernaryWord b→Cube b
  belongs : ∀ w∈members c, w∈members (piece w)
  inside : ∀ w∈members c, members (piece w)⊆members c
  free_subset : ∀ w∈members c, (piece w).free⊆c.free
  constant : ∀ w∈members c, ∀ v∈members (piece w), piece v=piece w
  response : ∀ w∈members c, Uniform sign R (piece w)
  cost : ∑ w∈members c, (c.free.card-(piece w).free.card) ≤ 18*(members c).card

structure Resolution (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R] (c : Cube b) where
  parts : Finset (Cube b)
  inside : ∀ d∈parts, members d⊆members c
  free_subset : ∀ d∈parts, d.free⊆c.free
  cover : ∀ w∈members c, ∃! d, d∈parts ∧ w∈members d
  response : ∀ d∈parts, Uniform sign R d
  sum_parts : ∀ f : TernaryWord b→ℕ, (∑ d∈parts, ∑ w∈members d, f w)=∑ w∈members c, f w
  cost : ∑ d∈parts, (members d).card*(c.free.card-d.free.card) ≤ 18*(members c).card

def Points.toResolution {sign : Fin b→Bool} {R : Row b→Prop} [DecidablePred R] {c : Cube b}
    (p : Points sign R c) : Resolution sign R c := by
  classical
  let cells := (members c).image p.piece
  have here (w) (hw : w∈members c) : p.piece w∈cells := Finset.mem_image_of_mem _ hw
  have fiber (d) (hd : d∈cells) : (members c).filter (fun w => p.piece w=d)=members d := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
    ext v
    constructor
    · intro mem
      obtain ⟨hv,e⟩ := Finset.mem_filter.mp mem
      exact e ▸ p.belongs v hv
    · intro hv
      exact Finset.mem_filter.mpr ⟨p.inside u hu hv,p.constant u hu v hv⟩
  refine ⟨cells,?_,?_,?_,?_,?_,?_⟩
  · intro d hd; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd; exact p.inside w hw
  · intro d hd; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd; exact p.free_subset w hw
  · intro w hw
    refine ⟨p.piece w,⟨here w hw,p.belongs w hw⟩,?_⟩
    rintro d ⟨hd,m⟩
    rw [← fiber d hd] at m
    exact (Finset.mem_filter.mp m).2.symm
  · intro d hd; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd; exact p.response w hw
  · intro f
    rw [← Finset.sum_fiberwise_of_maps_to here f]
    exact Finset.sum_congr rfl fun d hd => by rw [fiber d hd]
  · calc
      _ = ∑ d∈cells, ∑ _w∈(members c).filter (fun w=> p.piece w=d), (c.free.card-d.free.card) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [fiber d hd]; simp
      _ = ∑ w∈members c, (c.free.card-(p.piece w).free.card) :=
        Finset.sum_fiberwise_of_maps_to' here (fun d=>c.free.card-d.free.card)
      _ ≤ _ := p.cost

private def terminal {sign : Fin b→Bool} {R : Row b→Prop} [DecidablePred R]
    (c : Cube b) (h : Uniform sign R c) : Points sign R c where
  piece _ := c
  belongs _ hw := hw
  inside _ _ := Finset.Subset.rfl
  free_subset _ _ := Finset.Subset.rfl
  constant _ _ _ _ := rfl
  response _ _ := h
  cost := by simp

private theorem uniform_yes (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (closed : Closed R) (c : Cube b) (yes : ∀ w∈members c, R (criticalWord sign w)) : Uniform sign R c := by
  refine ⟨true,fun w hw => decide_eq_true (yes w hw),?_⟩
  intro w hw i hi
  apply decide_eq_true
  by_contra lost
  obtain ⟨v,apart,no⟩ := GroundReadoutGateCorruption.loss_neighbor sign R closed w i (yes w hw) lost
  apply no (yes v _)
  apply (mem_members c v).mpr
  intro j fixed
  have off : j≠i := fun eq => fixed (eq ▸ hi)
  exact (apart.2 j off).symm.trans (((mem_members c w).mp hw) j fixed)

private theorem zero_sites (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (c : Cube b) (empty : ¬ Nonempty (Fin b)) : Uniform sign R c := by
  refine ⟨decide (R (criticalWord sign c.base)),?_,?_⟩
  · intro w _
    have same : w=c.base := funext fun i => (empty ⟨i⟩).elim
    rw [same]
  · intro _ _ i _; exact (empty ⟨i⟩).elim

/-- The two Boolean ports in a rejection certificate concern at most two
currently free ternary coordinates. Matching those coordinates certifies
rejection both before and after a fault elsewhere. -/
private theorem rejected_child [Nonempty (Fin b)] (sign : Fin b→Bool) (R : Row b→Prop)
    [DecidablePred R] (closed : Closed R) (c : Cube b) (y : TernaryWord b) (hy : y∈members c)
    (no : ¬R (criticalWord sign y)) :
    ∃ A : Finset (Fin b), A⊆c.free ∧ A.card≤2 ∧ Uniform sign R (fix c A (digits A y)) := by
  obtain ⟨p,q,certificate⟩ := GroundReadoutPairProjection.rejection_pair R closed _ no
  let S : Finset (Fin b) := {p.1,q.1}
  let A := S ∩ c.free
  have sub : A⊆c.free := Finset.inter_subset_right
  have pS : p.1∈S := by simp [S]
  have qS : q.1∈S := by simp [S]
  let d := fix c A (digits A y)
  have eq (w : TernaryWord b) (hw : w∈members d) (i : Fin b) (hs : i∈S) : w i=y i := by
    obtain ⟨old,agree⟩ := (mem_fix c A sub _ w).mp ((mem_members d w).mp hw)
    by_cases h : i∈c.free
    · exact agree ⟨i,Finset.mem_inter.mpr ⟨hs,h⟩⟩
    · exact (old i h).trans (((mem_members c y).mp hy) i h).symm
  have same (w : TernaryWord b) (hw : w∈members d) (t : Fin b × Fin 3) (hs : t.1∈S) :
      criticalWord sign w t=criticalWord sign y t := by simp only [criticalWord,eq w hw t.1 hs]
  have outside (i : Fin b) (hi : i∈d.free) : i∉S := by
    obtain ⟨old,new⟩ := Finset.mem_sdiff.mp hi
    exact fun hs => new (Finset.mem_inter.mpr ⟨hs,old⟩)
  refine ⟨A,sub,(Finset.card_le_card (Finset.inter_subset_left : A⊆S)).trans Finset.card_le_two,
    false,?_,?_⟩
  · intro w hw
    apply decide_eq_false
    intro ok
    exact (certificate _ ok).elim (fun bad=>bad (same w hw p pS)) (fun bad=>bad (same w hw q qS))
  · intro w hw i hi
    apply decide_eq_false
    intro ok
    have away (t : Fin b × Fin 3) (hs : t.1∈S) : fault sign w i t=criticalWord sign y t := by
      have ne : t.1≠i := fun h=>outside i hi (h ▸ hs)
      simpa only [fault,if_neg ne] using same w hw t hs
    exact (certificate _ ok).elim (fun bad=>bad (away p pS)) (fun bad=>bad (away q qS))

private theorem splice_cost (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free)
    (small : A.card≤2) (target : ↥A→Fin 3) (cost : TernaryWord b→ℕ)
    (bound : ∀ q : ↥A→Fin 3, ∑ w∈members (fix c A q), cost w ≤
      2*(members (fix c A q)).card + if q=target then 0 else 18*(members (fix c A q)).card) :
    ∑ w∈members c, cost w ≤ 18*(members c).card := by
  let m := fun q : ↥A→Fin 3 => (members (fix c A q)).card
  have total : ∑ q, m q=(members c).card := by simpa [m] using sum_fix c A sub (fun _=>(1:ℕ))
  have cap : ∑ q, 18*m q=18*(members c).card := by rw [← Finset.mul_sum,total]
  have saved : (∑ q, if q=target then 0 else 18*m q)+18*m target=18*(members c).card := by
    calc
      _ = ∑ q, ((if q=target then 0 else 18*m q)+(if q=target then 18*m q else 0)) := by
        rw [Finset.sum_add_distrib]; simp
      _ = ∑ q, 18*m q := Finset.sum_congr rfl (fun q _=>by split <;> simp)
      _ = _ := cap
  have paid : 2*(members c).card≤18*m target := by
    have mass := one_ninth c A sub small target
    change (members c).card≤9*m target at mass
    omega
  calc
    _ = ∑ q : ↥A→Fin 3, ∑ w∈members (fix c A q), cost w := (sum_fix c A sub cost).symm
    _ ≤ ∑ q, (2*m q + if q=target then 0 else 18*m q) := Finset.sum_le_sum (fun q _ => bound q)
    _ ≤ _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,total]; omega

private def splice {sign : Fin b→Bool} {R : Row b→Prop} [DecidablePred R]
    (c : Cube b) (A : Finset (Fin b)) (sub : A⊆c.free) (small : A.card≤2)
    (target : ↥A→Fin 3) (r : ∀ q, Points sign R (fix c A q))
    (stop : ∀ w∈members (fix c A target), (r target).piece w=fix c A target) : Points sign R c := by
  let pc (w : TernaryWord b) := (r (digits A w)).piece w
  have here (w) (hw : w∈members c) : w∈members (fix c A (digits A w)) :=
    (mem_members ..).mpr (fix_digits c A sub w ((mem_members ..).mp hw))
  have labels (q) (w) (hw : w∈members (fix c A q)) : digits A w=q :=
    funext ((mem_fix c A sub q w).mp ((mem_members ..).mp hw)).2
  have value (q) (w) (hw : w∈members (fix c A q)) : pc w=(r q).piece w :=
    congrArg (fun vals => (r vals).piece w) (labels q w hw)
  refine ⟨pc,fun w hw=>(r _).belongs w (here w hw),?_,?_,?_,fun w hw=>(r _).response w (here w hw),?_⟩
  · intro w hw v hv
    have inChild := (r _).inside w (here w hw) hv
    exact (mem_members c v).mpr (((mem_fix c A sub _ v).mp ((mem_members ..).mp inChild)).1)
  · intro w hw
    exact ((r _).free_subset w (here w hw)).trans Finset.sdiff_subset
  · intro w hw v hv
    have hv' := (r _).inside w (here w hw) hv
    exact (value _ v hv').trans ((r _).constant w (here w hw) v hv)
  · apply splice_cost c A sub small target
    intro q
    let child := fix c A q
    have first : c.free.card = child.free.card+A.card := (Finset.card_sdiff_add_card_eq_card sub).symm
    have add : (∑ w∈members child, (c.free.card-(pc w).free.card)) =
        ∑ w∈members child, (A.card+(child.free.card-((r q).piece w).free.card)) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [value q w hw]
      have smaller := Finset.card_le_card ((r q).free_subset w hw)
      change ((r q).piece w).free.card≤child.free.card at smaller
      omega
    rw [add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have firstCost : (members child).card*A.card≤2*(members child).card := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (members child).card small
    apply Nat.add_le_add firstCost
    by_cases isTarget : q=target
    · subst q
      simp only [if_true]
      exact (Finset.sum_eq_zero (fun w hw=>by rw [stop w hw]; exact Nat.sub_self _)).le
    · rw [if_neg isTarget]; exact (r q).cost

private theorem exists_points (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (closed : Closed R) (c : Cube b) : Nonempty (Points sign R c) := by
  classical
  generalize stage : c.free.card = n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases all : ∀ w∈members c, R (criticalWord sign w)
    · exact ⟨terminal c (uniform_yes sign R closed c all)⟩
    by_cases sites : Nonempty (Fin b)
    · letI : Nonempty (Fin b) := sites
      push_neg at all
      obtain ⟨y,hy,no⟩ := all
      obtain ⟨A,sub,small,done⟩ := rejected_child sign R closed c y hy no
      let target := digits A y
      by_cases active : A.Nonempty
      · let r (q : ↥A→Fin 3) : Points sign R (fix c A q) := if eq : q=target then
          terminal (fix c A q) (eq ▸ done) else
          Classical.choice (ih _ ((fix_lt c A sub active q).trans_eq stage) _ rfl)
        exact ⟨splice c A sub small target r (fun w _ => by simp [r,terminal])⟩
      · obtain rfl : A=∅ := Finset.not_nonempty_iff_eq_empty.mp active
        obtain ⟨t,law,lawFault⟩ := done
        have eq (w : TernaryWord b) (hw : w∈members c) : w∈members (fix c ∅ (digits ∅ y)) :=
          (mem_members ..).mpr ((mem_fix c ∅ sub _ w).mpr ⟨(mem_members ..).mp hw,by simp⟩)
        exact ⟨terminal c ⟨t,fun w hw => law w (eq w hw),fun w hw i hi =>
          lawFault w (eq w hw) i (by simpa [fix] using hi)⟩⟩
    · exact ⟨terminal c (zero_sites sign R c sites)⟩

/-- Every single observation has a partition with mean revelation cost at
most eighteen ternary coordinates, with no dependence on the cube size. -/
noncomputable def resolvePoints (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (closed : Closed R) (c : Cube b) : Points sign R c :=
  Classical.choice (exists_points sign R closed c)

noncomputable def resolve (sign : Fin b→Bool) (R : Row b→Prop) [DecidablePred R]
    (closed : Closed R) (c : Cube b) : Resolution sign R c :=
  (resolvePoints sign R closed c).toResolution

end PhysicalPnp.GroundReadoutGateResolution
