import PhysicalPnp.ClauseWalshStarOrder

/-! Ordering changes the storage needed at an exact one-way cut of the star's
syndrome test. These counts use the actual prefix and suffix column maps and
hold for every target, including arbitrary changes of the preferred outcome. -/

namespace PhysicalPnp.ClauseWalshStarOrder

open ParityCutRank (Space)

/-- An arbitrary assignment indexed in either order. Its inverse permutation
is used here to prove attainability of concrete prefixes and suffixes. -/
noncomputable def write (o : Order) (h : ZMod 2) (l p : Space b) (j : Fin (2*b+1)) : ZMod 2 :=
  match (slotEquiv b o).symm j with
  | none => h
  | some (i,false) => l i
  | some (i,true) => p i

@[simp] theorem write_hub (o : Order) (h : ZMod 2) (l p : Space b) : write o h l p (slot o none)=h := by
  unfold write
  change (match (slotEquiv b o).symm ((slotEquiv b o) none) with | none=>h | some (i,false)=>l i | some (i,true)=>p i)=_
  rw [Equiv.symm_apply_apply]

@[simp] theorem write_leaf (o : Order) (h : ZMod 2) (l p : Space b) (i : Fin b) :
    write o h l p (slot o (some (i,false)))=l i := by
  unfold write
  change (match (slotEquiv b o).symm ((slotEquiv b o) (some (i,false))) with | none=>h | some (j,false)=>l j | some (j,true)=>p j)=_
  rw [Equiv.symm_apply_apply]

@[simp] theorem write_pair (o : Order) (h : ZMod 2) (l p : Space b) (i : Fin b) :
    write o h l p (slot o (some (i,true)))=p i := by
  unfold write
  change (match (slotEquiv b o).symm ((slotEquiv b o) (some (i,true))) with | none=>h | some (j,false)=>l j | some (j,true)=>p j)=_
  rw [Equiv.symm_apply_apply]

/-- After all separated leaves, any b-bit partial syndrome can be supplied
on the left and individually tested by a completing right-hand suffix. -/
theorem separated_live (b : ℕ) (target : Space b) : live .separated (b+1) target=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro s
  apply (ParityCutStates.mem_live ..).mpr
  constructor
  · refine ⟨write .separated 0 s 0,?_⟩
    funext i
    have leaf : i.val+1<b+1 := by omega
    have outside : ¬b+i.val+1<b+1 := by omega
    simp [left_value,offset,leaf,outside]
  · refine ⟨write .separated 0 0 (target-s),?_⟩
    funext i
    have outside : ¬b+1 ≤ i.val+1 := by have := i.isLt; omega
    have pair : b+1≤b+i.val+1 := by omega
    simp [right_value,offset,outside,pair]

theorem separated_count (b : ℕ) (target : Space b) : (live .separated (b+1) target).card=2^b := by
  rw [separated_live]
  simp [Fintype.card_fun,ZMod.card]

/-- A finite message alphabet allows arbitrary encoders/decoders on the two
sides. A distinct message per binary word is necessary on this fixed cut. -/
theorem separated_memory (b : ℕ) (target : Space b) {M : Type*} [Fintype M]
    (send : Space (2*b+1)→M) (read : M→Space (2*b+1)→Bool)
    (exactTest : ∀ p s,read (send p) s=true ↔ left .separated (b+1) p=right .separated (b+1) target s) :
    2^b≤Fintype.card M := by
  have h := ParityCutStates.memory_lower _ _ send read exactTest
  rw [ParityCutStates.message_count] at h
  exact (separated_count b target) ▸ (Nat.le_add_right ..).trans h

def shape (d : ℕ) (target : Space b) (bits : ZMod 2 × ZMod 2) : Space b := fun i=>
  if 2*i.val+2<d then target i else if 2*i.val+1<d then bits.2 else bits.1

/-- The free values are the hub contribution on untouched arms and, at
most, the one partial arm between its leaf and pair records. -/
theorem grouped_shape (d : ℕ) (target s : Space b) (hit : s∈live .grouped d target) :
    ∃ bits,shape d target bits=s := by
  obtain ⟨⟨x,l⟩,⟨y,r⟩⟩ := (ParityCutStates.mem_live ..).mp hit
  let edge := fun i : Fin b=>2*i.val+1<d ∧ ¬2*i.val+2<d
  have shared : ∃ z : ZMod 2,∀ i,edge i→z=s i := by
    by_cases openArm : ∃ i,edge i
    · obtain ⟨j,hj⟩ := openArm
      refine ⟨s j,fun i hi=>congrArg s (Fin.ext ?_)⟩
      dsimp [edge] at hi hj
      omega
    · exact ⟨0,fun i hi=>(openArm ⟨i,hi⟩).elim⟩
  obtain ⟨z,hz⟩ := shared
  refine ⟨(if 0<d then x (slot .grouped none) else 0,z),?_⟩
  funext i
  by_cases done : 2*i.val+2<d
  · have past : ¬d≤2*i.val+1 := by omega
    have past' : ¬d≤2*i.val+2 := by omega
    have begun : ¬d≤0 := by omega
    have e := congrFun r i
    simpa [shape,done,right_value,offset,past,past',begun] using e
  · by_cases split : 2*i.val+1<d
    · simpa [shape,done,split] using hz i ⟨split,done⟩
    · have e := congrFun l i
      simpa [shape,done,split,left_value,offset] using e

theorem grouped_count (d : ℕ) (target : Space b) : (live .grouped d target).card≤4 := by
  have sub : live .grouped d target⊆Finset.univ.image (shape d target) := by
    intro s hs
    obtain ⟨z,hz⟩ := grouped_shape d target s hs
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,hz⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [Fintype.card_prod,ZMod.card] using bound

/-- One additional message suffices when an impossible prefix must be
explicitly rejected, including on grouped cuts with four live syndromes. -/
theorem grouped_messages (d : ℕ) (target : Space b) :
    (ParityCutStates.messages (left .grouped d) (right .grouped d target)).card≤5 := by
  rw [ParityCutStates.message_count]
  have width := grouped_count d target
  change (live .grouped d target).card+_≤5
  split <;> omega

theorem grouped_total (b : ℕ) (target : Space b) :
    (∑ d : Fin (2*b+2),(live .grouped d.val target).card)≤4*(2*b+2) := by
  have cap := Finset.sum_le_sum (s:=Finset.univ) (fun d _=>grouped_count (d : Fin (2*b+2)).val target)
  simpa [Nat.mul_comm] using cap

/-- Once the hub has been read every shape is realized. A processed leaf can
compensate for the common hub contribution, and every unfinished arm still
has its own independently adjustable pair contribution. -/
theorem shape_live (d : ℕ) (begun : 0<d) (target : Space b) (bits : ZMod 2 × ZMod 2) :
    shape d target bits∈live .grouped d target := by
  let u := shape d target bits
  apply (ParityCutStates.mem_live ..).mpr
  constructor
  · refine ⟨write .grouped bits.1 (fun i=>u i-bits.1) 0,?_⟩
    funext i
    rw [left_value]
    by_cases leaf : 2*i.val+1<d
    · simp [offset,begun,leaf,u]
    · have still : ¬2*i.val+2<d := by omega
      simp [shape,offset,begun,leaf,still]
  · refine ⟨write .grouped 0 0 (target-u),?_⟩
    funext i
    rw [right_value]
    have started : ¬d≤0 := by omega
    by_cases done : 2*i.val+2<d
    · have l : ¬d≤2*i.val+1 := by omega
      have p : ¬d≤2*i.val+2 := by omega
      simp [shape,offset,started,done,l,p]
    · have p : d≤2*i.val+2 := by omega
      simp [offset,started,p,u]

/-- The bound of four is attained immediately after the first leaf whenever
a second arm remains untouched. Both independent message bits are observable. -/
theorem grouped_peak (b : ℕ) (h : 2≤b) (target : Space b) :
    (live .grouped 2 target).card=4 := by
  have injective : Function.Injective (shape 2 target) := by
    intro a c eq
    let i : Fin b := ⟨0,by omega⟩
    let j : Fin b := ⟨1,by omega⟩
    exact Prod.ext (by simpa [shape,j] using congrFun eq j) (by simpa [shape,i] using congrFun eq i)
  have sub : Finset.univ.image (shape 2 target)⊆live .grouped 2 target := by
    intro s mem
    obtain ⟨bits,_,rfl⟩ := Finset.mem_image.mp mem
    exact shape_live 2 (by decide) target bits
  have lb := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective] at lb
  exact (grouped_count _ _).antisymm (by simpa [Fintype.card_prod,ZMod.card] using lb)

end PhysicalPnp.ClauseWalshStarOrder
