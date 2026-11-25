import PhysicalPnp.WiringRectangularBase

/-! Conservation separately within three classes yields exact verdicts for the
rectangular wiring. The conservation proof applies to arbitrary public class
labels and to any permutations with the specified action on classes. -/
namespace PhysicalPnp.WiringRectangular

open SharingCircle

/-- A wiring permutation acts on a public three-class partition by an additive shift. -/
def Moves (tag : Fin n → Fin 3) (d : Fin 3) (p : Order n) : Prop :=
  ∀ i, tag (p i)=tag i+d

def residue (i : Fin n) : Fin 3 := (i.val : Fin 3)

theorem respects_iff (d : ℕ) (p : Order n) : Respects d p ↔ Moves residue (d : Fin 3) p := by
  simp only [Respects,Moves,residue,Fin.ext_iff,Fin.val_natCast,Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod]

/-- Unnormalized weight in one labeled class. -/
def classSum (tag : Fin n → Fin 3) (r : Fin 3) (f : Fin n → ℕ) :=
  ∑ i, if tag i=r then f i else 0

theorem class_move (tag : Fin n → Fin 3) (p : Order n) (d : Fin 3) (move : Moves tag d p)
    (r : Fin 3) (f : Fin n → ℕ) :
    classSum tag r (fun i=>f (p i))=classSum tag (r+d) f := by
  unfold classSum
  rw [←Equiv.sum_comp p (fun j=>if tag j=r+d then f j else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [move i,add_left_inj]

private theorem class_add (tag : Fin n → Fin 3) (r : Fin 3) (f g : Fin n→ℕ) :
    classSum tag r f+classSum tag r g=classSum tag r (fun i=>f i+g i) := by
  unfold classSum;rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by by_cases h:tag i=r <;> simp [h])

theorem class_total (tag : Fin n→Fin 3) (f : Fin n→ℕ) :
    classSum tag 0 f+classSum tag 1 f+classSum tag 2 f=∑i,f i := by
  unfold classSum
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize tag i=s
  fin_cases s <;> simp

/-- Summing the actual exact-one equations with multiplicities in each
of the three classes. No assumption about their sizes is needed. -/
theorem class_balance (tag : Fin n→Fin 3) (e σ : Order n) (u v : Fin 3)
    (he : Moves tag u e) (hs : Moves tag v σ) (x : Fin n→Bool) (ok : Reduced e σ x) (r : Fin 3) :
    classSum tag r (fun i=>(x i).toNat)+classSum tag (r+u) (fun i=>(x i).toNat)+
        classSum tag (r+v) (fun i=>(x i).toNat)=classSum tag r (fun _=>1) := by
  rw [←class_move tag e u he r _,←class_move tag σ v hs r _,class_add,class_add]
  exact congrArg (classSum tag r) (funext ok)

theorem class_size (tag : Fin n→Fin 3) (e : Order n) (he : Moves tag 1 e) (r : Fin 3) :
    classSum tag r (fun _=>1)=n/3 := by
  let size (u : Fin 3) := classSum tag u (fun _=>1)
  have s01 : size 0=size 1 := class_move tag e 1 he 0 (fun _=>1)
  have s12 : size 1=size 2 := class_move tag e 1 he 1 (fun _=>1)
  have total : size 0+size 1+size 2=n := by simpa [size] using class_total tag (fun _=>1)
  change size r=_
  fin_cases r
  · change size 0=n/3;omega
  · change size 1=n/3;omega
  · change size 2=n/3;omega

/-- In class r, the two within-class ports count its true bits twice, and
the successor port counts every true bit in r+1 once. -/
theorem stationary_counts (tag : Fin n→Fin 3) (e σ : Order n) (he : Moves tag 1 e)
    (hs : Moves tag 0 σ) (x : Fin n→Bool) (ok : Reduced e σ x) (r : Fin 3) :
    2*classSum tag r (fun i=>(x i).toNat)+classSum tag (r+1) (fun i=>(x i).toNat)=n/3 := by
  have sums := class_balance tag e σ 1 0 he hs x ok r
  rw [add_zero,class_size tag e he r] at sums
  omega

theorem class_model (tag : Fin n→Fin 3) (e σ : Order n) (he : Moves tag 1 e) (hs : Moves tag 2 σ) :
    Reduced e σ (fun i=>decide (tag i=0)) := by
  intro i
  simp only [he i,hs i]
  generalize tag i=r
  fin_cases r <;> decide

/-- Each true class count is equal in the stationary-copy case. Consequently
the total number of stations is divisible by nine, a strictly stronger
necessary condition than global exact-one conservation. -/
theorem tag_nine_dvd (tag : Fin n→Fin 3) (e σ : Order n) (he : Moves tag 1 e) (hs : Moves tag 0 σ)
    (x : Fin n→Bool) (ok : Reduced e σ x) : 9∣n := by
  let pop (r : Fin 3) := classSum tag r (fun i=>(x i).toNat)
  have row0 : 2*pop 0+pop 1=n/3 := stationary_counts tag e σ he hs x ok 0
  have row1 : 2*pop 1+pop 2=n/3 := stationary_counts tag e σ he hs x ok 1
  have row2 : 2*pop 2+pop 0=n/3 := stationary_counts tag e σ he hs x ok 2
  have complete : pop 0+pop 1+pop 2=∑i,(x i).toNat := class_total tag _
  have global := conservation e σ x ok
  exact ⟨pop 0,by omega⟩

theorem positive (e σ : Order n) (he : Respects 1 e) (hs : Respects 2 σ) :
    HistoryCNF.BinarySAT (word e σ) :=
  (word_iff e σ).mpr ⟨_,class_model residue e σ ((respects_iff 1 e).mp he) ((respects_iff 2 σ).mp hs)⟩

theorem negative (e σ : Order n) (he : Respects 1 e) (hs : Respects 0 σ) (short : ¬9∣n) :
    ¬HistoryCNF.BinarySAT (word e σ) := by
  intro model
  obtain ⟨x,ok⟩:=(word_iff e σ).mp model
  exact short (tag_nine_dvd residue e σ ((respects_iff 1 e).mp he) ((respects_iff 0 σ).mp hs) x ok)

/-- Every pair of the serialized rectangular controls has opposite verdicts. -/
theorem file_iff (j : ℕ) (b : Bool) : HistoryCNF.BinarySAT (file j b) ↔ b=true := by
  have rot_ok := respects_rot (count j) (count_three j)
  cases b
  · have bad := negative _ _ rot_ok (respects_stride (count j) (height j) 0 (count_three j) (by dsimp [height];omega))
        (count_not_nine j)
    simpa only [file,Bool.false_eq_true,not_false_eq_true,if_false,iff_false] using bad
  · have good := positive _ _ rot_ok (respects_stride (count j) (width j) 2 (count_three j) (by dsimp [width];omega))
    simpa only [file,if_true,iff_true] using good

end PhysicalPnp.WiringRectangular
