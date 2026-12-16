import ReadingOtherCopies

/- Covering by local tests, and finding a short determining assignment
   even when its coordinates are unknown. The bounds on locality and
   certificate size in the application are separate hypotheses. -/
namespace LocalRepairLists
open ReadingOtherCopies Finset
variable {V : Type} [DecidableEq V]

def agrees (D : Finset V) (w v : Word V) := ∀ i ∈ D, w i = v i

/-- On a failed input, the bits read by a single violated test suffice. -/
def localized (S : Finset (Word V)) (t : ℕ) :=
  ∀ w ∉ S, ∃ D : Finset V, #D ≤ t ∧ ∀ v ∈ S, ¬agrees D v w

/-- One repair works on every input in a slice fixing at most t*h bits.
    Repeated success sets may be identified before taking the count. -/
theorem slice [Fintype V] {t b h : ℕ} (A : Finset (Finset (Word V)))
    (nz : 0 < t) (pad : t ≤ b) (size : b + t*h = Fintype.card V)
    (cover : ∀ w, ∃ T ∈ A, w ∈ T) (check : ∀ T ∈ A, localized T t)
    (short : #A * (2^t-1)^h < (2^t)^h) :
    ∃ S ∈ A, ∃ w : Word V, ∃ C : Finset V, #C ≤ t*h ∧ ∀ v, agrees C v w → v ∈ S := by
  classical
  by_contra no
  apply (Nat.not_le_of_lt short)
  apply price (b:=b) nz h A cover _ size.le
  intro S hS T sub non B big fx
  obtain ⟨x,hx⟩ := non
  have small : #(univ \ B) ≤ t*h := by
    rw [card_sdiff (subset_univ _), card_univ]
    omega
  have bad : ∃ y : Word V, agrees (univ \ B) y x ∧ y ∉ S := by
    by_contra none
    apply no
    refine ⟨S,hS,x,univ \ B,small,?_⟩
    intro y hy
    by_contra hn
    exact none ⟨y,hy,hn⟩
  obtain ⟨y,same,hy⟩ := bad
  obtain ⟨D,hd,forbid⟩ := check S hS y hy
  obtain ⟨E,sup,hB,len⟩ := exists_subsuperset_card_eq (show D ∩ B ⊆ B from inter_subset_right)
    ((card_le_card inter_subset_left).trans hd) (pad.trans big.le)
  refine ⟨E,hB,len,?_⟩
  have miss : seen E y ∉ T.image (seen E) := by
    intro mem
    obtain ⟨v,hv,eq⟩ := mem_image.mp mem
    apply forbid v (sub hv)
    intro i hi
    by_cases inside : i ∈ B
    · exact congrFun eq ⟨i,sup (mem_inter.mpr ⟨hi,inside⟩)⟩
    · exact (fx v hv x hx i inside).trans (same i (mem_sdiff.mpr ⟨mem_univ _,inside⟩)).symm
  have ne : T.image (seen E) ≠ univ := fun eq => miss (eq.symm ▸ mem_univ _)
  have lt := (card_lt_iff_ne_univ _).mpr ne
  simpa [Fintype.card_fun,len] using lt

variable {I : Type} (output : Word V → I → Bool) (reads : I → Finset V)

def settled (P : Finset V) (w : Word V) :=
  ∀ v, agrees P v w → output v = output w

def pending (P : Finset V) (w : Word V) (i : I) :=
  ∃ x y : Word V, agrees P x w ∧ agrees P y w ∧ output x i ≠ output y i

/-- The search accepts an output if a branch reaches a leaf producing it.
    At each split, any unresolved table can be picked as the first one. -/
def retained (target : I → Bool) : ℕ → Finset V → Word V → Prop
  | 0, P, w => settled output P w ∧ output w = target
  | k+1, P, w =>
    (settled output P w ∧ output w = target) ∨
    (¬settled output P w ∧ ∀ i, pending output P w i →
      ∃ j ∈ reads i, j ∉ P ∧ ∃ bit : Bool,
        retained target k (insert j P) (fun a => if a = j then bit else w a))

omit [DecidableEq V] in
theorem hasPending {P : Finset V} {w : Word V} (h : ¬settled output P w) :
    ∃ i, pending output P w i := by
  by_contra none
  apply h
  intro v eq
  funext i
  by_contra diff
  exact none ⟨i,v,w,eq,(fun _ _ => rfl),diff⟩

/-- A short certificate gives a successful branch without first supplying
    its support. Old letters at unseen positions can initially be arbitrary. -/
theorem recover (locality : ∀ i v x, agrees (reads i) v x → output v i = output x i)
    {C : Finset V} {z : Word V} (cert : settled output C z)
    (k : ℕ) (P : Finset V) (w : Word V) (sub : P ⊆ C) (eq : agrees P w z)
    (budget : #C ≤ #P+k) : retained output reads (output z) k P w := by
  induction k generalizing P w with
  | zero =>
    have e := eq_of_subset_of_card_le sub (by omega)
    subst P
    refine ⟨?_,cert w eq⟩
    intro v hv
    exact (cert v (fun a ha => (hv a ha).trans (eq a ha))).trans (cert w eq).symm
  | succ k ih =>
    rw [retained]
    by_cases done : settled output P w
    · exact Or.inl ⟨done,(done z (fun a ha => (eq a ha).symm)).symm⟩
    refine Or.inr ⟨done,?_⟩
    intro i h
    have hit : ∃ j ∈ reads i, j ∈ C ∧ j ∉ P := by
      by_contra none
      have force : ∀ v, agrees P v w → output v i = output z i := by
        intro v agree
        let y := fun a => if a ∈ C then z a else v a
        have matchC : agrees C y z := by
          intro a ha
          simp [y,ha]
        have matchR : agrees (reads i) v y := by
          intro a ha
          by_cases hc : a ∈ C
          · have hp : a ∈ P := by
              by_contra missing
              exact none ⟨a,ha,hc,missing⟩
            simpa only [y,if_pos hc] using (agree a hp).trans (eq a hp)
          · simp [y,hc]
        exact (locality i v y matchR).trans (congrFun (cert y matchC) i)
      obtain ⟨x,y,hx,hy,diff⟩ := h
      exact diff ((force x hx).trans (force y hy).symm)
    obtain ⟨j,hj,hc,hp⟩ := hit
    refine ⟨j,hj,hp,z j,?_⟩
    apply ih
    · exact insert_subset hc sub
    · intro a ha
      rcases mem_insert.mp ha with rfl | pa
      · simp
      · have neq : a ≠ j := by
          intro e
          exact hp (e ▸ pa)
        simpa only [if_neg neq] using eq a pa
    · rw [card_insert_of_not_mem hp]
      omega

#print axioms slice
#print axioms hasPending
#print axioms recover
end LocalRepairLists
