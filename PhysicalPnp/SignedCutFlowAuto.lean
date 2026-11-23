import PhysicalPnp.SignedCutFlowCover

/-! Removing the cover advice. Greedily take both endpoints of every
still-uncovered negative record. The selected records are vertex disjoint,
so the resulting list has at most twice the length of any valid cover. -/
namespace PhysicalPnp.SignedCutFlow

structure Greedy (n : ℕ) where
  vertices : List (Fin n)
  work : ℕ

def freshPair (G : Signed n m) (e : Fin m) (l : List (Fin n)) : Prop :=
  G.negative e = true ∧ G.left e ∉ l ∧ G.right e ∉ l

instance (G : Signed n m) (e : Fin m) (l : List (Fin n)) : Decidable (freshPair G e l) := by
  unfold freshPair
  infer_instance

def takeEdge (G : Signed n m) (e : Fin m) (prev : Greedy n) : Greedy n :=
  ⟨if freshPair G e prev.vertices then G.left e :: G.right e :: prev.vertices else prev.vertices,
    prev.work + 4*(prev.vertices.length+1)⟩

def greedyOn (G : Signed n m) : List (Fin m) → Greedy n
  | [] => ⟨[], 0⟩
  | e::es => takeEdge G e (greedyOn G es)

private theorem keep (G : Signed n m) (e : Fin m) (p : Greedy n) {v} (h : v ∈ p.vertices) :
    v ∈ (takeEdge G e p).vertices := by
  by_cases ok : freshPair G e p.vertices <;> simp [takeEdge, ok, h]

theorem greedy_covers (G : Signed n m) (es : List (Fin m)) : ∀ e ∈ es, G.negative e = true →
    G.left e ∈ (greedyOn G es).vertices ∨ G.right e ∈ (greedyOn G es).vertices := by
  induction es with
  | nil => simp
  | cons a es ih =>
    intro e mem negative
    rcases List.mem_cons.mp mem with eq|inner
    · subst e
      by_cases ok : freshPair G a (greedyOn G es).vertices
      · simp [greedyOn, takeEdge, ok]
      · by_cases member : G.left a ∈ (greedyOn G es).vertices
        · exact Or.inl (keep _ _ _ member)
        · have right : G.right a ∈ (greedyOn G es).vertices := by
            by_contra h
            exact ok ⟨negative, member, h⟩
          exact Or.inr (keep _ _ _ right)
    · exact (ih e inner negative).imp (keep _ _ _) (keep _ _ _)

theorem greedy_budget (G : Signed n m) (es : List (Fin m)) :
    (greedyOn G es).vertices.length ≤ 2*es.length ∧ (greedyOn G es).work ≤ 8*(es.length+1)^2 := by
  induction es with
  | nil => simp [greedyOn]
  | cons e es ih =>
    obtain ⟨size, work⟩ := ih
    constructor
    · by_cases ok : freshPair G e (greedyOn G es).vertices <;> simp [greedyOn, takeEdge, ok] <;> omega
    · change (greedyOn G es).work + 4*((greedyOn G es).vertices.length+1) ≤ 8*(es.length+1+1)^2
      nlinarith

private theorem count_hit {l r : Fin n} {old : List (Fin n)} {C : Finset (Fin n)}
    (left : l ∉ old) (right : r ∉ old) (hit : l ∈ C ∨ r ∈ C) :
    (C ∩ old.toFinset).card + 1 ≤ (C ∩ (l::r::old).toFinset).card := by
  obtain ⟨v, inside, fresh, added⟩ : ∃ v, v ∈ C ∧ v ∉ old ∧ v ∈ l::r::old := by
    rcases hit with h|h
    · exact ⟨l, h, left, List.mem_cons_self⟩
    · exact ⟨r, h, right, by simp⟩
  have sub : insert v (C ∩ old.toFinset) ⊆ C ∩ (l::r::old).toFinset := by
    intro u hu
    rcases Finset.mem_insert.mp hu with eq|h
    · subst u
      exact Finset.mem_inter.mpr ⟨inside, List.mem_toFinset.mpr added⟩
    · obtain ⟨inC, inOld⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨inC, by simp [List.mem_toFinset.mp inOld]⟩
  have bound := Finset.card_le_card sub
  simpa [Finset.card_insert_of_not_mem (show v ∉ C ∩ old.toFinset by simp [fresh])] using bound

theorem greedy_charge (G : Signed n m) (es : List (Fin m)) (C : Finset (Fin n))
    (cover : ∀ e, G.negative e = true → G.left e ∈ C ∨ G.right e ∈ C) :
    (greedyOn G es).vertices.length ≤ 2*(C ∩ (greedyOn G es).vertices.toFinset).card := by
  induction es with
  | nil => simp [greedyOn]
  | cons e es ih =>
    by_cases ok : freshPair G e (greedyOn G es).vertices
    · have h := count_hit ok.2.1 ok.2.2 (cover e ok.1)
      simp only [greedyOn, takeEdge, if_pos ok, List.length_cons]
      omega
    · simpa only [greedyOn, takeEdge, if_neg ok] using ih

def greedy (G : Signed n m) := greedyOn G (List.finRange m)

def listVector (l : List A) : Vector A l.length := ⟨l.toArray, by simp⟩

private theorem listed (l : List A) (v : A) : (∃ i, read (listVector l) i = v) ↔ v ∈ l := by
  simpa only [read, listVector, List.getElem_toArray, List.get_eq_getElem] using
    (List.mem_iff_get (a := v) (l := l)).symm

def autoCover (G : Signed n m) := listVector (greedy G).vertices

theorem auto_covers (G : Signed n m) : Covers G (autoCover G) := by
  rw [covers_iff]
  intro e negative
  simp only [autoCover, listed]
  exact greedy_covers G _ e (List.mem_finRange e) negative

theorem auto_size (G : Signed n m) (C : Vector (Fin n) k) (cover : Covers G C) :
    (greedy G).vertices.length ≤ 2*k := by
  let picks := Finset.univ.image (read C)
  have covers (e : Fin m) (neg : G.negative e = true) : G.left e ∈ picks ∨ G.right e ∈ picks := by
    obtain ⟨i, h⟩ | ⟨i, h⟩ := (covers_iff _ _).mp cover e neg
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have bound := greedy_charge G (List.finRange m) picks covers
  have size : picks.card ≤ k := by simpa [picks] using
    (Finset.card_image_le (f := read C) (s := Finset.univ))
  exact bound.trans (Nat.mul_le_mul_left 2 ((Finset.card_le_card Finset.inter_subset_left).trans size))

private def automaticOn (G : Signed n m) : Report n :=
  let p := greedy G
  let best := optimize G (listVector p.vertices)
  {best with work := best.work+p.work}

def automatic (G : Signed n m) := automaticOn (freeze G)

theorem automatic_optimum (G : Signed n m) :
    SignedCut.energy G (automatic G).choice.spin = (automatic G).choice.value ∧
      ∀ x, (automatic G).choice.value ≤ SignedCut.energy G x := by
  rw [automatic, freeze_eq]
  simpa only [automaticOn, autoCover] using
    And.intro (optimum_attained G _ (auto_covers G)) (optimum_le G _ (auto_covers G))

theorem automatic_calls (G : Signed n m) (C : Vector (Fin n) k) (cover : Covers G C) :
    (automatic G).calls ≤ 4^k := by
  rw [automatic, freeze_eq]
  simp only [automaticOn, (counts G _).1]
  calc
    2^(greedy G).vertices.length ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (auto_size _ _ cover)
    _ = 4^k := by rw [pow_mul]; rfl

theorem automatic_log_work (G : Signed n m) (C : Vector (Fin n) k) (cover : Covers G C)
    {U d : ℕ} (pos : U ≠ 0) (small : k ≤ d*Nat.log 2 U) :
    (automatic G).work ≤ 8*(m+1)^2 + preparation n m (2*m) +
      U^(2*d)*(branchSetup n m (2*m) + flowBound (n+2) (m*2) + 1) := by
  have size := auto_size G C cover
  have hlog : (greedy G).vertices.length ≤ (2*d)*Nat.log 2 U := by
    simpa only [Nat.mul_assoc] using size.trans (Nat.mul_le_mul_left 2 small)
  have budget := logarithmic_work G (autoCover G) pos hlog
  obtain ⟨len, cost⟩ : (greedy G).vertices.length ≤ 2*m ∧ (greedy G).work ≤ 8*(m+1)^2 := by
    simpa only [greedy, List.length_finRange] using greedy_budget G (List.finRange m)
  have prep : preparation n m (greedy G).vertices.length ≤ preparation n m (2*m) := by
    unfold preparation; gcongr
  have setup : branchSetup n m (greedy G).vertices.length ≤ branchSetup n m (2*m) := by
    unfold branchSetup; gcongr
  have compare := Nat.mul_le_mul_left (U^(2*d))
    (Nat.add_le_add_right (Nat.add_le_add_right setup (flowBound (n+2) (m*2))) 1)
  rw [automatic, freeze_eq]
  change (optimize G (autoCover G)).work + (greedy G).work ≤ _
  omega

structure Test (n : ℕ) where
  witness : Option (Side n)
  calls : ℕ
  work : ℕ

def test (G : Signed n m) (x : Side n) : Test n :=
  let out := automatic (relative G x)
  ⟨if out.choice.value < SignedCut.energy G x then some out.choice.spin else none,
    out.calls, out.work+8*(m+1)⟩

def findNegative (G : Signed n m) (x : Side n) := (test G x).witness

theorem findNegative_spec (G : Signed n m) (x : Side n) :
    (∀ S, findNegative G x = some S → SignedCut.weight G x S < 0) ∧
      (findNegative G x = none ↔ ∀ S, 0 ≤ SignedCut.weight G x S) := by
  have same : findNegative G x = negativeCut G x (autoCover (relative G x)) := by
    unfold findNegative test
    rw [automatic, freeze_eq]
    rfl
  rw [same]
  exact negativeCut_spec _ _ _ (auto_covers _)

/-- On an input with n listed vertices and m unit records, a logarithmic
broken-bond cover implies a single polynomial bound for the automatic
witness-producing test. The algorithm takes only the records and reference. -/
theorem test_polynomial (G : Signed n m) (x : Side n) (C : Vector (Fin n) k)
    (cover : Covers (relative G x) C) {d : ℕ} (small : k ≤ d*Nat.log 2 (n+m+2)) :
    (test G x).work ≤ 576*(n+m+2)^(2*d+3) := by
  let U := n+m+2
  have prep : 8*(m+1)^2 + preparation n m (2*m) + 8*(m+1) ≤ 64*U^3 := by
    dsimp [preparation, U]
    ring_nf
    omega
  have per : branchSetup n m (2*m) + flowBound (n+2) (m*2) + 1 ≤ 512*U^3 := by
    dsimp [branchSetup, flowBound, U]
    ring_nf
    omega
  have pos : 0 < U := by dsimp [U]; omega
  have total := automatic_log_work (relative G x) C cover pos.ne' (d := d) small
  have charge := Nat.mul_le_mul_left (U^(2*d)) per
  have backed : 64*U^3 ≤ U^(2*d)*(64*U^3) := Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)
  calc
    (test G x).work ≤ 64*U^3 + U^(2*d)*(512*U^3) := by
      change (automatic (relative G x)).work+8*(m+1) ≤ _
      omega
    _ ≤ U^(2*d)*(64*U^3) + U^(2*d)*(512*U^3) := Nat.add_le_add_right backed _
    _ = 576*(n+m+2)^(2*d+3) := by rw [pow_add]; dsimp only [U]; ring

/-- Raw input entry points with constant-time vector access to numbered
signed unit records and reference bits. -/
def signedRecords (records : Vector (IsingListPatch.Record n) m) : Signed n m :=
  ⟨fun i => (read records i).left, fun i => (read records i).right, fun i => (read records i).negative⟩

def findOnRecords (records : Vector (IsingListPatch.Record n) m) (reference : Vector Bool n) :=
  findNegative (signedRecords records) (read reference)

theorem records_spec (records : Vector (IsingListPatch.Record n) m) (x : Vector Bool n) :
    (∀ S, findOnRecords records x = some S → SignedCut.weight (signedRecords records) (read x) S < 0) ∧
      (findOnRecords records x = none ↔ ∀ S, 0 ≤ SignedCut.weight (signedRecords records) (read x) S) :=
  findNegative_spec _ _

section Controls

/-- The first augmentation uses 1→2; the second reverses that record.
The final two units are sent through disjoint paths. -/
theorem cancellation_control :
    let G : Digraph 4 5 := ofRecords #v[(0,1),(1,2),(2,3),(0,2),(1,3)]
    let out := solve G 0 3
    out.value=2 ∧ out.searches=3 ∧ out.flow.toList=[true,false,true,true,true] := by decide +kernel

/-- Three negative bonds on a triangle leave one violation at the optimum,
and the raw-vector solver constructs an improvement from the all-false state. -/
theorem triangle_control :
    let records : Vector (IsingListPatch.Record 3) 3 := #v[⟨0,1,true⟩,⟨1,2,true⟩,⟨2,0,true⟩]
    (automatic (signedRecords records)).choice.value=1 ∧
      (findOnRecords records #v[false,false,false]).isSome=true := by decide +kernel

end Controls

end PhysicalPnp.SignedCutFlow
