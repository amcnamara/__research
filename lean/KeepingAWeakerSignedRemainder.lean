import ExecutingThePrescribedPairHistory

/-! Sound pruning at a prefix. Reachability comes from any sound
reflexive implication relation on literals of the actual source. -/
namespace SafeFind.Feedback
namespace Remainder

abbrev Relation := Literal → Literal → Prop

def ValidFor (p : Source) (R : Relation) :=
  (∀ u, R u u) ∧ ∀ w, Good p w → ∀ u v, R u v → bit w u.1=u.2 → bit w v.1=v.2

def Needed (k : ℕ) (x : Word) (c : Clause) :=
  ∀ u∈c, u.1<k → bit x u.1≠u.2

def Key (p : Source) (R : Relation) (k : ℕ) (x : Word) (d : Clause) :=
  ∃ c∈p.2, Needed k x c ∧ ∀ u∈c, k≤u.1 → ∃ v∈d, k≤v.1 ∧ R u v

def Lighter (p : Source) (R : Relation) (k : ℕ) (x y : Word) :=
  ∀ d∈p.2, Key p R k x d → Key p R k y d

def Prefix (k : ℕ) (x w : Word) := ∀ i<k, bit x i=bit w i

def Can (p : Source) (k : ℕ) (x : Word) :=
  ∃ w, Good p w ∧ Prefix k x w

def mix (n k : ℕ) (x w : Word) :=
  (List.range n).map (fun i => if i<k then bit x i else bit w i)

variable {p : Source} {R : Relation} {w x y : Word} {k : ℕ}

theorem transfer (valid : ValidFor p R) (hi : k≤p.1) (le : Lighter p R k x y)
    (yes : Good p w) (agree : Prefix k y w) :
    Good p (mix p.1 k x w) ∧ Prefix k x (mix p.1 k x w) := by
  have val (i : ℕ) (lt : i<p.1) : bit (mix p.1 k x w) i =
      if i<k then bit x i else bit w i := get_range_map lt _ _
  refine ⟨⟨by simp [mix],yes.2.1,?_⟩,?_⟩
  · intro d hd
    by_cases need : Needed k x d
    · obtain ⟨c,hc,due,send⟩ := le d hd ⟨d,hd,need,fun u h l => ⟨u,h,l,valid.1 u⟩⟩
      obtain ⟨u,hu,paid⟩ := yes.2.2 c hc
      have late : k≤u.1 := le_of_not_gt fun lt =>
        due u hu lt ((agree _ lt).trans paid)
      obtain ⟨v,hv,e,link⟩ := send u hu late
      refine ⟨v,hv,?_⟩
      rw [val _ (yes.2.1 _ hd _ hv),if_neg (not_lt_of_ge e)]
      exact valid.2 w yes _ _ link paid
    · unfold Needed at need
      push_neg at need
      obtain ⟨v,hv,short,paid⟩ := need
      exact ⟨v,hv,by rw [val _ (yes.2.1 _ hd _ hv),if_pos short,paid]⟩
  · intro i lt
    rw [val _ (lt.trans_le hi),if_pos lt]

theorem sound (valid : ValidFor p R) (hi : k≤p.1) (le : Lighter p R k x y)
    (yes : Can p k y) : Can p k x := by
  obtain ⟨w,good,ok⟩ := yes
  exact ⟨_,transfer valid hi le good ok⟩

def LiveList (p : Source) (k : ℕ) (l : List Word) :=
  ∃ x∈l, Can p k x

def Test (p : Source) (R : Relation) (k : ℕ) (x : Word) :=
  (∀ c∈p.2, Needed k x c → ∃ u∈c, k≤u.1) ∧
  (∀ i, i<k → ∀ j, j<k → ¬ R (i,bit x i) (j,!bit x j))

theorem passes (valid : ValidFor p R) (yes : Good p w) (eq : Prefix k x w) :
    Test p R k x := by
  constructor
  · intro c hc need
    obtain ⟨u,h,paid⟩ := yes.2.2 c hc
    exact ⟨u,h,le_of_not_gt fun lt => need _ h lt ((eq _ lt).trans paid)⟩
  · intro i hi j hj clash
    have impossible : bit w j=(!bit x j) := valid.2 _ yes _ _ clash (eq _ hi).symm
    rw [←eq _ hj] at impossible
    cases h : bit x j <;> simp [h] at impossible

/-- A testable condition on the candidate and kept prefixes.
Children are actual words of the next length, with either bit appended. -/
structure Round (p : Source) (R : Relation) (k : ℕ) (l b : List Word) : Prop where
  represented : ∀ x∈l, ∀ v, v.length=k+1 → Prefix k x v → Test p R (k+1) v →
    ∃ y∈b, Lighter p R (k+1) y v

theorem oneMore {l b : List Word} (valid : ValidFor p R) (hi : k<p.1)
    (step : Round p R k l b) (yes : LiveList p k l) :
    LiveList p (k+1) b := by
  obtain ⟨x,hx,w,good,eq⟩ := yes
  let v := (List.range (k+1)).map (bit w)
  have pre : Prefix (k+1) v w := fun _ h => get_range_map h _ _
  obtain ⟨y,hy,le⟩ := step.represented _ hx v (by simp [v])
    (fun j h => (eq _ h).trans (pre j (by omega)).symm) (passes valid good pre)
  exact ⟨y,hy,sound valid hi le ⟨w,good,pre⟩⟩

theorem sweep {l : ℕ → List Word} (valid : ValidFor p R) (first : l 0≠[])
    (steps : ∀ i, i<p.1 → Round p R i (l i) (l (i+1)))
    (yes : ∃ w, Good p w) (hi : k≤p.1) : LiveList p k (l k) := by
  induction k with
  | zero =>
    obtain ⟨w,h⟩ := yes
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ first
    exact ⟨x,hx,w,h,fun _ h => by omega⟩
  | succ i ih =>
    exact oneMore valid hi (steps i hi) (ih (by omega))

theorem witness {l : ℕ → List Word} (valid : ValidFor p R) (first : l 0≠[])
    (steps : ∀ i, i<p.1 → Round p R i (l i) (l (i+1)))
    (size : ∀ x∈l p.1, x.length=p.1)
    (yes : ∃ w, Good p w) : ∃ x∈l p.1, Good p x := by
  obtain ⟨x,hx,w,good,eq⟩ := sweep valid first steps yes (le_refl _)
  refine ⟨x,hx,size _ hx,good.2.1,?_⟩
  intro c hc
  obtain ⟨u,h,paid⟩ := good.2.2 c hc
  exact ⟨u,h,(eq u.1 (good.2.1 _ hc _ h)).trans paid⟩

#print axioms witness
#print axioms transfer
#print axioms sweep
end Remainder
end SafeFind.Feedback
