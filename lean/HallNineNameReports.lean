import Std

/-!
From the five-name obstruction for every fixed extraction to a single
raw reply, then the exact two-test reduction on positive inputs.
-/
namespace HallNineNameReports
variable {R E W X : Type}

/-- An extraction depends on the raw nine-set alone and can be used on
the whole lattice. Different tests may use different such functions. -/
theorem common_raw [DecidableEq R]
    (menu : R → W → Prop) (covers : W → E → Prop) (tagB : R → Prop)
    (top : R) (reply : E → R)
    (base : R → W) (legal : ∀ r, menu r (base r))
    (invalid : ∀ e, reply e ≠ top)
    (together : ∀ e f, ∃ w, menu top w ∧ covers w e ∧ covers w f)
    (separate : ∀ u v, u ≠ v → ∃ b c, menu u b ∧ menu v c ∧ b ≠ c)
    (localRule : ∀ g : R → W, (∀ r, menu r (g r)) →
      ∀ e f, covers (g top) e → covers (g top) f →
        tagB (reply e) ∧ g (reply e) = g (reply f)) :
    ∀ e f, tagB (reply e) ∧ reply e = reply f := by
  intro e f
  obtain ⟨w,hw,he,hf⟩ := together e f
  have test (g : R → W) (ok : ∀ r, menu r (g r)) (eq : g top = w) :=
    localRule g ok e f (eq.symm ▸ he) (eq.symm ▸ hf)
  let g := fun r => if r = top then w else base r
  have hg : ∀ r, menu r (g r) := by
    intro r
    by_cases hr : r = top
    · subst r
      simpa [g] using hw
    · simpa [g,hr] using legal r
  refine ⟨(test g hg (by simp [g])).1, ?_⟩
  by_cases h : reply e = reply f
  · exact h
  obtain ⟨b,c,hb,hc,ne⟩ := separate _ _ h
  let k := fun r => if r = top then w else if r = reply e then b else
    if r = reply f then c else base r
  have hk : ∀ r, menu r (k r) := by
    intro r
    unfold k
    split
    · subst r; exact hw
    · split
      · subst r; exact hb
      · split
        · subst r; exact hc
        · exact legal r
  have same := (test k hk (by simp [k])).2
  simp [k, invalid e, invalid f, Ne.symm h] at same
  exact False.elim (ne same)

/-- Only positive inputs belong to X. order x y means x is below y. -/
def caps (order : X → X → Prop) (ok : X → R → Prop) (domain : X → Prop)
    (budget : Nat) (pick : X → R) (level : X → Nat) :=
  (∀ x, domain x → ok x (pick x) ∧ 1 ≤ level x ∧ level x ≤ budget) ∧
  (∀ x y, domain x → domain y → order x y →
     level x ≤ level y ∧ (pick x ≠ pick y → level x < level y))

theorem reduction (order : X → X → Prop) (ok : X → R → Prop) [DecidableRel ok]
    (top : X) (p : E → X) (a b : R) (up : ∀ x y r, order x y → ok x r → ok y r)
    (first : ok top a) (below : ∀ i, order (p i) top)
    (second : ∀ i, ¬ok (p i) a ∧ ok (p i) b)
    (witness : ∀ x, ¬ok x a → ∃ i, order x (p i)) :
    (∃ f l, caps order ok (fun _ => True) 17 f l ∧ f top = a ∧ ∀ i, f (p i) = b) ↔
    (∃ g r, caps order ok (fun x => ¬ok x a ∧ ¬ok x b) 15 g r) := by
  constructor
  · rintro ⟨f,l,⟨h,inc⟩,ft,fp⟩
    refine ⟨f,l,?_,fun x y _ _ => inc x y trivial trivial⟩
    rintro x ⟨na,nb⟩
    obtain ⟨i,z⟩ := witness x na
    obtain ⟨fx,lo,_⟩ := h x trivial
    have h1 := (inc x (p i) trivial trivial z).2
      (fun eq => nb ((eq.trans (fp i)) ▸ fx))
    have h2 := (inc (p i) top trivial trivial (below i)).2
      (fun eq => (second i).1 ((eq.trans ft) ▸ (h (p i) trivial).1))
    have hi := (h top trivial).2.2
    exact ⟨fx,lo,by omega⟩
  · rintro ⟨g,r,h,inc⟩
    let f := fun x => if ok x a then a else if ok x b then b else g x
    let l := fun x => if ok x a then 17 else if ok x b then 16 else r x
    refine ⟨f,l,⟨?_,?_⟩,by simp [f, first],fun i => by simp [f,(second i).1,(second i).2]⟩
    · intro x _
      by_cases p1 : ok x a
      · simp [f,l,p1]
      by_cases p2 : ok x b
      · simp [f,l,p1,p2]
      have hx := h x ⟨p1,p2⟩
      simp only [f,l,if_neg p1,if_neg p2]
      exact ⟨hx.1,hx.2.1,by have := hx.2.2; omega⟩
    · intro x y _ _ le
      by_cases p1 : ok x a
      · simp [f,l,p1,up x y a le p1]
      by_cases p2 : ok x b
      · by_cases q1 : ok y a <;> simp [f,l,p1,p2,q1,up x y b le p2]
      have hi := (h x ⟨p1,p2⟩).2.2
      by_cases q1 : ok y a
      · simp only [l, if_neg p1, if_neg p2, if_pos q1]
        exact ⟨by omega, fun _ => by omega⟩
      by_cases q2 : ok y b
      · simp only [l, if_neg p1, if_neg p2, if_neg q1, if_pos q2]
        exact ⟨by omega, fun _ => by omega⟩
      simpa [f,l,p1,p2,q1,q2] using inc x y ⟨p1,p2⟩ ⟨q1,q2⟩ le

#print axioms common_raw
#print axioms reduction

end HallNineNameReports
