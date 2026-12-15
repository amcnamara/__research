import ExtractModular

/-! Remove agreement tests one by one. The reader only sees unrestricted masks.
The functions mentioning bucket members are for the analysis alone. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


variable {J W L A : Type} [Fintype J] [DecidableEq J]

def delta (j : J) : Word J := fun i => if i=j then 1 else 0

@[simp] theorem inner_delta (j : J) (a : Word J) : inner (delta j) a = a j := by
  unfold inner
  rw [sum_eq_single j]
  · simp [delta]
  · intro i _ hi; simp [delta,hi]
  · simp

def vote (E : W → Word J) (B : Finset W) (h : Word J) : Bit := by
  classical
  exact if hn : B.Nonempty then inner h (E hn.choose) else 0

def Forced (E : W → Word J) (B : Finset W) (h : Word J) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, inner h (E x) = vote E B h

theorem singleton_forced (E : W → Word J) (B : Finset W) (hc : B.card = 1)
    (h : Word J) : Forced E B h := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hc
  have hx : ({x} : Finset W).Nonempty := singleton_nonempty x
  refine ⟨hx,?_⟩
  have he := mem_singleton.mp hx.choose_spec
  simp [vote,hx,he]

def agrees (E : W → Word J) (y : W) (S : Finset W) (h : Word J) : Prop :=
  ∀ x ∈ S, inner h (E y + E x) = 0

theorem agree_iff (a b : Bit) : a+b=0 ↔ b=a := by
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;> simp

theorem forced_iff (E : W → Word J) {B : Finset W} {y : W} (hy : y ∈ B)
    (h : Word J) : Forced E B h ↔ agrees E y B h := by
  have hn : B.Nonempty := ⟨y,hy⟩
  simp only [Forced,hn,true_and,agrees,inner_add',agree_iff]
  constructor
  · intro he x hx; exact (he _ hx).trans (he _ hy).symm
  · intro he x hx
    unfold vote
    rw [dif_pos hn]
    exact (he _ hx).trans (he _ hn.choose_spec).symm

def coeff (g : Word J → ℝ) (a : Word J) : ℝ :=
  𝔼 h, g h * sign (inner h a)

def score (E : W → Word J) (B : Finset W) (g : Word J → ℝ) : ℝ :=
  𝔼 h, ind (Forced E B h) * (g h * sign (vote E B h))

def restricted (E : W → Word J) (y : W) (g : Word J → ℝ)
    (S : Finset W) (a : Word J) : ℝ :=
  𝔼 h, ind (agrees E y S h) * (g h * sign (inner h a))

variable [DecidableEq W]

theorem score_eq (E : W → Word J) (B : Finset W) (g : Word J → ℝ) {y : W}
    (hy : y ∈ B) : score E B g = restricted E y g (B.erase y) (E y) := by
  apply expect_congr rfl
  intro h _
  have he : Forced E B h ↔ agrees E y (B.erase y) h := by
    rw [forced_iff E hy]
    refine ⟨fun hh x hx => hh x (mem_erase.mp hx).2,?_⟩
    intro hh x hx
    by_cases e : x=y
    · subst x; simp [inner]
    · exact hh x (mem_erase.mpr ⟨e,hx⟩)
  by_cases hc : Forced E B h
  · rw [ind_yes hc,ind_yes (he.mp hc),hc.2 y hy]
  · rw [ind_no hc,ind_no (mt he.mpr hc),zero_mul,zero_mul]

theorem split_agree (E : W → Word J) (y : W) (g : Word J → ℝ)
    (S : Finset W) (a : Word J) (x : W) :
    2 * restricted E y g (insert x S) a =
      restricted E y g S a + restricted E y g S (a+(E y+E x)) := by
  unfold restricted
  rw [mul_expect,← expect_add_distrib]
  apply expect_congr rfl
  intro h _
  have he : agrees E y (insert x S) h ↔ inner h (E y+E x) = 0 ∧ agrees E y S h :=
    by simp [agrees]
  rw [he,inner_add' h a,sign_add]
  rcases cases_bit (inner h (E y+E x)) with hd|hd <;> simp [hd]
  ring

theorem remove_all (E : W → Word J) (y : W) (g : Word J → ℝ)
    (S : Finset W) (a : Word J) :
    ∃ T ⊆ S, restricted E y g S a ≤ coeff g (a + ∑ x ∈ T, (E y + E x)) := by
  induction S using Finset.induction_on generalizing a with
  | empty => exact ⟨∅,by simp,by simp [restricted,agrees,coeff]⟩
  | @insert x S hn ih =>
    have he := split_agree E y g S a x
    by_cases h : restricted E y g (insert x S) a ≤ restricted E y g S a
    · obtain ⟨T,hT,hc⟩ := ih a
      exact ⟨T,Subset.trans hT (subset_insert _ _), h.trans hc⟩
    · obtain ⟨T,hT,hc⟩ := ih (a + (E y + E x))
      have ht : x ∉ T := fun hx => hn (hT hx)
      refine ⟨insert x T,insert_subset_insert x hT,?_⟩
      rw [sum_insert ht,← add_assoc]
      exact le_trans (by linarith) hc

def read (loc : A → Option L → J) (a : Word J) (d : A) : Word L :=
  fun i => a (loc d (some i))

theorem small_bucket {E : W → Word J} {project : W → Word L}
    {loc : A → Option L → J} {X B : Finset W} {K : ℕ}
    (sep : Exposes E project loc X K) (sub : B ⊆ X) (hc : B.card ≤ K) (hn : B.Nonempty)
    (g : Word J → ℝ) :
    ∃ a d x, x ∈ B ∧ read loc a d = project x ∧ score E B g ≤ coeff g a := by
  classical
  obtain ⟨y,hy⟩ := hn
  rw [score_eq E B g hy]
  obtain ⟨T,hT,ht⟩ := remove_all E y g (B.erase y) (E y)
  refine ⟨E y + ∑ x ∈ T, (E y + E x),?_⟩
  by_cases he : T = ∅
  · obtain ⟨d,hd⟩ := sep B sub hc y hy
    refine ⟨d,y,hy,?_,ht⟩
    funext i
    simp [read,he,hd y hy,payload]
  · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    have hk := mem_erase.mp (hT hx)
    obtain ⟨d,hd⟩ := sep B sub hc x hk.2
    refine ⟨d,x,hk.2,?_,ht⟩
    funext i
    simp only [read,Pi.add_apply,sum_apply]
    have dh : E y (loc d (some i)) = 0 := by simp [hd y hy,hk.1.symm]
    rw [sum_eq_single_of_mem x hx]
    · simp [dh,hd x hk.2,payload]
    · intro b hb ne
      simp [dh,hd b (mem_erase.mp (hT hb)).2,ne]

#print axioms small_bucket

theorem mask_mass (E : W → Word J) (y : W) (S : Finset W)
    (sep : ∀ x ∈ S, ∃ j, E y j = 0 ∧ E x j = 1 ∧ ∀ z ∈ S, z ≠ x → E z j = 0) :
    (𝔼 h, ind (agrees E y S h)) = 1/(2:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [agrees]
  | @insert x S hn ih =>
    have hi := ih (by
      intro z hz
      obtain ⟨j,ha,hb,hc⟩ := sep z (mem_insert_of_mem hz)
      exact ⟨j,ha,hb,fun i h => hc i (mem_insert_of_mem h)⟩)
    obtain ⟨j,ha,hb,hc⟩ := sep x (mem_insert_self ..)
    let f := fun h => ind (agrees E y (insert x S) h)
    have hp (h : Word J) : f h + f (h+delta j) = ind (agrees E y S h) := by
      have h0 : agrees E y S (h+delta j) ↔ agrees E y S h := by
        have he (z : W) (hz : z ∈ S) : E z j = 0 :=
          hc z (mem_insert_of_mem hz) (by rintro rfl; contradiction)
        constructor
        · intro a z hz; simpa [inner_add,ha,he z hz] using a z hz
        · intro a z hz; simpa [inner_add,ha,he z hz] using a z hz
      have h1 (m : Word J) : agrees E y (insert x S) m ↔
          inner m (E y + E x) = 0 ∧ agrees E y S m := by simp [agrees]
      unfold f
      rw [h1,h1,h0,inner_add,inner_delta,Pi.add_apply,ha,hb]
      rcases cases_bit (inner h (E y+E x)) with he|he <;> simp [he]
    have hsum := expect_congr (s := univ) rfl (fun h _ => hp h)
    rw [expect_add_distrib,avg_shift _ f,hi] at hsum
    rw [card_insert_of_not_mem hn,pow_succ]
    change (𝔼 h, f h) = _
    rw [div_mul_eq_div_div]
    linarith

theorem score_guard (E : W → Word J) (B : Finset W) (g : Word J → ℝ)
    (hg : ∀ h, -1 ≤ g h ∧ g h ≤ 1) :
    score E B g ≤ 𝔼 h, ind (Forced E B h) := by
  apply expect_le_expect
  intro h _
  apply mul_le_of_le_one_right (ind_nn _)
  rcases sign_range (vote E B h) with he|he <;> rw [he] <;> linarith [hg h]

theorem large_bucket {E : W → Word J} {project : W → Word L}
    {loc : A → Option L → J} {X B : Finset W} {K : ℕ}
    (sep : Exposes E project loc X (K+1)) (sub : B ⊆ X) (hc : K < B.card)
    (g : Word J → ℝ) (hg : ∀ h, -1 ≤ g h ∧ g h ≤ 1) :
    score E B g ≤ 1/(2:ℝ)^K := by
  classical
  obtain ⟨T,hT,hk⟩ := le_card_iff_exists_subset_card.mp (show K+1 ≤ B.card from hc)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
  apply le_trans (score_guard _ _ _ hg)
  have hp : (T.erase y).card = K := by rw [card_erase_of_mem hy,hk,Nat.add_sub_cancel]
  have hm := mask_mass E y (T.erase y) (by
    intro x hx
    have mem := mem_erase.mp hx
    obtain ⟨d,hd⟩ := sep T (Subset.trans hT sub) hk.le x mem.2
    refine ⟨loc d none,?_,?_,?_⟩
    · simp [hd y hy,mem.1.symm]
    · simp [hd x mem.2,payload]
    · intro z hz ne; simp [hd z (mem_erase.mp hz).2,ne])
  rw [hp] at hm
  rw [← hm]
  apply expect_le_expect
  intro h _
  apply ind_mono
  intro hF x hx
  exact (forced_iff E (hT hy) h).mp hF x (hT (mem_erase.mp hx).2)

#print axioms large_bucket

end
end PublicExtraction
