import RobustDecoder

/-! Four clean numbered rows pay for each gate whose translated crossing table can differ. -/
namespace RobustLift.Positive
open RobustLift

private def sites (s : Triple Nat) := [s.1,s.2.1,s.2.2]

private def alternate (s : Triple Nat) (x y : Nat) : Bool :=
  (cleanScopes 5).any fun p => p != s && (sites p).contains x &&
    (cleanScopes 5).any fun q => q != s && (sites q).contains y &&
      (sites p).any fun mid => (sites q).contains mid

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem alternate_checked : (cleanScopes 5).all (fun s =>
    alternate s s.1 s.2.1 && alternate s s.2.1 s.2.2) = true := by decide

private theorem agrees (w : Nat → Twin) (p : Triple Nat)
    (small : cost .clean (triple w p)<2) (x : Nat) (hx : x ∈ sites p) :
    slope (w x) = slope (w p.1) := by
  have mix := (clean_cost (triple w p)).2
  have ab : slope (w p.1)=slope (w p.2.1) := by
    apply Decidable.byContradiction; intro ne; have := mix (Or.inl ne); omega
  have bc : slope (w p.2.1)=slope (w p.2.2) := by
    apply Decidable.byContradiction; intro ne; have := mix (Or.inr ne); omega
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h <;> subst x <;> simp_all

private theorem along (w : Nat → Twin) (s : Triple Nat)
    (cheap : ∀ p ∈ cleanScopes 5, p ≠ s → cost .clean (triple w p)<2)
    (ok : alternate s x y=true) : slope (w x)=slope (w y) := by
  simp only [alternate,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at ok
  obtain ⟨p,hp,⟨pn,xp⟩,q,hq,⟨qn,yq⟩,z,zp,zq⟩ := ok
  have left := agrees w p (cheap p hp pn)
  have right := agrees w q (cheap q hq qn)
  exact (left x xp).trans (((left z zp).symm).trans ((right z zq).trans (right y yq).symm))

private theorem uniform_cost (a b c : Twin)
    (ab : slope a=slope b) (bc : slope b=slope c) :
    cost .clean (a,b,c)=0 ∨ cost .clean (a,b,c)=4 := by
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  obtain ⟨c,c'⟩ := c
  revert ab bc
  exact (by decide : ∀ a a' b b' c c' : Bool,
    slope (a,a')=slope (b,b') → slope (b,b')=slope (c,c') →
    cost .clean ((a,a'),(b,b'),(c,c'))=0 ∨ cost .clean ((a,a'),(b,b'),(c,c'))=4) a a' b b' c c'

theorem five_gap (w : Nat → Twin) : cleanCharge 5 w=0 ∨ 4≤cleanCharge 5 w := by
  by_cases big : 4≤cleanCharge 5 w
  · exact Or.inr big
  left
  apply total_zero
  intro s hs
  let c := fun p => cost .clean (triple w p)
  have term : c s ≤ cleanCharge 5 w := term_le _ c s hs
  have types := (clean_cost (triple w s)).1
  by_cases zero : c s=0
  · exact zero
  have two : c s=2 := by change c s=0 ∨ c s=2 ∨ c s=4 at types; omega
  have cheap (p) (hp : p ∈ cleanScopes 5) (ne : p ≠ s) : c p<2 := by
    have both := subset_total c [p,s] (cleanScopes 5) (by simp [ne]) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> assumption)
    change c p+(c s+0) ≤ cleanCharge 5 w at both
    omega
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp alternate_checked s hs)
  have alternatives := uniform_cost (w s.1) (w s.2.1) (w s.2.2)
    (along w s cheap u) (along w s cheap v)
  change c s=0 ∨ c s=4 at alternatives
  omega

def moduleLoss (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) :=
  total (fun m => cleanCharge 5 (gateBits F c w g m)) (List.finRange 6)

def cleanLoss (F : Formula n) (c : Colors n) (w : Nat → Bool) :=
  total (moduleLoss F c w) (gates F) + total (atHubCost F c w) (hubs F)

def marked (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) :=
  decide (moduleLoss F c w g ≠ 0 ∨ badTouches F c w g ≠ 0)

private theorem sum_gap (xs : List α) (f : α → Nat) (h : ∀ x, f x=0 ∨ 4≤f x) :
    total f xs=0 ∨ 4≤total f xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih => have := h x; simp only [total]; omega

/-- This is a count of distinct marked gates of the actual numbered lift. -/
theorem marks_paid (gap : MGGGap) (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    4*total (fun g => (marked F c w g).toNat) (gates F) ≤ cleanLoss F c w := by
  have loc := total_le (gates F) (fun g => 4*(marked F c w g).toNat)
      (fun g => moduleLoss F c w g+4*badTouches F c w g) (by
    intro g _
    have h : moduleLoss F c w g=0 ∨ 4≤moduleLoss F c w g := sum_gap _ _ (fun m => five_gap _)
    by_cases z : moduleLoss F c w g ≠ 0 ∨ badTouches F c w g ≠ 0
    · simp [marked,z]; omega
    · simp [marked,z])
  rw [total_mul,total_add,total_mul] at loc
  have cover := subset_total (badHub F c w) ((occurrences F).map (placed F)) (hubs F)
    (placements_distinct F) (fun h hm => by
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hm
      exact placed_mem F o ho)
  rw [touch_sum] at cover
  have pay := four_hub_bills gap F c w
  unfold cleanLoss
  omega

end RobustLift.Positive
