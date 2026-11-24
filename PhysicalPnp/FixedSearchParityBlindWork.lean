import PhysicalPnp.FixedSearchParityBlind

/-! On a fixed adaptive transcript the compatible inputs form a subcube
whose dimension is the number of unread signs. Counting the complete runs
also gives an average lower bound in terms of the number of parity errors. -/
namespace PhysicalPnp.FixedSearch.ParityBlind

open ClauseOverlapLadder (total)

/-- Every completion agreeing with the signs observed on x yields that
same observed set and reply by the reader's stability law. -/
def fiber (R : Reader n) (x : Sign n) := Finset.univ.filter (fun y : Sign n=>∀i∈R.seen x,y i=x i)

theorem mem_fiber (R : Reader n) (x y : Sign n) : y∈fiber R x ↔ ∀i∈R.seen x,y i=x i := by
  simp [fiber]

theorem fiber_card (R : Reader n) (x : Sign n) : (fiber R x).card = 2^(n-(R.seen x).card) := by
  let free := (R.seen x)ᶜ
  let fill (g : ↥free→Bool) (i : Fin n) := if h : i∈free then g ⟨i,h⟩ else x i
  have extends_ (g : ↥free→Bool) : fill g∈fiber R x := by
    apply (mem_fiber R x _).mpr
    intro i hi
    simp [fill,free,hi]
  let e : ↥(fiber R x) ≃ (↥free→Bool) :=
    { toFun := fun y i=>y.val i.val
      invFun := fun g=>⟨fill g,extends_ g⟩
      left_inv := fun y=>by
        apply Subtype.ext
        funext i
        by_cases selected : i∈R.seen x
        · have value := (mem_fiber R x y.val).mp y.property i selected
          simp [fill,free,selected,value]
        · simp [fill,free,selected]
      right_inv := fun g=>by
        funext i
        simp [fill,i.property] }
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,free,Finset.card_compl,Fintype.card_fin]
    using Fintype.card_congr e

theorem fiber_exact (R : Reader n) (x : Sign n) (short : R.seen x≠Finset.univ) :
    2*((fiber R x).filter (fun y=>R.reply y≠total y)).card = 2^(n-(R.seen x).card) := by
  rw [←fiber_card R x]
  apply half_on
  · intro y hy
    exact (R.stable x y ((mem_fiber ..).mp hy)).1 ▸ short
  · intro y hy
    have same := (mem_fiber ..).mp hy
    have kept := (R.stable x y same).1
    apply (mem_fiber ..).mpr
    intro i hi
    exact (mate_agrees R y i (kept ▸ hi)).trans (same i hi)

def complete (R : Reader n) : Finset (Sign n) := Finset.univ.filter (fun x=>R.seen x=Finset.univ)

theorem partition (R : Reader n) : (complete R).card+(incomplete R).card=2^n := by
  simpa only [complete,incomplete,Finset.card_univ,Sign,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ : Finset (Sign n))) (fun x=>R.seen x=Finset.univ)

theorem complete_required (R : Reader n) : 2^n ≤ (complete R).card + 2*(errors R).card := by
  rw [←partition R]
  exact Nat.add_le_add_left (error_bound R) _

def work (R : Reader n) := ∑x,(R.seen x).card

/-- Each complete run reads n distinct coordinates. Repeated physical
inspections, if charged by a concrete machine, can only increase its work. -/
theorem complete_work (R : Reader n) : n*(complete R).card ≤ work R := calc
  _ = ∑_x∈complete R,n := by simp [Nat.mul_comm]
  _ = ∑x∈complete R,(R.seen x).card := Finset.sum_congr rfl (fun x hx=>by
    rw [(Finset.mem_filter.mp hx).2,Finset.card_univ,Fintype.card_fin])
  _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Under uniform hidden signs, expected distinct queries are at least
n times one minus twice the error probability. The displayed integer
form keeps the common denominator 2^n implicit. -/
theorem work_error (R : Reader n) : n*2^n ≤ work R + 2*n*(errors R).card := calc
  _ ≤ n*((complete R).card+2*(errors R).card) := Nat.mul_le_mul_left n (complete_required R)
  _ = n*(complete R).card+2*n*(errors R).card := by ring
  _ ≤ _ := Nat.add_le_add_right (complete_work R) _

/-- A public random choice of deterministic readers has the same linear
work/error constraint after averaging. Costs here are totals over inputs. -/
theorem mixture_work {J : Type} [Fintype J] (R : J→Reader n) (w : J→ℚ)
    (nonneg : ∀j,0≤w j) (normalized : ∑j,w j=1) :
    (n:ℚ)*2^n ≤ (∑j,w j*(work (R j):ℚ)) + 2*n*(∑j,w j*((errors (R j)).card:ℚ)) := by
  calc
    _ = ∑j,w j*((n:ℚ)*2^n) := by rw [←Finset.sum_mul,normalized,one_mul]
    _ ≤ ∑j,w j*((work (R j):ℚ)+2*n*((errors (R j)).card:ℚ)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast work_error (R j)) (nonneg j)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      apply congrArg (_+·)
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem count_errors (R : Reader n) (q : ℚ) :
    q*((errors R).card:ℚ) = ∑x : Sign n,if R.reply x≠total x then q else 0 := by
  rw [←Finset.sum_filter,Finset.sum_const]
  simp only [errors,nsmul_eq_mul,mul_comm]

/-- A two-thirds guarantee on every input forces at least n/3 expected
distinct sign inspections under a uniform hidden input and independent seed. -/
theorem two_thirds {J : Type} [Fintype J] (R : J→Reader n) (w : J→ℚ)
    (nonneg : ∀j,0≤w j) (normalized : ∑j,w j=1)
    (reliable : ∀x : Sign n,(∑j,if (R j).reply x≠total x then w j else 0)≤1/3) :
    (n:ℚ)*2^n ≤ 3*(∑j,w j*(work (R j):ℚ)) := by
  have totalRisk : (∑j,w j*((errors (R j)).card:ℚ)) ≤ (2:ℚ)^n/3 := calc
    _ = ∑x : Sign n,∑j,if (R j).reply x≠total x then w j else 0 := by
      simp_rw [count_errors]
      exact Finset.sum_comm
    _ ≤ ∑_x : Sign n,(1/3:ℚ) := Finset.sum_le_sum (fun x _=>reliable x)
    _ = _ := by simp [Sign,Fintype.card_fun]; ring
  have h := mul_le_mul_of_nonneg_left totalRisk (by positivity : 0≤(n:ℚ))
  nlinarith only [h,mixture_work R w nonneg normalized]

/-- Three equiprobable seeds attain the two-thirds tradeoff on each input.
One reads every sign and the other two guess opposite bits. -/
def readOrGuess : Option Bool → Reader n
  | none => ⟨fun _=>Finset.univ,total,fun _ _ seen=>⟨rfl,congrArg total
      (funext fun i=>seen i (Finset.mem_univ _))⟩⟩
  | some b => ⟨fun _=>∅,fun _=>b,fun _ _ _=>⟨rfl,rfl⟩⟩

theorem attained (x : Sign n) :
    (∑j : Option Bool,if (readOrGuess j).reply x=total x then (1:ℕ) else 0) = 2 ∧
    (∑j : Option Bool,((readOrGuess j).seen x).card)=n := by
  simp only [Fintype.sum_option,Fintype.sum_bool,readOrGuess,Finset.card_univ,Fintype.card_fin,Finset.card_empty]
  cases total x <;> simp

end PhysicalPnp.FixedSearch.ParityBlind
