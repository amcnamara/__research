import IndependentBlockMoment

/-! A uniform finite Gibbs block with an attained integer minimum. -/
namespace IndependentBlockSum

private theorem sumOn_append (xs ys : List α) (f : α → Nat) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  simp only [sumOn, List.map_append, sumAppend]

/-- Split the mass of one specified ground state over the other labels. A scalar
bound at each possible excess then bounds the exact normalized first moment. -/
theorem cold_block_cap (xs : List α) (loss : α → Nat) (a b m D U C : Nat)
    (bounds : ∀ x ∈ xs, m ≤ loss x ∧ loss x ≤ a)
    (attains : ∃ x ∈ xs, loss x = m)
    (budget : (xs.length-1)*C ≤ U)
    (levels : ∀ j, D*j ≤ U + C*b^j) :
    let w := fun x => b^(a-loss x)
    D*sumOn xs (fun x => w x * loss x) ≤ (D*m+U)*sumOn xs w := by
  let w := fun x => b^(a-loss x)
  let peak := b^(a-m)
  obtain ⟨g,hg,hmin⟩ := attains
  obtain ⟨left,right,rfl⟩ := List.append_of_mem hg
  have best : w g=peak := by simp [w,peak,hmin]
  have point (x) (hx : x ∈ left++g::right) :
      D*(w x*loss x) ≤ (D*m+U)*w x+C*peak := by
    obtain ⟨lo,hi⟩ := bounds x hx
    let j := loss x-m
    have decomposition : loss x=m+j := by dsimp [j]; omega
    have exp : a-loss x+j=a-m := by dsimp [j]; omega
    have restore : b^j*w x=peak := by
      change b^j*b^(a-loss x)=b^(a-m)
      rw [←Nat.pow_add, Nat.add_comm, exp]
    have priced := Nat.mul_le_mul_right (w x) (levels j)
    rw [Nat.add_mul,Nat.mul_assoc C,restore] at priced
    calc
      D*(w x*loss x) = D*m*w x+D*j*w x := by
        conv => lhs; rw [decomposition, Nat.mul_add, Nat.mul_add]
        ac_rfl
      _ ≤ D*m*w x+(U*w x+C*peak) := Nat.add_le_add_left priced _
      _ = (D*m+U)*w x+C*peak := by rw [Nat.add_mul]; omega
  have others (ys : List α) (owned : ∀ x ∈ ys, x ∈ left++g::right) :
      D*sumOn ys (fun x => w x*loss x) ≤ (D*m+U)*sumOn ys w+ys.length*(C*peak) := by
    have h := sumOn_le ys _ _ (fun x hx => point x (owned x hx))
    simpa only [sumOn_add,sumOn_scale,sumOn_const,Nat.mul_left_comm] using h
  have hl := others left (fun _ hx => List.mem_append_left _ hx)
  have hr := others right (fun _ hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have len : (left++g::right).length-1=left.length+right.length := by simp; omega
  rw [len] at budget
  have spend := Nat.mul_le_mul_right peak budget
  rw [Nat.add_mul, Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at spend
  change D*sumOn (left++g::right) (fun x => w x*loss x) ≤ (D*m+U)*sumOn (left++g::right) w
  rw [sumOn_append,sumOn_append]
  change D*(sumOn left _+(w g*loss g+sumOn right _)) ≤
    (D*m+U)*(sumOn left w+(w g+sumOn right w))
  rw [best,hmin,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.add_mul (D*m) U peak]
  have middle : D*(peak*m) = D*m*peak := by ac_rfl
  omega

private theorem unit_levels (b r : Nat) (positive : 2≤b) (room : 2*b+r≤b*b) (j : Nat) :
    (b+r)*j ≤ r+b^j := by
  cases j with
  | zero => simp
  | succ j =>
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      let p := b^(j+1)
      have lower : b ≤ p := Nat.le_pow (by omega)
      have unit : (b-1)+1=b := by omega
      have base : b+b+r ≤ b*(b-1)+b := by
        rw [show b*(b-1)+b=b*b by
          calc
            _ = b*((b-1)+1) := (Nat.mul_succ _ _).symm
            _ = b*b := congrArg (b*·) unit]
        omega
      have mult := Nat.mul_le_mul_right (b-1) lower
      have step : p+(b+r) ≤ p*b := by
        have expand : p*b=p*(b-1)+p := by
          calc
            _ = p*((b-1)+1) := congrArg (p*·) unit.symm
            _ = _ := Nat.mul_succ _ _
        rw [expand]
        omega
      change (b+r)*(j+1) ≤ r+p at ih
      change (b+r)*((j+1)+1) ≤ r+b^((j+1)+1)
      rw [Nat.mul_succ,Nat.pow_succ]
      change _ ≤ r+p*b
      omega

/-- With at most r other states, one unit of excess on every other state
attains the worst possible mean precisely up to r = b²−2b. -/
theorem unit_excitation_cap (xs : List α) (loss : α → Nat) (a b m r : Nat)
    (bounds : ∀ x ∈ xs, m ≤ loss x ∧ loss x ≤ a)
    (attains : ∃ x ∈ xs, loss x = m)
    (size : xs.length-1≤r) (positive : 2≤b) (room : 2*b+r≤b*b) :
    let w := fun x => b^(a-loss x)
    (b+r)*sumOn xs (fun x => w x*loss x) ≤ ((b+r)*m+r)*sumOn xs w := by
  apply cold_block_cap xs loss a b m (b+r) r 1 bounds attains (by simpa using size)
  intro j
  simpa using unit_levels b r positive room j

end IndependentBlockSum
