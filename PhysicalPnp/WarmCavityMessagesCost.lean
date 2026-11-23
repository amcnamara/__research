import PhysicalPnp.WarmCavityMessagesTree

/-! Resource bounds for integer cavity evaluation. Counts concern expanded
tree calls and integer additions/multiplications. Constructing the graph
subproblem represented by a node has its own cost. -/

namespace PhysicalPnp.WarmCavityMessages

def calls (T : Tree A) : ℕ → A → ℕ
  | 0,_ => 1
  | d+1,u => 1 + ((T.children u).map (fun e => calls T d e.2)).sum

/-- Each send uses four scalar constant multiplications and two additions.
The product uses two more multiplications per child and two for the unary. -/
def arithmetic (T : Tree A) : ℕ → A → ℕ
  | 0,_ => 0
  | d+1,u => 2 + ((T.children u).map (fun e => 8 + arithmetic T d e.2)).sum

private theorem sum_mul (L : List A) (f : A → ℕ) (k : ℕ) :
    (L.map (fun a => k*f a)).sum = k*(L.map f).sum := by
  induction L with | nil => simp | cons a l ih => simp [ih,Nat.mul_add]

theorem arithmetic_le (T : Tree A) (d : ℕ) (u : A) : arithmetic T d u + 8 ≤ 10*calls T d u := by
  induction d generalizing u with
  | zero => simp [arithmetic,calls]
  | succ d ih =>
    have h := List.sum_le_sum (l:=T.children u) (f:=fun e => 8+arithmetic T d e.2)
      (g:=fun e => 10*calls T d e.2) (fun e _ => by simpa [Nat.add_comm] using ih e.2)
    rw [sum_mul] at h
    simp only [arithmetic,calls,Nat.mul_add,Nat.mul_one]
    omega

theorem calls_bound (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4) (d : ℕ) (u : A) :
    calls T d u ≤ 5^d := by
  induction d generalizing u with
  | zero => exact le_rfl
  | succ d ih =>
    let L := (T.children u).map (fun e => calls T d e.2)
    have h := List.sum_le_card_nsmul L (5^d) (by
      intro n hn
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hn
      exact ih e.2)
    have hlen : L.length ≤ 4 := by simpa [L] using branch u
    have q : L.sum ≤ 4*5^d := h.trans (Nat.mul_le_mul_right _ hlen)
    have nonzero : 0 < 5^d := by positivity
    change 1+L.sum ≤ 5^(d+1)
    rw [pow_succ]; omega

def Bounded (M : ℕ) (w : Weights) := w.1 ≤ M ∧ w.2 ≤ M

theorem send_bound {M : ℕ} {w : Weights} (h : Bounded M w) (s : Bool) : Bounded (8*M) (send s w) := by
  obtain ⟨a,b⟩ := h
  cases s <;> constructor <;> dsimp [send] <;> omega

private theorem product_bound (L : List Weights) (M : ℕ) (h : ∀ w ∈ L, Bounded M w) :
    Bounded (M^L.length) L.prod := by
  induction L with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a l ih =>
    have first := h a (by simp)
    have tail := ih (fun w hw => h w (by simp [hw]))
    simp only [List.length_cons,List.prod_cons,pow_succ',Bounded,Prod.fst_mul,Prod.snd_mul]
    exact ⟨Nat.mul_le_mul first.1 tail.1,Nat.mul_le_mul first.2 tail.2⟩

/-- Maximum component size. Each component therefore has at most
`(H+12)*5^d+1` binary digits; this applies at every recursive node. -/
theorem weight_bound (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4)
    (H : ℕ) (unaryBound : ∀ u, Bounded (2^H) (T.unary u)) (d : ℕ) (u : A) :
    Bounded (2^((H+12)*5^d)) (eval T d u) := by
  induction d generalizing u with
  | zero =>
    have h : 0 < (2:ℕ)^((H+12)*5^0) := by positivity
    exact ⟨h,h⟩
  | succ d ih =>
    let w := (H+12)*5^d
    let kids := (T.children u).map (fun e => send e.1 (eval T d e.2))
    have p : Bounded ((2^(w+3))^kids.length) kids.prod := product_bound kids _ (by
      intro a ha
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
      have hh := send_bound (ih e.2) e.1
      simpa [w,pow_add,Nat.mul_comm] using hh)
    have len : kids.length ≤ 4 := by simpa [kids] using branch u
    have wl : H+12 ≤ w := Nat.le_mul_of_pos_right _ (by positivity)
    have exp_le : H+(w+3)*kids.length ≤ (H+12)*5^(d+1) := by
      have v := Nat.mul_le_mul_left (w+3) len
      rw [pow_succ,← Nat.mul_assoc]
      change H+(w+3)*kids.length ≤ w*5
      omega
    have lim : 2^H*((2^(w+3))^kids.length) ≤ 2^((H+12)*5^(d+1)) := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) exp_le
    have root := unaryBound u
    exact ⟨(Nat.mul_le_mul root.1 p.1).trans lim,(Nat.mul_le_mul root.2 p.2).trans lim⟩

/-- Requested additive log-odds accuracy is `1/K`. -/
def levels (K : ℕ) := 2*(K.log2+3)+1

theorem accuracy (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4)
    (hu : ∀ u, Positive (T.unary u)) (target : A → ℝ) (ht : ∀ u, 0 < target u)
    (recursion : ∀ u, target u = aggregate (odds (T.unary u)) (T.children u) target)
    (K : ℕ) (hk : 0 < K) (u : A) :
    |Real.log (odds (eval T (levels K) u)) - Real.log (target u)| ≤ 1/K := by
  apply (log_error T branch hu target ht recursion (2*(K.log2+3)) u).trans
  have bound : ((4/7:ℝ)^2)^(K.log2+3) ≤ (1/2:ℝ)^(K.log2+3) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have upper : (K:ℝ) ≤ (2:ℝ)^(K.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=K)).le
  calc
    _ ≤ 4*(1/2:ℝ)^(K.log2+3) := by rw [pow_mul]; exact mul_le_mul_of_nonneg_left bound (by norm_num)
    _ = 1/(2:ℝ)^(K.log2+1) := by rw [pow_add,pow_add,one_div_pow]; ring
    _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hk) upper

/-- This conservative fixed polynomial uses only the base-two input scale. -/
theorem levels_polynomial (K : ℕ) (hk : 0 < K) : 5^(levels K) ≤ 8^7*K^6 := by
  have budget := Nat.log2_self_le hk.ne'
  calc
    5^(levels K) ≤ 8^(levels K) := Nat.pow_le_pow_left (by decide) _
    _ = 8^7*(2^K.log2)^6 := by
      rw [show levels K = 7+2*K.log2 by unfold levels; omega,pow_add,← pow_mul]
      congr 1
      calc
        8^(2*K.log2) = (2:ℕ)^(3*(2*K.log2)) := by rw [pow_mul 2]; norm_num
        _ = 2^(K.log2*6) := by congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left budget _)

theorem evaluation_budget (T : Tree A) (branch : ∀ u, (T.children u).length ≤ 4)
    (H : ℕ) (unaryBound : ∀ u, Bounded (2^H) (T.unary u)) (K : ℕ) (hk : 0 < K) (u : A) :
    calls T (levels K) u ≤ 8^7*K^6 ∧ arithmetic T (levels K) u ≤ 10*(8^7*K^6) ∧
    Bounded (2^((H+12)*(8^7*K^6))) (eval T (levels K) u) := by
  have p := levels_polynomial K hk
  have c := (calls_bound T branch (levels K) u).trans p
  have a := arithmetic_le T (levels K) u
  have w := weight_bound T branch H unaryBound (levels K) u
  have exp_le := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.mul_le_mul_left (H+12) p)
  exact ⟨c,(by omega : arithmetic T (levels K) u ≤ 10*calls T (levels K) u) |>.trans (Nat.mul_le_mul_left _ c),
    w.1.trans exp_le,w.2.trans exp_le⟩

end PhysicalPnp.WarmCavityMessages
