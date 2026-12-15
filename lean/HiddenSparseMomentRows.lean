import Init

/- A projection separating allowed hidden rows suffices. Existence by
   polynomial evaluation and the congruence change are proved separately. -/
namespace HiddenSparseMomentRows
variable {ι σ : Type}

def matrixForm (M : ι → ι → Bool) (i j : ι) : Bool :=
  M i i && M j j

theorem factor {M : ι → ι → Bool}
    (H : (ι → Bool) → σ) (s : σ)
    (allowed : (ι → Bool) → Prop)
    (hits : ∀ i, allowed (M i))
    (hz : allowed (fun _ => false))
    (separates : ∀ x y, allowed x → allowed y → H x = H y → x = y)
    (symm : ∀ i j, M i j = M j i)
    (eq : ∀ i, H (M i) = if M i i then s else H (fun _ => false)) :
    M = matrixForm M := by
  funext i j
  unfold matrixForm
  cases hi : M i i with
  | false =>
    have e := separates _ _ (hits i) hz (by rw [eq i, hi]; rfl)
    exact congrFun e j
  | true =>
    cases hj : M j j with
    | false =>
      have e := separates _ _ (hits j) hz (by rw [eq j, hj]; rfl)
      rw [symm i j]
      exact congrFun e i
    | true =>
      have e := separates _ _ (hits i) (hits j) (by rw [eq i, eq j, hi, hj])
      exact (congrFun e j).trans hj

theorem unique {M N : ι → ι → Bool}
    (m : M = matrixForm M) (n : N = matrixForm N)
    (mn : (fun i j => xor (M i j) (N i j)) =
        matrixForm (fun i j => xor (M i j) (N i j)))
    (a : ι) (b : ι) (ha : M a a = true) (hb : N b b = true) :
    M = N := by
  have cross (i j : ι) :
      (M i i && N j j) = (N i i && M j j) := by
    have e := congrFun (congrFun mn i) j
    change xor (M i j) (N i j) = (xor (M i i) (N i i) && xor (M j j) (N j j)) at e
    rw [congrFun (congrFun m i) j, congrFun (congrFun n i) j] at e
    unfold matrixForm at e
    generalize M i i = u, M j j = v, N i i = w, N j j = x at *
    cases u <;> cases v <;> cases w <;> cases x <;> first | rfl | contradiction
  have h := cross a b
  rw [ha, hb] at h
  have k : N a a = true := by
    cases e : N a a with
    | true => rfl
    | false => rw [e] at h; contradiction
  have diag (j : ι) : M j j = N j j := by
    have p := cross a j
    rw [ha, k] at p
    simpa using p.symm
  funext i j
  rw [congrFun (congrFun m i) j, congrFun (congrFun n i) j]
  unfold matrixForm
  rw [diag i, diag j]

#print axioms factor
#print axioms unique
end HiddenSparseMomentRows
