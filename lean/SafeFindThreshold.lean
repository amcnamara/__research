import SafeFindAny

namespace SafeFind.Strip

/-- Here b=k+4 and the twice-folded register has b+1 positions.
The two tests are "at most eight" and "all b low bits set". -/
def threshold (z n k : ℕ) (u : Clause) : Net :=
  let lo := window z u 0 3
  let hi := window z u 4 (k+1)
  let inv := negative z (k+4) u
  anyNet z n 2 lo ++
    [(n+2,false,neg (pin z u 3),neg (anyName z n 2 lo))] ++
    anyNet z (n+3) k hi ++
    [(n+3+k,false,down (n+2),anyName z (n+3) k hi)] ++
    anyNet z (n+4+k) (k+3) inv ++
    [(n+2*k+7,false,down (n+3+k),neg (anyName z (n+4+k) (k+3) inv))]

def result (n k : ℕ) := up (n+2*k+7)

variable {w : Word} {u : Clause} {z n k : ℕ}

@[simp] theorem threshold_size (z n k : ℕ) (u : Clause) :
    (threshold z n k u).length = 2*k+8 := by
  simp only [threshold,List.length_append,any_size,List.length_cons,List.length_nil]
  omega

theorem wired_threshold (sz : z<n) (su : Below n u) :
    Wired n (threshold z n k u) := by
  let lo := window z u 0 3
  let hi := window z u 4 (k+1)
  let inv := negative z (k+4) u
  have bl : Below n lo := below_window su sz _ _
  have bh : Below (n+3) hi := (below_window su sz _ _).extend (by omega)
  have bi : Below (n+4+k) inv := (below_negative su sz _).extend (by omega)
  have p3 := pin_ok su sz 3
  have e1 := any_below sz bl 2
  have e2 := any_below (by omega : z<n+3) bh k
  have e3 := any_below (by omega : z<n+4+k) bi (k+3)
  unfold threshold
  dsimp only
  apply Wired.append
  · apply Wired.append
    · apply Wired.append
      · apply Wired.append
        · apply Wired.append (wired_any sz bl _)
          rw [any_size]
          exact ⟨⟨rfl,by simp only [neg]; omega,e1⟩,trivial⟩
        · rw [List.length_append,any_size]
          exact wired_any (by omega) bh _
      · simp only [List.length_append,any_size,List.length_cons,List.length_nil]
        exact ⟨⟨by dsimp; omega,by simp only [down]; omega, lt_of_lt_of_le e2 (by omega)⟩,trivial⟩
    · simp only [List.length_append,any_size,List.length_cons,List.length_nil]
      rw [show n+(2+1+k+1)=n+4+k by omega]
      exact wired_any (by omega) bi _
  · simp only [List.length_append,any_size,List.length_cons,List.length_nil]
    have ee : n+(2+1+k+1+(k+3)) = n+2*k+7 := by omega
    rw [ee]
    refine ⟨⟨rfl,by simp only [down]; omega,?_⟩,trivial⟩
    exact lt_of_lt_of_le e3 (by omega)

theorem eight (x : ℕ → Bool) (k : ℕ) :
    tally x (k+5) ≤ 8 ↔
    ((x 3 = false ∨ tally x 3 = 0) ∧ tally (fun i => x (4+i)) (k+1) = 0) := by
  have lo := tally_lt x 3
  rw [show k+5=4+(k+1) by omega,split_at,tally]
  cases x 3 <;> simp only [Bool.toNat_true,Bool.toNat_false, Bool.false_eq_true,
    Bool.true_eq_false,eq_self,or_true,true_or,false_or,true_and] <;> omega

theorem threshold_ok (go : Tracks w (threshold z n k u))
    (len : u.length = k+5) (small : number w z u < 2^(k+4)) :
    read w (result n k) = true ↔ number w z u ≤ 8 ∨ number w z u+1=2^(k+4) := by
  let lo := window z u 0 3
  let hi := window z u 4 (k+1)
  let inv := negative z (k+4) u
  have al : read w (anyName z n 2 lo) = false ↔ tally (sense w z u) 3 = 0 := by
    have a := any_window (tracks_left (tracks_left (tracks_left (tracks_left
      (tracks_left go)))))
    simpa only [Nat.zero_add] using a
  have ah := any_window (tracks_right (tracks_left (tracks_left (tracks_left go))))
  have ai := any_negative (tracks_right (tracks_left go))
  have g1 : bit w (n+2) =
      ((!sense w z u 3) || !read w (anyName z n 2 lo)) := by
    have h := tracks_right (tracks_left (tracks_left (tracks_left (tracks_left go))))
    simpa only [Correct,value,gate,Bool.false_eq_true,if_false,neg_read] using h _ (List.mem_singleton_self _)
  have g2 : bit w (n+3+k) =
      ((!bit w (n+2)) || read w (anyName z (n+3) k hi)) := by
    have h := tracks_right (tracks_left (tracks_left go))
    simpa only [Correct,value,gate,Bool.false_eq_true,if_false,down_read] using h _ (List.mem_singleton_self _)
  have g3 : read w (result n k) =
      ((!bit w (n+3+k)) || !read w (anyName z (n+4+k) (k+3) inv)) := by
    have h := tracks_right go
    rw [result,up_read]
    simpa only [Correct,value,gate,Bool.false_eq_true,if_false,down_read,neg_read] using h _ (List.mem_singleton_self _)
  have low : number w z u = tally (sense w z u) (k+4) := by
    have h := low_bits (sense w z u) (k+4) 1
    rw [number,len] at small ⊢
    exact (Nat.mod_eq_of_lt small).symm.trans h
  rw [g3,Bool.or_eq_true,Bool.not_eq_true',Bool.not_eq_true',ai,←low,g2,
    Bool.or_eq_false_iff,Bool.not_eq_false',ah,g1,Bool.or_eq_true,
    Bool.not_eq_true',Bool.not_eq_true',al]
  simp only [number,len,eight]

theorem threshold.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => threshold (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Clause => threshold p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold threshold
  find_prog

theorem result.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => result (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => result p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold result
  find_prog

end SafeFind.Strip
