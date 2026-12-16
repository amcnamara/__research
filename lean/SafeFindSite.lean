import SafeFindAmounts

namespace SafeFind.Strip

def countWidth (a : ℕ) := radix a - 4
def stack (a n : ℕ) := n + 5*(radix a+4)*9
def windowSize (a : ℕ) := 5*(radix a+4)*9 + (12*countWidth a + 58)

def test (a n i : ℕ) : Net :=
  let k := radix a+4
  accumulate (constant a) n k (initial a i) (portsAt a i) ++
    inspectSum (constant a) (stack a n) (countWidth a) (partialName n k (initial a i) 9)

def tell (a n : ℕ) := indicator (stack a n) (countWidth a)

variable {a n i : ℕ} {w : Word}

theorem count_id (ha : 0<a) : countWidth a+4=radix a :=
  Nat.sub_add_cancel (radix_min ha)

theorem test_size (ha : 0<a) (hi : i<sites a) (n : ℕ) :
    (test a n i).length = windowSize a := by
  simp only [test,List.length_append,accumulate_size,nine ha hi,inspect_size,windowSize]

theorem tell_below (a n : ℕ) : (tell a n).1 < n+windowSize a := by
  rw [tell,windowSize,← Nat.add_assoc]
  exact indicator_below ..

theorem wired_test (ha : 0<a) (hi : i<sites a) (hn : constant a < n) :
    Wired n (test a n i) := by
  unfold test
  dsimp only
  apply Wired.append (wired_accumulate hn (below_initial hi hn) (fun _ h => below_ports hn h))
  rw [accumulate_size,nine ha hi]
  exact wired_inspect (by omega) (partial_below (below_initial hi hn) _ 9)

theorem test_value (ha : 0<a) (hi : i<sites a) (one : bit w (constant a)=true)
    (go : Tracks w (test a n i)) :
    read w (tell a n) = settle a (labels w a) (paid w a) i := by
  have eq := site_value ha hi one
  have room := bill_limit (p:=paid w a) ha (labels_small w a) hi
  have bigEnough : 10*modulus a < 2^(radix a+4) := by
    rw [Nat.pow_add,← (radix_ok a).2]
    omega
  have value := accumulator_exact one (tracks_left go) (width_initial a i)
    (fun _ h => width_ports h) (by rw [eq]; omega)
  rw [nine ha hi,eq] at value
  have pow : modulus a+1 = 2^(countWidth a+4) := by rw [count_id ha,(radix_ok a).2]
  have step := inspect_value pow (big ha) one (tracks_right go)
    (by rw [partial_width (width_initial ..),count_id ha]) (by rw [value]; exact room)
  rw [value] at step
  exact step

theorem countWidth.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => countWidth (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => countWidth p) ?_ hx1
  unfold countWidth
  find_prog

theorem stack.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => stack (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => stack p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold stack
  find_prog

theorem windowSize.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => windowSize (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => windowSize p) ?_ hx1
  unfold windowSize
  find_prog

theorem test.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => test (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ => test p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold test
  find_prog

theorem tell.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => tell (x1 a) (x2 a)) := by
  exact indicator.program (stack.program hx1 hx2) (countWidth.program hx1)

#print axioms test_value
end SafeFind.Strip
