import PhysicalPnp.ClauseParityFixedInput

/-! Encode a logical spin by the parity of three physical spins. Every
logical weight has the same partition factor, and every two distinct
physical sites have exactly uniform joint frequencies. -/

namespace PhysicalPnp.ParityShareReadout

abbrev Site (n : ℕ) := Fin n × Fin 3
abbrev Micro (n : ℕ) := Site n → Bool
abbrev Logical (n : ℕ) := Fin n → Bool

def decode (x : Micro n) (i : Fin n) := x (i,0) ^^ x (i,1) ^^ x (i,2)

def assemble (data : Logical n) (free : Fin n→Bool × Bool) : Micro n := fun (i,j)=>
  ![data i ^^ (free i).1 ^^ (free i).2,(free i).1,(free i).2] j

theorem decode_assemble (data : Logical n) (free : Fin n→Bool × Bool) :
    decode (assemble data free)=data := by
  funext i
  change (data i ^^ (free i).1 ^^ (free i).2 ^^ (free i).1 ^^ (free i).2)=data i
  cases data i <;> cases (free i).1 <;> cases (free i).2 <;> rfl

def coordinates (n : ℕ) : Micro n ≃ Logical n × (Fin n→Bool × Bool) where
  toFun x := (decode x,fun i=>(x (i,1),x (i,2)))
  invFun x := assemble x.1 x.2
  left_inv x := by
    funext ⟨i,j⟩
    fin_cases j
    · change (x (i,0) ^^ x (i,1) ^^ x (i,2) ^^ x (i,1) ^^ x (i,2))=x (i,0)
      cases x (i,0) <;> cases x (i,1) <;> cases x (i,2) <;> rfl
    · rfl
    · rfl
  right_inv x := Prod.ext (decode_assemble ..) rfl

def total (w : Logical n→ℚ) := ∑ x : Micro n,w (decode x)

theorem partition (w : Logical n→ℚ) : total w=4^n*∑z,w z := by
  unfold total
  rw [← (coordinates n).symm.sum_comp (fun x=>w (decode x)),Fintype.sum_prod_type]
  simp [coordinates,decode_assemble,Fintype.card_fun,Finset.mul_sum]

private def third (i j : Fin 3) : Fin 3 :=
  if i≠0 ∧ j≠0 then 0 else if i≠1 ∧ j≠1 then 1 else 2

private theorem spare : ∀i j : Fin 3,third i j≠i ∧ third i j≠j := by decide +kernel

private def flip (p q : Site n) (x : Micro n) (s : Site n) :=
  if s=p ∨ s=(p.1,third p.2 q.2) then !(x s) else x s

private def flipEquiv (p q : Site n) : Micro n ≃ Micro n :=
  let twice (x : Micro n) : flip p q (flip p q x)=x := by
    funext s
    by_cases h : s=p ∨ s=(p.1,third p.2 q.2) <;> simp [flip,h]
  ⟨flip p q,flip p q,twice,twice⟩

private theorem same_parity : ∀(a b : Fin 3) (z : Fin 3→Bool),
    let f := fun k=>if k=a ∨ k=third a b then !(z k) else z k
    (f 0 ^^ f 1 ^^ f 2)=(z 0 ^^ z 1 ^^ z 2) := by decide +kernel

private theorem decode_flip (p q : Site n) (x : Micro n) : decode (flip p q x)=decode x := by
  obtain ⟨i,a⟩ := p
  funext j
  by_cases h : j=i
  · subst j
    simpa only [decode,flip,Prod.mk.injEq,true_and] using same_parity a q.2 (fun k=>x (i,k))
  · simp [decode,flip,h]

private theorem flip_first (p q : Site n) (x : Micro n) : flip p q x p= !(x p) := by simp [flip]

private theorem flip_second (p q : Site n) (ne : p≠q) (x : Micro n) : flip p q x q=x q := by
  have unused : q≠(p.1,third p.2 q.2) := fun h=>(spare p.2 q.2).2 (congrArg Prod.snd h).symm
  simp [flip,ne.symm,unused]

def pairMass (w : Logical n→ℚ) (p q : Site n) (a b : Bool) :=
  ∑ x : Micro n,if x p=a ∧ x q=b then w (decode x) else 0

private theorem toggle (w : Logical n→ℚ) (p q : Site n) (ne : p≠q) (a b : Bool) :
    pairMass w p q (!a) b=pairMass w p q a b := by
  unfold pairMass
  rw [← (flipEquiv p q).sum_comp (fun x=>if x p=(!a) ∧ x q=b then w (decode x) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [flipEquiv,Equiv.coe_fn_mk,flip_first,flip_second p q ne,decode_flip]
  cases x p <;> cases a <;> simp

private theorem swap (w : Logical n→ℚ) (p q : Site n) (a b : Bool) :
    pairMass w p q a b=pairMass w q p b a := by simp [pairMass,and_comm]

theorem equal_pairs (w : Logical n→ℚ) (p q : Site n) (ne : p≠q) (a b : Bool) :
    pairMass w p q a b=pairMass w p q false false := by
  have first (v : Bool) := toggle w p q ne false v
  have second : pairMass w p q false true=pairMass w p q false false :=
    (swap w p q false true).trans ((toggle w q p ne.symm false false).trans (swap w q p false false))
  cases a <;> cases b
  · rfl
  · exact second
  · exact first false
  · exact (first true).trans second

theorem four (w : Logical n→ℚ) (p q : Site n) (ne : p≠q) (a b : Bool) :
    4*pairMass w p q a b=total w := by
  have parts : pairMass w p q false false+pairMass w p q false true+
      pairMass w p q true false+pairMass w p q true true=total w := by
    simp only [pairMass,total,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases x p <;> cases x q <;> simp
  simp only [equal_pairs w p q ne] at parts ⊢
  linarith

theorem probability (w : Logical n→ℚ) (pos : 0<total w) (p q : Site n) (ne : p≠q) (a b : Bool) :
    pairMass w p q a b/total w=1/4 := by
  apply (div_eq_iff pos.ne').mpr
  linarith [four w p q ne a b]

theorem diagonal (w : Logical n→ℚ) (p : Site n) (a b : Bool) :
    2*pairMass w p p a b=if a=b then total w else 0 := by
  by_cases same : a=b
  · subst b
    let q : Site n := (p.1,third p.2 p.2)
    have ne : p≠q := fun h=>(spare p.2 p.2).1 (congrArg Prod.snd h).symm
    have split : pairMass w p p a a=pairMass w p q a false+pairMass w p q a true := by
      simp only [pairMass,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases x q <;> by_cases h : x p=a <;> simp [h]
    simp only [if_true]
    linarith [four w p q ne a false,four w p q ne a true]
  · have zero (x : Micro n) : ¬(x p=a ∧ x p=b) := fun h=>same (h.1.symm.trans h.2)
    simp [pairMass,zero,same]

end PhysicalPnp.ParityShareReadout
