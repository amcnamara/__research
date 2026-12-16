import SafeFindCore
import SafeFindBankCost

namespace SafeFind

theorem wt_sublist {A} [Wire A] {l r : List A} (h : l.Sublist r) :
    wt l ≤ wt r := by
  induction h <;> simp only [wt_nil,wt_cons] <;> omega

theorem linked.program {X : Type} [Wire X]
    {x1 : X → Graph} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => linked (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : Graph × ℕ × ℕ => linked p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold linked
  find_prog

theorem near.program {X : Type} [Wire X]
    {x1 : X → Graph} {x2 : X → Sites} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => near (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : Graph × Sites × ℕ => near p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold near
  find_prog

theorem peel.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Graph} {x3 : X → Sites}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => peel (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Graph × Sites => peel p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold peel
  find_prog

theorem inside.program {X : Type} [Wire X]
    {x1 : X → Sites} {x2 : X → Graph}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => inside (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Sites × Graph => inside p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold inside
  find_prog

abbrev CoreInput := ℕ × ℕ × Graph

def initial (p : CoreInput) := List.range p.1
def prune (p : CoreInput × ℕ × Sites) := peel p.1.2.1 p.1.2.2 p.2.2

theorem prune_value (p : CoreInput) (j : ℕ) :
    advance initial prune p j = (peel p.2.1 p.2.2)^[j] (List.range p.1) := by
  induction j with
  | zero => rfl
  | succ i ih => rw [advance,Function.iterate_succ_apply',ih]; rfl

theorem prune_fit : Fits Prod.fst initial prune := by
  have p : Prog initial := by unfold initial; find_prog
  obtain ⟨b,hb⟩ := p.size
  refine ⟨b,?_⟩
  intro a j _
  induction j with
  | zero => exact hb a
  | succ k ih =>
    exact (wt_sublist (List.filter_sublist ..)).trans (ih (by omega))

theorem core_code : Prog (fun p : CoreInput => core p.1 p.2.1 p.2.2) := by
  have h : Prog (fun p : CoreInput => advance initial prune p p.1) := by
    refine Prog.loop (n:=Prod.fst) ?_ ?_ ?_ prune_fit
    · find_prog
    · unfold initial
      find_prog
    · unfold prune
      find_prog
  simpa only [prune_value,core] using h

theorem core.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Graph}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => core (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Graph => core p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  exact core_code

theorem eligible.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Graph}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => eligible (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Graph => eligible p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold eligible
  find_prog

#print axioms eligible.program
end SafeFind
