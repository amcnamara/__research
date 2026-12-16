import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Basic

namespace OrderedQueries

variable {X : Type*} [Preorder X]

structure Test (X : Type*) [Preorder X] (Q : (X → Bool) → Prop) where
  ask : X → Bool
  ok : Q ask
  mono : Monotone ask

variable {Q : (X → Bool) → Prop}

/-- At depth zero there is one last question. Its polarity is irrelevant
because the pair will have identical responses. -/
inductive Tree (Q : (X → Bool) → Prop) : ℕ → Type _
  | last (g : Test X Q) : Tree Q 0
  | next {k} (g : Test X Q) (branch : Bool → Tree Q k) : Tree Q (k+1)

def path : {k : ℕ} → Tree Q k → X → List Bool
  | _, .last g, x => [g.ask x]
  | _, .next g branch, x => g.ask x :: path (branch (g.ask x)) x

def Hard (p : X → Bool) (Q : (X → Bool) → Prop) : ℕ → Set X → Prop
  | 0,U =>
    (∃ a ∈ U, p a = false ∧ ∀ z ∈ U, a ≤ z) ∧
    (∃ b ∈ U, p b = true ∧ ∀ z ∈ U, z ≤ b) ∧
    ∀ g, Q g → ∃ z ∈ U, g z ≠ p z
  | k+1,U =>
    ∀ g, Q g → ∃ z ∈ U, g z ≠ p z ∧
      ∃ V ⊆ U, Hard p Q k V ∧ ∀ w ∈ V, if p z then w ≤ z else z ≤ w

private theorem stay (g : Test X Q) {z w : X} (b : Bool)
    (bad : g.ask z ≠ b) (side : if b then w ≤ z else z ≤ w) : g.ask w = g.ask z := by
  cases b with
  | false =>
    have l := g.mono (show z ≤ w from side)
    cases vz : g.ask z <;> cases vw : g.ask w <;> simp_all
    exact absurd l (by decide)
  | true =>
    have l := g.mono (show w ≤ z from side)
    cases vz : g.ask z <;> cases vw : g.ask w <;> simp_all
    exact absurd l (by decide)

theorem transcript {p : X → Bool} {k : ℕ} {U : Set X}
    (h : Hard p Q k U) (T : Tree Q k) :
    ∃ y ∈ U, ∃ x ∈ U, y ≤ x ∧ p y = false ∧ p x = true ∧ path T y = path T x := by
  induction T generalizing U with
  | last g =>
    rw [Hard] at h
    obtain ⟨⟨a,ha,pa,bot⟩,⟨b,hb,pb,top⟩,bad⟩ := h
    obtain ⟨z,hz,e⟩ := bad _ g.ok
    cases pz : p z with
    | false =>
      refine ⟨z,hz,b,hb,top z hz,pz,pb,?_⟩
      rw [path,path,stay g (w:=b) (p z) e (by simpa [pz] using top z hz)]
    | true =>
      refine ⟨a,ha,z,hz,bot z hz,pa,pz,?_⟩
      rw [path,path,stay g (w:=a) (p z) e (by simpa [pz] using bot z hz)]
  | next g branch ih =>
    rw [Hard] at h
    obtain ⟨z,_,e,V,sub,small,side⟩ := h _ g.ok
    have stable : ∀ w ∈ V, g.ask w = g.ask z := by
      intro w hw
      exact stay g (p z) e (side w hw)
    obtain ⟨y,hy,x,hx,l,py,px,same⟩ := ih (g.ask z) small
    exact ⟨y,sub hy,x,sub hx,l,py,px,by rw [path,path,stable y hy,stable x hx,same]⟩

#print axioms transcript

end OrderedQueries
