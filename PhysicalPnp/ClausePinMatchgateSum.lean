import PhysicalPnp.ClausePinMatchgateIdentities

/-! The public switch is the sum of precisely two signed matchgate signatures.
The explicit matching graphs use the four boundary pins and a disjoint
internal edge. All possible boundary edges join neighboring pins 0--1 or
2--3 in the natural order. -/
namespace PhysicalPnp.ClausePinMatchgate

def pairCopies (K : Type*) [Zero K] [One K] : Tensor K :=
  indicator K (fun a b c d=>(a==b) && (c==d))
def negativeFull (K : Type*) [Ring K] : Tensor K :=
  fun a b c d=>if a && b && c && d then -1 else 0

private theorem map_alternating {R S : Type*} [Ring R] [Ring S] (h : R→+*S) (v : α→R) (xs : List α) :
    alternating (fun i=>h (v i)) xs=h (alternating v xs) := by
  induction xs with
  | nil=>simp [alternating]
  | cons i xs ih=>simp [alternating,ih]

def mapTensor {R S : Type*} [Ring R] [Ring S] (h : R→+*S) (f : Tensor R) : Tensor S :=
  fun a b c d=>h (f a b c d)

theorem map_mgi {R S : Type*} [Ring R] [Ring S] (h : R→+*S) (f : Tensor R) (law : MGI f) :
    MGI (mapTensor h f) := by
  intro x y
  change alternating (fun i=>h (atWord f (toggle x i)) * h (atWord f (toggle y i))) _=0
  simp only [←map_mul,map_alternating]
  rw [law x y,map_zero]

variable {K : Type*} [Field K]

theorem copies_mgi : MGI (pairCopies K) := by
  have law : MGI (pairCopies ℤ) := by unfold MGI; decide +kernel
  have eq : mapTensor (Int.castRingHom K) (pairCopies ℤ)=pairCopies K := by
    funext a b c d
    change ((Int.castRingHom K) (if _ then 1 else 0))=if _ then 1 else 0
    split <;> simp_all
  exact eq ▸ map_mgi _ _ law

theorem full_mgi : MGI (negativeFull K) := by
  have law : MGI (negativeFull ℤ) := by unfold MGI; decide +kernel
  have eq : mapTensor (Int.castRingHom K) (negativeFull ℤ)=negativeFull K := by
    funext a b c d
    change ((Int.castRingHom K) (if _ then -1 else 0))=if _ then -1 else 0
    split <;> simp_all
  exact eq ▸ map_mgi _ _ law

theorem two_terms : pairCopies K+negativeFull K=switch K := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pairCopies,negativeFull,switch,indicator,pinBits,
    ClauseTwoTerminal.Pins.readRow]

/-- Number of local field-valued matchgate summands in the fixed boundary order. -/
def Terms (f : Tensor K) (n : ℕ) := ∃ fs : List (Tensor K),
  fs.length=n ∧ (∀g∈fs,MGI g) ∧ fs.sum=f

theorem minimum_two : Terms (switch K) 2 ∧ ∀n,Terms (switch K) n→2≤n := by
  constructor
  · refine ⟨[pairCopies K,negativeFull K],rfl,?_,?_⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact copies_mgi
      · exact List.mem_singleton.mp m ▸ full_mgi
    · simpa using (two_terms (K:=K))
  · rintro n ⟨fs,rfl,terms,total⟩
    cases fs with
    | nil=>
      have z := congrArg (fun f : Tensor K=>f false false false false) total
      exact (zero_ne_one (by exact z : (0:K)=1)).elim
    | cons g gs=>
      cases gs with
      | nil=>
        have m := terms g List.mem_cons_self
        have same : g=switch K := by simpa using total
        have natural : order (Equiv.refl (Fin 4)) (switch K)=switch K := rfl
        exact (no_order (Equiv.refl (Fin 4)) (natural.symm ▸ (same ▸ gate_of_mgi g m))).elim
      | cons h hs=>simp

namespace Graph

/-- Vertices 0 through 3 are the cyclically ordered boundary; 4 and 5 are
internal. The three available edges are disjoint. -/
inductive Edge | first | second | inside
deriving Fintype, DecidableEq

def incident : Edge→Fin 6→Bool
  | .first,i=>decide (i.val<2)
  | .second,i=>decide (2 ≤ i.val ∧ i.val<4)
  | .inside,i=>decide (4 ≤ i.val)

def required (x : Word) (v : Fin 6) : Bool := if h : v.val<4 then !x ⟨v.val,h⟩ else true

/-- Select edges only from the indicated subgraph. Every undeleted boundary
vertex and both internal vertices must have degree one, all deleted vertices
degree zero. The weight of a matching is the product of its edge weights. -/
def signature (edges : Finset Edge) (weight : Edge→ℤ) : Tensor ℤ := fun a b c d=>
  let x : Word := ![a,b,c,d]
  ∑ m∈edges.powerset,if ∀v : Fin 6,(m.filter (fun e=>incident e v)).card=(if required x v then 1 else 0)
    then ∏ e∈m,weight e else 0

theorem copies_graph : signature Finset.univ (fun _=>1)=pairCopies ℤ := by
  funext a b c d
  revert a b c d; decide +kernel

theorem negative_graph : signature {.inside} (fun _=>-1)=negativeFull ℤ := by
  funext a b c d
  revert a b c d; decide +kernel

end Graph
end PhysicalPnp.ClausePinMatchgate
