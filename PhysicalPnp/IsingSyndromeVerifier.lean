import PhysicalPnp.IsingSyndromeCost
import PhysicalPnp.IsingGrid

/-! Apply cycle-syndrome counting directly to finite signed bond records.
Complementary star bonds make a connected spanning tree available for every input.
All of their contributions sum to one fixed unit per original spin. -/
namespace PhysicalPnp.IsingSyndromeVerifier

open IsingSyndrome (Bits Edge)
open IsingGates (Lit Bond)
open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns)

def star : (n : ℕ) → IsingSyndrome.Tree n
  | 0 => .root
  | n+1 => .attach (star n) 0 false

/-- The pair is the graph vertex and its literal polarity. Constants use the reference vertex. -/
def endpoint : Lit (Fin n) → Fin (n+1) × Bool
  | .const b => (0,b)
  | .spin i s => (i.succ,s)

def edge (bond : Bond (Fin n)) : Edge (n+1) :=
  ⟨(endpoint bond.left).1, (endpoint bond.right).1, (endpoint bond.left).2 ^^ (endpoint bond.right).2⟩

private theorem endpoint_value (l : Lit (Fin n)) (x : Bits (n+1)) (ref : x 0=false) :
    l.eval (Fin.tail x) = (x (endpoint l).1 ^^ (endpoint l).2) := by
  cases l with
  | const b => simp [endpoint, ref]
  | spin i b => cases b <;> cases h : x i.succ <;> simp [endpoint, Fin.tail, h]

theorem bond_value (g : Bond (Fin n)) (x : Bits (n+1)) (ref : x 0=false) :
    (if (edge g).bad x then 1 else 0) = g.cost (Fin.tail x) := by
  rw [IsingGates.Bond.cost, endpoint_value g.left x ref, endpoint_value g.right x ref]
  simp only [edge, IsingSyndrome.Edge.bad, HotChain.mismatch]
  have binary : ∀ a b c d : Bool, (if (a ^^ b ^^ (c ^^ d)) then (1:ℕ) else 0) =
      (if (a ^^ c) = (b ^^ d) then 0 else 1) := by decide
  exact binary ..

def neutral (T : IsingSyndrome.Tree n) (es : List (Edge (n+1))) : Vector (Edge (n+1)) (n+es.length) :=
  ⟨(((IsingSyndrome.treeEdges T).map IsingSyndrome.Edge.opposite) ++ es).toArray,
    by simp [IsingSyndrome.tree_size]⟩

theorem neutral_energy (T : IsingSyndrome.Tree n) (es : List (Edge (n+1))) (x : Bits (n+1)) :
    IsingSyndrome.energy T (neutral T es) x = n+(es.filter (fun e => e.bad x)).length := by
  rw [IsingSyndrome.raw_energy, IsingSyndrome.rawEdges]
  have list : (neutral T es).toList = (IsingSyndrome.treeEdges T).map IsingSyndrome.Edge.opposite ++ es := by
    simp [neutral]
  rw [list, ← List.append_assoc, List.filter_append, List.length_append, IsingSyndrome.complementary_pairs,
    IsingSyndrome.tree_size]

def listEnergy (gs : List (Bond (Fin n))) (x : Bits n) := (gs.map (fun g => g.cost x)).sum

theorem list_energy (gs : List (Bond (Fin n))) (x : Bits (n+1)) (ref : x 0=false) :
    IsingSyndrome.energy (star n) (neutral (star n) (gs.map edge)) x = n+listEnergy gs (Fin.tail x) := by
  rw [neutral_energy]
  apply congrArg (n+·)
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have val := bond_value g x ref
    cases h : (edge g).bad x <;> simp [h] at val <;>
      simp only [List.map_cons, List.filter_cons, h, listEnergy, List.sum_cons, cond_true, cond_false,
        Bool.false_eq_true, if_false, if_true, List.length_cons] at ih ⊢ <;> omega

/-- Exact energy-b count from an arbitrary signed literal-bond list. No forest is supplied. -/
def solve (gs : List (Bond (Fin n))) (b : ℕ) :=
  IsingSyndrome.count (star n) (neutral (star n) (gs.map edge)) (n+b)

theorem solve_correct (gs : List (Bond (Fin n))) (b : ℕ) :
    solve gs b = Fintype.card {x : Bits n // listEnergy gs x=b} := by
  unfold solve
  rw [IsingSyndrome.count_correct _ _ _ false]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨Fin.tail x.val, by
      have h := x.property.2
      rw [list_energy gs x.val x.property.1] at h
      omega⟩
    invFun := fun y => ⟨Fin.cons false y.val, Fin.cons_zero .., by
      rw [list_energy _ _ (Fin.cons_zero ..), Fin.tail_cons, y.property]⟩
    left_inv := fun x => Subtype.ext (by
      change Fin.cons false (Fin.tail x.val) = x.val
      exact (congrArg (fun z => Fin.cons z (Fin.tail x.val)) x.property.1).symm.trans
        (Fin.cons_self_tail x.val))
    right_inv := fun y => by
      apply Subtype.ext
      funext j
      exact @Fin.cons_succ n (fun _ => Bool) false y.val j }

private def prodIndex (a : α ≃ Fin u) (b : β ≃ Fin v) : α × β ≃ Fin (u*v) :=
  (a.prodCongr b).trans finProdFinEquiv

private def sumIndex (a : α ≃ Fin u) (b : β ≃ Fin v) : α ⊕ β ≃ Fin (u+v) :=
  (a.sumCongr b).trans finSumFinEquiv

def spinCount (v m : ℕ) := v*(m+1)+(v+1)*(m*3)
def termCount (v m : ℕ) := v*m+(v*(m*3)+(m*3+m))

private def bitShape (v m : ℕ) : PlanarSpinGrid.Bit v m ≃
    (Fin v × Fin (m+1)) ⊕ (Fin (v+1) × Fin m × Fin 3) where
  toFun
    | .horizontal i j => .inl (i,j)
    | .vertical i j k => .inr (i,j,k)
  invFun
    | .inl (i,j) => .horizontal i j
    | .inr (i,j,k) => .vertical i j k
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def termShape (v m : ℕ) : PlanarSpinGrid.Term v m ≃
    (Fin v × Fin m) ⊕ (Fin v × Fin m × Fin 3) ⊕ (Fin m × Fin 3) ⊕ Fin m where
  toFun
    | .horizontal i j => .inl (i,j)
    | .vertical i j k => .inr (.inl (i,j,k))
    | .bind j k => .inr (.inr (.inl (j,k)))
    | .gate j => .inr (.inr (.inr j))
  invFun
    | .inl (i,j) => .horizontal i j
    | .inr (.inl (i,j,k)) => .vertical i j k
    | .inr (.inr (.inl (j,k))) => .bind j k
    | .inr (.inr (.inr j)) => .gate j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|(_|_)) <;> rfl

/-- Explicit arithmetic addresses; neither an arbitrary enumeration nor a search is required. -/
def spinIndex (v m : ℕ) : PlanarSpinGrid.Bit v m ≃ Fin (spinCount v m) :=
  (bitShape v m).trans (sumIndex (prodIndex (.refl _) (.refl _))
    (prodIndex (.refl _) (prodIndex (.refl _) (.refl _))))

def termIndex (v m : ℕ) : PlanarSpinGrid.Term v m ≃ Fin (termCount v m) :=
  (termShape v m).trans (sumIndex (prodIndex (.refl _) (.refl _))
    (sumIndex (prodIndex (.refl _) (prodIndex (.refl _) (.refl _)))
      (sumIndex (prodIndex (.refl _) (.refl _)) (.refl _))))

def edgeIndex (F : Formula d) : IsingGrid.Edge F ≃ Fin (termCount (rows F) (columns F)*9) :=
  prodIndex (termIndex _ _) (.refl _)

def renameLit (f : V → W) : Lit V → Lit W
  | .const b => .const b
  | .spin i p => .spin (f i) p

def renameBond (f : V → W) (b : Bond V) : Bond W := ⟨renameLit f b.left, renameLit f b.right⟩

private theorem rename_cost (f : V → W) (g : Bond V) (x : W → Bool) : (renameBond f g).cost x = g.cost (x ∘ f) := by
  have lit (l : Lit V) : (renameLit f l).eval x = l.eval (x ∘ f) := by cases l <;> rfl
  simp [renameBond, IsingGates.Bond.cost, lit]

/-- The actual ordered signed-interaction labels emitted by the raw verifier compiler. -/
def records (F : Formula d) : List (Bond (Fin (spinCount (rows F) (columns F)))) :=
  List.ofFn (fun i : Fin (termCount (rows F) (columns F)*9) =>
    renameBond (spinIndex _ _) (IsingGrid.bond F ((edgeIndex F).symm i)))

theorem records_energy (F : Formula d) (x : Bits (spinCount (rows F) (columns F))) :
    listEnergy (records F) x = IsingGrid.energy F (x ∘ spinIndex _ _) := by
  rw [listEnergy, records, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, rename_cost]
  exact (edgeIndex F).symm.sum_comp (fun e => (IsingGrid.bond F e).cost (x ∘ spinIndex _ _))

/-- The exact cycle rank for the universal star includes one complementary star chord per spin. -/
theorem rank (F : Formula d) :
    spinCount (rows F) (columns F)+(records F).length =
      Fintype.card (IsingGrid.Bit F)+9*PlanarVerifierReadout.maxEnergy F := by
  have v := Fintype.card_congr (spinIndex (rows F) (columns F))
  have e := Fintype.card_congr (edgeIndex F)
  rw [IsingGrid.edge_count] at e
  simp only [Fintype.card_fin] at v e
  simp only [records, List.length_ofFn]
  exact congrArg₂ Nat.add v.symm e.symm

theorem solve_grid (F : Formula d) (b : ℕ) :
    solve (records F) b = Fintype.card {s : IsingGrid.State F // IsingGrid.energy F s=b} := by
  rw [solve_correct]
  apply Fintype.card_congr
  apply ((spinIndex (rows F) (columns F)).arrowCongr (Equiv.refl Bool)).symm.subtypeEquiv
  intro x
  change listEnergy (records F) x=b ↔ IsingGrid.energy F (x ∘ spinIndex _ _)=b
  rw [records_energy]

private def split (F : Formula d) : {s : IsingGrid.State F // IsingGrid.energy F s=IsingGrid.offset F} ≃
    IsingGrid.Ground F false ⊕ IsingGrid.Ground F true where
  toFun x := if h : x.val (IsingGrid.readBit F)=true then .inr ⟨⟨x.val,h⟩,x.property⟩
    else .inl ⟨⟨x.val,Bool.eq_false_of_not_eq_true h⟩,x.property⟩
  invFun
    | .inl x => ⟨x.val.val,x.property⟩
    | .inr x => ⟨x.val.val,x.property⟩
  left_inv x := by by_cases h : x.val (IsingGrid.readBit F)=true <;> simp [h]
  right_inv x := by
    rcases x with x|x
    · simp [x.val.property]
    · simp [x.val.property]

def witnessCount (F : Formula d) := solve (records F) (IsingGrid.offset F)-1

theorem formula_count (F : Formula d) : witnessCount F = Fintype.card (ParsimoniousCNF.Models F) := by
  rw [witnessCount, solve_grid, Fintype.card_congr (split F), Fintype.card_sum,
    IsingGrid.off_count, IsingGrid.on_count]
  omega

theorem verifier_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    witnessCount (ParsimoniousCNF.verifierCNF V x w t) = Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  (formula_count _).trans (ParsimoniousCNF.model_count V x w t total)

/-- The raw star adapter copies j old tree labels when it appends vertex j+1. -/
def copiedEdges : ℕ → ℕ
  | 0 => 0
  | n+1 => copiedEdges n+n

theorem copies_bound (n : ℕ) : 2*copiedEdges n+n=n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copiedEdges]; nlinarith only [ih]

/-- Logical work for a supplied label list. The extra charges cover both signed
endpoint decodings, star construction, copying indexed records, and constructing the chord vector.
Producing the input CNF and compiling it to the signed label list precede this meter. -/
def meteredSolve (gs : List (Bond (Fin n))) (b : ℕ) : Frontier.Meter ℕ :=
  let T := star n
  let chords := neutral T (gs.map edge)
  let out := IsingSyndrome.meteredCount T chords (n+b)
  ⟨out.value, out.work+8*copiedEdges n+16*(n+gs.length+1)⟩

theorem metered_solve (gs : List (Bond (Fin n))) (b : ℕ) : (meteredSolve gs b).value=solve gs b := by
  exact IsingSyndrome.metered_value ..

theorem raw_work (gs : List (Bond (Fin n))) (b : ℕ) :
    let k := n+gs.length
    (meteredSolve gs b).work ≤ 2*k+1+n*(12*k+2) +
      (n+1)*IsingSyndrome.layerBound k (min (n+b) (n+k)) + k+4 +
      4*n^2+16*(n+gs.length+1) := by
  dsimp only
  have dp := IsingSyndrome.count_work (star n) (neutral (star n) (gs.map edge)) (n+b)
  simp only [List.length_map] at dp
  have copies := copies_bound n
  change (IsingSyndrome.meteredCount (star n) (neutral (star n) (gs.map edge)) (n+b)).work +
    8*copiedEdges n+16*(n+gs.length+1) ≤ _
  omega

private def triangle : List (Bond (Fin 3)) := [
  ⟨.spin 0 false, .spin 1 false⟩, ⟨.spin 1 false, .spin 2 false⟩, ⟨.spin 2 false, .spin 0 true⟩]

#guard (List.range 4).map (solve triangle) == [0,6,0,2]
#guard solve ([⟨.const false, .const true⟩] : List (Bond (Fin 0))) 1 == 1

end PhysicalPnp.IsingSyndromeVerifier
