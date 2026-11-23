import PhysicalPnp.GroundReadoutGateOccurrences
import PhysicalPnp.WarmEqualityChainSize

/-! The smallest set of public spin addresses hitting every literal gate
in the original verifier. In each clause, consecutive gates share one
accumulator. Distinct clauses and their literal sockets admit no sharing. -/

namespace PhysicalPnp.GroundReadoutGate

open LocalReferenceSpin (Formula Spin Occ ClauseId Factor acc socket sites literal literalCount)
open GroundReadoutTernary (program)
open private wire_use from PhysicalPnp.LocalReferenceSpin
open private sum_clause_lengths from PhysicalPnp.LocalReferenceSpin
open private median_pair from PhysicalPnp.GroundReadoutGate

def Hits (F : Formula n) (pins : Finset (Spin F)) : Prop :=
  ∀ o : Occ F, ∃ v ∈ pins, v ∈ (program F (some (.gate o))).address

abbrev Groups (F : Formula n) := (c : ClauseId F) × Fin ((F[c].length+1)/2)
def minimum (F : Formula n) := ∑ c : ClauseId F, (F[c].length+1)/2

private def representative (F : Formula n) (g : Groups F) : Occ F :=
  ⟨g.1,⟨2*g.2.val,by have h := g.2.isLt; omega⟩⟩

/- A spin that appears in one of the even-indexed gates identifies that
gate's clause and pair number. This decoder may be partial on other spins. -/
private def owner (F : Formula n) (s : Spin F) : Option (ℕ × ℕ) :=
  match s with
  | .inl _ => none
  | .inr (.inl _) => match LocalReferenceSpin.neighbor F s 2 with
    | some (.gate o) => some (o.1.val,o.2.val/2)
    | _ => none
  | .inr (.inr ⟨c,j⟩) => some (c.val,j.val/2)

private theorem owner_socket (F : Formula n) (o : Occ F) :
    owner F (socket F o) = some (o.1.val,o.2.val/2) := by
  simp [owner,socket,LocalReferenceSpin.wire,LocalReferenceSpin.neighbor,wire_use]

private theorem owner_rep (F : Formula n) (g : Groups F) (v : Spin F)
    (hv : v ∈ (program F (some (.gate (representative F g)))).address) :
    owner F v=some (g.1.val,g.2.val) := by
  rcases g with ⟨c,k⟩
  change v∈[acc F c (representative F ⟨c,k⟩).2.castSucc,socket F (representative F ⟨c,k⟩),
    acc F c (representative F ⟨c,k⟩).2.succ] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · simp [owner,acc,representative]
  · rw [owner_socket]; simp [representative]
  · change some (c.val,(2*k.val+1)/2)=some (c.val,k.val)
    rw [show (2*k.val+1)/2=k.val by omega]

/-- Distinct even-numbered occurrence gates have disjoint address sets.
Every hitting set supplies a distinct pinned spin to each such gate. -/
theorem hits_lower (F : Formula n) (pins : Finset (Spin F)) (hit : Hits F pins) :
    minimum F ≤ pins.card := by
  have select (g : Groups F) : ∃ v : ↥pins, owner F v=some (g.1.val,g.2.val) := by
    obtain ⟨v,hv,hs⟩ := hit (representative F g)
    exact ⟨⟨v,hv⟩,owner_rep F g v hs⟩
  choose pick hp using select
  have inj : Function.Injective pick := by
    rintro ⟨c,j⟩ ⟨d,k⟩ eq
    have same := (hp ⟨c,j⟩).symm.trans ((congrArg (fun v : ↥pins => owner F v) eq).trans (hp ⟨d,k⟩))
    have pair := Option.some.inj same
    obtain rfl : c=d := Fin.ext (congrArg Prod.fst pair)
    obtain rfl : j=k := Fin.ext (congrArg Prod.snd pair)
    rfl
  simpa [minimum,Groups,Fintype.card_sigma] using Fintype.card_le_of_injective pick inj

def pairPin (F : Formula n) (g : Groups F) : Spin F :=
  acc F g.1 ⟨2*g.2.val+1,by have h := g.2.isLt; omega⟩

def standardPins (F : Formula n) : Finset (Spin F) := Finset.univ.image (pairPin F)

/-- One pin at each odd-numbered accumulator hits the two adjacent gates,
including the last unpaired gate of an odd-length clause. -/
theorem standard_hits (F : Formula n) : Hits F (standardPins F) := by
  rintro ⟨c,k⟩
  let g : Groups F := ⟨c,⟨k.val/2,by have h := k.isLt; omega⟩⟩
  refine ⟨pairPin F g,Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩,?_⟩
  change pairPin F g∈[acc F c k.castSucc,socket F ⟨c,k⟩,acc F c k.succ]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have step : 2*(k.val/2)+1 = k.val ∨ 2*(k.val/2)+1=k.val+1 := by omega
  rcases step with h|h
  · left; exact congrArg (acc F c) (Fin.ext h)
  · right; right; exact congrArg (acc F c) (Fin.ext h)

theorem standard_count (F : Formula n) : (standardPins F).card=minimum F := by
  apply Nat.le_antisymm _ (hits_lower _ _ (standard_hits F))
  simpa [standardPins,Groups,minimum,Fintype.card_sigma] using
    (Finset.card_image_le (s:=Finset.univ) (f:=pairPin F))

theorem half_literals (F : Formula n) (pins : Finset (Spin F)) (hit : Hits F pins) :
    literalCount F ≤ 2*pins.card := by
  have count : literalCount F≤2*minimum F := by
    rw [← sum_clause_lengths,minimum,Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => by omega
  exact count.trans (Nat.mul_le_mul_left 2 (hits_lower F pins hit))

private theorem chain_groups (n : ℕ) (b : Bool) (c : ClauseId (WarmEqualityChain.formula n b)) :
    ((WarmEqualityChain.formula n b)[c].length+1)/2=1 := by
  have mem := List.getElem_mem (l:=WarmEqualityChain.formula n b) c.isLt
  generalize (WarmEqualityChain.formula n b)[c] = clause at *
  change clause∈[[(0,true)],[(Fin.last n,b)]] ++ LocalCNF.each (fun i : Fin n => WarmEqualityChain.link i) at mem
  rcases List.mem_append.mp mem with l|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl <;> norm_num
  · obtain ⟨ls,m,inside⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    simp only [WarmEqualityChain.link,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl <;> norm_num

theorem chain_minimum (n : ℕ) (b : Bool) : minimum (WarmEqualityChain.formula n b)=2*n+2 := by
  simp only [minimum,chain_groups,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,WarmEqualityChain.clauses]

def restricted (F : Formula n) (pins : Finset (Spin F)) (fixed : Spin F→Bool) (o : Occ F) : Predicate :=
  fun x => ordered F o fun j => if ports F o j∈pins then fixed (ports F o j) else x j

private theorem depends_on_pair (r : Predicate) (i j : Fin 3)
    (locality : ∀ x y : Triple, x i=y i → x j=y j → r x=r y) : Closed r := by
  intro x y z hx hy hz
  let m := SignedGroundMedian.combine SignedGroundMedian.middle x y z
  have pair : (m i,m j)=(x i,x j) ∨ (m i,m j)=(y i,y j) ∨ (m i,m j)=(z i,z j) :=
    median_pair ..
  rcases pair with h|h|h
  · exact (locality _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)).trans hx
  · exact (locality _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)).trans hy
  · exact (locality _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)).trans hz

/-- For every assignment of the pins, the local table is majority closed
exactly when its address list contains a pin. The claim concerns these
original tables individually before global constraint propagation. -/
theorem restricted_closed_iff (F : Formula n) (pins : Finset (Spin F)) (fixed : Spin F→Bool) (o : Occ F) :
    Closed (restricted F pins fixed o) ↔ ∃ v∈pins, v∈(program F (some (.gate o))).address := by
  rw [occurrence_addresses]
  have eq : (∃ v∈pins, v∈List.ofFn (ports F o)) ↔ ∃ j, ports F o j∈pins := by
    constructor
    · rintro ⟨v,h,m⟩
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
      exact ⟨j,h⟩
    · rintro ⟨j,h⟩; exact ⟨_,h,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  rw [eq]
  constructor
  · intro closed
    by_contra! no
    have same : restricted F pins fixed o=ordered F o := by
      funext x; simp [restricted,no]
    rw [same] at closed
    exact occurrence_not_closed F o closed
  · rintro ⟨p,member⟩
    apply depends_on_pair _ (first p) (second p)
    intro x y hx hy
    apply congrArg (ordered F o)
    funext j
    have cover : j=p ∨ j=first p ∨ j=second p := by
      fin_cases p <;> fin_cases j <;> decide
    rcases cover with rfl|rfl|rfl
    · simp [member]
    · rw [hx]
    · rw [hy]

theorem hits_iff_closed (F : Formula n) (pins : Finset (Spin F)) (fixed : Spin F→Bool) :
    Hits F pins ↔ ∀ o, Closed (restricted F pins fixed o) :=
  forall_congr' fun o => (restricted_closed_iff F pins fixed o).symm

end PhysicalPnp.GroundReadoutGate
