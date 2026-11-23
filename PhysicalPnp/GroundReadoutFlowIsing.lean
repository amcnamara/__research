import PhysicalPnp.GroundReadoutFlowClauses
import PhysicalPnp.SignedCutFlowBranch
import PhysicalPnp.SignedGroundMedian

/-! An ordinary attractive equality bond is one undirected unit edge. A unit
unary preference is one edge to its preferred terminal. Parallel records encode
integer multiplicities. The same construction allows arbitrary overlapping
binary truth tables to constrain the full set of ground states. -/
namespace PhysicalPnp.GroundReadoutFlow

open SignedCutFlow (Side Signed free terminal source sink extend double)
open GroundReadoutBinary (holds)

abbrev Unary (n k : ℕ) := Fin k→Fin n × Bool

def isingEnergy (G : Signed n m) (unary : Unary n k) (x : Side n) :=
  SignedCut.energy G x+∑p,HotChain.mismatch (x (unary p).1) (unary p).2

def unaryField (unary : Unary n k) (i : Fin n) (b : Bool) : ℕ :=
  ∑p,if (unary p).1=i then HotChain.mismatch b (unary p).2 else 0

theorem physical_energy (G : Signed n m) (unary : Unary n k) (x : Side n) :
    SignedGroundMedian.energy G (fun _=>1) (fun i b=>(unaryField unary i b:ℝ)) x=(isingEnergy G unary x:ℝ) := by
  have fields : (∑i,unaryField unary i (x i))=∑p,HotChain.mismatch (x (unary p).1) (unary p).2 := by
    unfold unaryField
    rw [Finset.sum_comm]
    simp
  simp only [SignedGroundMedian.energy,isingEnergy,one_mul,Nat.cast_add,SignedCut.energy,Nat.cast_sum]
  exact congrArg (_ + ·) (by exact_mod_cast fields)

def pairs (G : Signed n m) (unary : Unary n k) (j : Fin (m+k)) : Fin (n+2) × Fin (n+2) :=
  Sum.elim (fun e=>(free (G.left e),free (G.right e)))
    (fun p=>(free (unary p).1,terminal n (unary p).2)) (finSumFinEquiv.symm j)

def attractiveGraph (G : Signed n m) (unary : Unary n k) := double (pairs G unary)

def restrict (q : Side (n+2)) (i : Fin n) := q (free i)

theorem restrict_extend (x : Side n) : restrict (extend x)=x := funext (SignedCutFlow.extend_free x)

/-- Every terminal cut represents exactly one assignment of the original spins. -/
theorem extend_restrict (q : Side (n+2)) (hs : q (source n)=true) (ht : q (sink n)=false) :
    extend (restrict q)=q := by
  funext v
  by_cases old : v.val<n
  · exact SignedCutFlow.extend_free (restrict q) ⟨v.val,old⟩
  · have high := v.isLt
    by_cases mid : v.val=n
    · have eq : v=source n := Fin.ext mid
      rw [eq,SignedCutFlow.extend_source,hs]
    · have eq : v=sink n := Fin.ext (by change v.val=n+1; omega)
      rw [eq,SignedCutFlow.extend_sink,ht]

theorem attractive_cap (G : Signed n m) (attractive : ∀e,G.negative e=false) (unary : Unary n k)
    (q : Side (n+2)) (hs : q (source n)=true) (ht : q (sink n)=false) :
    SignedCutFlow.cap (attractiveGraph G unary) q=isingEnergy G unary (restrict q) := by
  have fixed (b : Bool) : q (terminal n b)=b := by cases b <;> simp [terminal,hs,ht]
  rw [attractiveGraph,SignedCutFlow.double_cap,←finSumFinEquiv.sum_comp (fun j=>
    HotChain.mismatch (q (pairs G unary j).1) (q (pairs G unary j).2)),Fintype.sum_sum_type]
  simp [pairs,isingEnergy,SignedCut.energy,SignedCut.cost,IsingSignedPatch.edgeCost,attractive,restrict,fixed]

def Ground (G : Signed n m) (unary : Unary n k) (x : Side n) :=
  ∀y : Side n,isingEnergy G unary x ≤ isingEnergy G unary y

def onFree (g : Readout n) : Readout (n+2) := ⟨free g.left,free g.right,g.table⟩

private theorem observes_free (goals : List (Readout n)) (q : Side (n+2)) :
    Observed (goals.map onFree) q ↔ Observed goals (restrict q) := by
  simp [Observed,onFree,restrict,accept]

def isingProgram (G : Signed n m) (unary : Unary n k) (goals : List (Readout n)) :=
  program (attractiveGraph G unary) (source n) (sink n) (goals.map onFree)

theorem ising_spec (G : Signed n m) (attractive : ∀e,G.negative e=false) (unary : Unary n k)
    (goals : List (Readout n)) (q : Side (n+2)) :
    holds (isingProgram G unary goals) q ↔ q (source n)=true ∧ q (sink n)=false ∧
      Ground G unary (restrict q) ∧ Observed goals (restrict q) := by
  rw [isingProgram,program_spec _ _ _ (SignedCutFlow.terminals_ne n),observes_free]
  constructor
  · rintro ⟨⟨hs,ht,least⟩,obs⟩
    refine ⟨hs,ht,fun y=>?_,obs⟩
    have bound := least (extend y) (SignedCutFlow.extend_source _) (SignedCutFlow.extend_sink _)
    rwa [attractive_cap G attractive unary q hs ht,
      attractive_cap G attractive unary _ (SignedCutFlow.extend_source y) (SignedCutFlow.extend_sink y),restrict_extend] at bound
  · rintro ⟨hs,ht,ground,obs⟩
    refine ⟨⟨hs,ht,fun y ys yt=>?_⟩,obs⟩
    rw [attractive_cap G attractive unary q hs ht,attractive_cap G attractive unary y ys yt]
    exact ground (restrict y)

theorem ising_program_length (G : Signed n m) (unary : Unary n k) (goals : List (Readout n)) :
    (isingProgram G unary goals).length≤2*(m+k)+2+4*goals.length := by
  simpa only [isingProgram,List.length_map,Nat.mul_comm (m+k) 2] using
    program_length (attractiveGraph G unary) (source n) (sink n) (goals.map onFree)

end PhysicalPnp.GroundReadoutFlow
