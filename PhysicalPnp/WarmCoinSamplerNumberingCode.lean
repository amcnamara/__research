import PhysicalPnp.WarmCoinSamplerNumbering

/-! Physical positions after numbering and the explicit binary body of the
public edge list, with the vertex count supplied by its numbered type. -/
namespace PhysicalPnp.WarmCoinSamplerNumbering

open LocalReferenceSpin (Formula)
open IsingPatchLayout (Point position track ends)
open IsingTwoTrackVerifier (order)
open FixedBathTickets (bits)

def point (F : Formula d) (i : Fin (vertices F)) : Point := position ((vertexIndex _).symm i)
def lane (F : Formula d) (i : Fin (vertices F)) : Bool := track ((vertexIndex _).symm i)

theorem point_lane (F : Formula d) : Function.Injective (fun i => (point F i,lane F i)) := by
  intro a b eq
  exact (vertexIndex _).symm.injective (IsingPatchLayout.layout_injective (order F) eq)

theorem nearest (F : Formula d) (e : Fin (bonds F)) :
    let a := point F ((network F).left e)
    let b := point F ((network F).right e)
    Nat.dist a.1 b.1 + Nat.dist a.2 b.2 = 1 := by
  simpa only [point,network,numberedSource,renameSource,IsingListPatch.ofNumbering,physical,SignedCut.ofPatch,
    SignedCut.ofListSource,Equiv.symm_apply_apply] using IsingPatchLayout.unit_distance ((bondIndex _).symm e)

def frame {n : ℕ} (r : IsingListPatch.Record n) : Fin (bits n+bits n+1)→Bool :=
  Fin.snoc ((Fin.appendEquiv (bits n) (bits n)) (FixedBathTickets.word r.left,FixedBathTickets.word r.right)) r.negative

def unframe {n : ℕ} (u : Fin (bits n+bits n+1)→Bool) : Option (IsingListPatch.Record n) := do
  let p := (Fin.appendEquiv (bits n) (bits n)).symm (Fin.init u)
  let l ← FixedBathTickets.draw n p.1
  let r ← FixedBathTickets.draw n p.2
  return ⟨l,r,u (Fin.last (bits n+bits n))⟩

theorem unframe_frame {n : ℕ} (r : IsingListPatch.Record n) : unframe (frame r)=some r := by
  simp only [unframe,frame,Fin.init_snoc,Fin.snoc_last,Equiv.symm_apply_apply,FixedBathTickets.draw_word]
  rfl

/-- Every record contains two fixed-width addresses and its bond sign. -/
def body (F : Formula d) : List Bool := (records F).flatMap (fun r=>List.ofFn (frame r))

theorem body_length (F : Formula d) : (body F).length=bonds F*(2*bits (vertices F)+1) := by
  simp only [body,List.length_flatMap,List.length_ofFn,List.map_const',List.sum_replicate_nat,records_length,two_mul]

theorem verifier_body (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let S := countPolynomial V w t
    (body F).length ≤ (S*(2*S+1)).eval x.length := by
  obtain ⟨v,b⟩ := verifier_counts V w t x
  dsimp only
  rw [body_length]
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_one]
  have logle (a : ℕ) : bits a≤a := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul b (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((logle _).trans v)) 1)

end PhysicalPnp.WarmCoinSamplerNumbering
