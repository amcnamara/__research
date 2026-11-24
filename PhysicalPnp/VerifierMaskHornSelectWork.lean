import PhysicalPnp.VerifierMaskHornSelect
import PhysicalPnp.VerifierCoverSearchMeter
import PhysicalPnp.VerifierMaskHornGraphWork

/-! The full-file search with the executable graph writer, measured cuts
and metered Horn propagation. The same minimum cut supplies the candidate
and the price on each branch. All budgets use the original raw bit length. -/
namespace PhysicalPnp.VerifierMaskHornSelect

open Std.Sat VerifierMaskHornGraph
open ClauseEnergyPolynomial (Meter)
open VerifierCoverSearch (nodeReserve)

private def seek {v : ℕ} (E : VerifierCoverRelax.Edges (v*2)) (k : ℕ) :=
  VerifierCoverSearch.measured (VerifierCoverSearch.cutQuery E) (2*(v+k))

private theorem seek_value (F : CNF (Fin v)) (k : ℕ) :
    (seek (numberedEdges F) k).value=(coverReport F k).answer :=
  VerifierCoverSearch.measured_value ..

private theorem seek_work (F : CNF (Fin v)) (k : ℕ) :
    (seek (numberedEdges F) k).work≤(1+4*v*4^k)*
      (VerifierCoverRelax.workBound (v*2) (numberedEdges F).length+nodeReserve (v*2)) := by
  apply (VerifierCoverSearch.measured_work _ _ _ (fun p=>VerifierCoverRelax.work_bound (numberedEdges F) p)).trans
  exact Nat.mul_le_mul_right _ (cover_probes F k)

/-- Constructing the signed finite set and both deletion indicators uses
at most 2v candidate labels per lookup. The reserve also covers scanning
those sets to initialize the dense orientation. -/
def decodeReserve (v : ℕ) := 16*(v+1)^3

def denseMeter (F : CNF (Fin v)) (k : ℕ) : Meter (Option (Vector Bool v)) :=
  let g := graphReport F
  let s := seek g.value k
  let charge := g.work+s.work+decodeReserve v
  match s.value with
  | none => ⟨none,charge⟩
  | some a =>
    let C := signedCover (VerifierCoverRelax.selected a)
    let r := VerifierMaskHornRecovery.metered F (deletions C) (orientation C)
    ⟨r.value,charge+r.work⟩

theorem denseMeter_value (F : CNF (Fin v)) (k : ℕ) : (denseMeter F k).value=dense F k := by
  cases h : (coverReport F k).answer <;>
    simp [denseMeter,dense,graph_value,seek_value,cover,h,VerifierMaskHornRecovery.metered_value]

def cutBudget (L : ℕ) :=
  VerifierCoverRelax.workBound (L*2) (L+L^2)+nodeReserve (L*2)

def hornBudget (L : ℕ) := VerifierMaskHornRecovery.branchBudget L L+2*(L+1)

/-- A polynomial in the input bit length with fixed nonnegative coefficients. -/
def denseScale (L : ℕ) :=
  graphBound L+(1+4*L)*cutBudget L+decodeReserve L+(L+1)*(L+6)+hornBudget L

private theorem raw_records (F : CNF α) : LocalCNF.records F=F.length+(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change 1+c.length+LocalCNF.records cs=cs.length+1+(c.length+(cs.map List.length).sum)
    omega

private theorem cut_mono {v m L : ℕ} (vars : v≤L) (edges : m≤L+L^2) :
    VerifierCoverRelax.workBound (v*2) m+nodeReserve (v*2)≤cutBudget L := by
  unfold cutBudget VerifierCoverRelax.workBound VerifierCoverRelax.arcCount VerifierCoverRelax.heavy
    SignedCutFlow.flowBound nodeReserve
  dsimp only
  gcongr

private theorem horn_mono {v r L : ℕ} (vars : v≤L) (size : r≤L) :
    VerifierMaskHornRecovery.branchBudget v r+2*(v+1)≤hornBudget L := by
  unfold hornBudget VerifierMaskHornRecovery.branchBudget
  gcongr

theorem denseMeter_work (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (k : ℕ) : (denseMeter p.formula k).work≤denseScale x.length*4^k := by
  let L := x.length
  let v := p.names.length
  let F := p.formula
  have size:=SpectralRawFormula.parse_budget x p parsed
  have vars : v≤L := by dsimp [L,v]; omega
  have records : LocalCNF.records F≤L := by rw [raw_records]; dsimp [F,L]; omega
  have g : (graphReport F).work≤graphBound L := graph_raw_work x p parsed
  have s := (seek_work F k).trans (Nat.mul_le_mul (by rfl)
    (cut_mono vars (raw_graph_size x p parsed).2))
  have cap : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  have two : 2^k≤4^k := Nat.pow_le_pow_left (by decide) _
  have branch : 1+4*v*4^k≤(1+4*L)*4^k := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add cap (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vars))
  have one (b : ℕ) : b≤b*4^k := by simpa using Nat.mul_le_mul_left b cap
  have seekLimit : (seek (numberedEdges F) k).work≤((1+4*L)*cutBudget L)*4^k := by
    exact s.trans ((Nat.mul_le_mul_right _ branch).trans_eq (by ring))
  have graph := g.trans (one _)
  have dec : decodeReserve v≤decodeReserve L*4^k := by
    apply le_trans _ (one _)
    unfold decodeReserve
    gcongr
  have setup : (v+1)*(v+6)≤((L+1)*(L+6))*4^k := by apply le_trans _ (one _); gcongr
  have expand : denseScale L*4^k=graphBound L*4^k+((1+4*L)*cutBudget L)*4^k+
      decodeReserve L*4^k+((L+1)*(L+6))*4^k+hornBudget L*4^k := by unfold denseScale; ring
  change (denseMeter F k).work≤denseScale L*4^k
  rw [expand]
  simp only [denseMeter,graph_value,seek_value]
  cases found : (coverReport F k).answer with
  | none =>
    dsimp only
    change _+decodeReserve v≤_
    omega
  | some a =>
    let C := signedCover (VerifierCoverRelax.selected a)
    have chosen : cover F k=some C := by simp [cover,found,C]
    have card := deletion_bound F k C chosen
    have horn := VerifierMaskHornRecovery.metered_work F (deletions C) (orientation C)
    have leaves : 2^(deletions C).card≤4^k := (Nat.pow_le_pow_right (by decide) card).trans two
    have leaf := Nat.mul_le_mul leaves (horn_mono vars records)
    rw [mul_comm (4^k)] at leaf
    change _+decodeReserve v+(VerifierMaskHornRecovery.metered F (deletions C) (orientation C)).work≤_
    change _≤(v+1)*(v+6)+2^(deletions C).card*(VerifierMaskHornRecovery.branchBudget v (LocalCNF.records F)+2*(v+1)) at horn
    omega

end PhysicalPnp.VerifierMaskHornSelect
