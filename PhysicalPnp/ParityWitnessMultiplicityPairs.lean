import PhysicalPnp.ParityWitnessMultiplicity
import PhysicalPnp.ParityWitnessPairs

/-! A witness-preserving bijection for b disjoint OR clauses forces 3^b
allowed parity errors. A local nonlinear repair map gives an onto decoder
with no parity checks if distinct hidden states may represent one witness. -/
namespace PhysicalPnp.ParityWitnessMultiplicity

open ParityCutRank (Space)
open ParityWitnessPairs (models)

theorem pairs_lower (A : Space h→ₗ[ZMod 2] Space t) (want : Space t) (allowed : Finset (Space t))
    (decode : ↥(accepted A want allowed)→↥(models b)) (bij : Function.Bijective decode) :
    3^b≤allowed.card := by
  have card : Fintype.card ↥(models b)=3^b := (Fintype.card_coe _).trans (ParityWitnessPairs.count b)
  have odd : Fintype.card ↥(models b)%2=1 := by rw [card,Nat.pow_mod]; simp
  simpa only [card] using parsimonious_lower A want allowed decode bij odd

abbrev Pair := ZMod 2 × ZMod 2

def repair (p : Pair) : Pair := if p=(0,0) then (0,1) else p

private theorem legal (p : Pair) : (repair p).1≠0 ∨ (repair p).2≠0 := by revert p; decide

/-- Affine maps satisfy the parallelogram equation on these four points. -/
theorem nonaffine : ¬∃ (L : Pair→ₗ[ZMod 2] Pair) (c : Pair),∀p,repair p=L p+c := by
  rintro ⟨L,c,h⟩
  have eq : repair (0,0)+repair (1,1)=repair (1,0)+repair (0,1) := by
    have split : ((1,1) : Pair)=(1,0)+(0,1) := by decide
    simp only [h,split,map_add,show ((0,0) : Pair)=0 from rfl,map_zero,zero_add]
    abel
  exact (by decide : repair (0,0)+repair (1,1)≠repair (1,0)+repair (0,1)) eq

def rows (b : ℕ) : Space (b+b) ≃ (Fin b→Pair) where
  toFun x i := (x (Fin.castAdd b i),x (Fin.natAdd b i))
  invFun rows := Fin.append (fun i=>(rows i).1) (fun i=>(rows i).2)
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := by funext i; simp only [Fin.append_left,Fin.append_right,Prod.mk.eta]

def expose (b : ℕ) (x : Space (b+b)) : Space (b+b) :=
  (rows b).symm (fun i=>repair (rows b x i))

@[simp] private theorem read_expose (b : ℕ) (x : Space (b+b)) (i : Fin b) :
    rows b (expose b x) i=repair (rows b x i) := by simp [expose]

theorem exposes_model (b : ℕ) (x : Space (b+b)) : expose b x∈models b := by
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro i
  change (rows b (expose b x) i).1≠0 ∨ (rows b (expose b x) i).2≠0
  rw [read_expose]
  exact legal _

private theorem row_nonzero (v : Space (b+b)) (good : v∈models b) (i : Fin b) :
    rows b v i≠(0,0) := by
  have h := (Finset.mem_filter.mp good).2 i
  change (rows b v i).1≠0 ∨ (rows b v i).2≠0 at h
  rintro eq
  simp_all

theorem fixes_models (b : ℕ) (v : Space (b+b)) (good : v∈models b) : expose b v=v := by
  apply (rows b).injective
  funext i
  simp only [read_expose,repair,if_neg (row_nonzero v good i)]

def noChecks (b : ℕ) : Space (b+b) →ₗ[ZMod 2] Space 0 := 0

theorem accept_all (b : ℕ) : accepted (noChecks b) 0 Finset.univ=Finset.univ := by
  ext x
  exact ⟨fun _=>Finset.mem_univ _,fun _=>(mem_accepted ..).mpr (Finset.mem_univ _)⟩

/-- The domain comprises every hidden Boolean word. There is one empty parity
label. The output is a model of the same positive binary clauses. -/
def nonlinear (b : ℕ) (x : ↥(accepted (noChecks b) 0 Finset.univ)) : ↥(models b) :=
  ⟨expose b x.val,exposes_model b x.val⟩

theorem covers (b : ℕ) : Function.Surjective (nonlinear b) := by
  intro v
  exact ⟨⟨v.val,by rw [accept_all]; exact Finset.mem_univ _⟩,Subtype.ext (fixes_models b v.val v.property)⟩

def localFiber (v : Pair) := Finset.univ.filter (fun x=>repair x=v)

private theorem local_count (v : Pair) :
    (localFiber v).card=if v=(0,0) then 0 else if v=(0,1) then 2 else 1 := by revert v; decide

def preimages (b : ℕ) (v : Space (b+b)) := Finset.univ.filter (fun x=>expose b x=v)

private def splitFiber (b : ℕ) (v : Space (b+b)) :
    ↥(preimages b v) ≃ ↥(Fintype.piFinset (fun i=>localFiber (rows b v i))) where
  toFun x := ⟨rows b x.val,Fintype.mem_piFinset.mpr fun i=>by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [←read_expose,(Finset.mem_filter.mp x.property).2]⟩
  invFun q := ⟨(rows b).symm q.val,by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply (rows b).injective
    funext i
    rw [read_expose,Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp q.property i)).2⟩
  left_inv x := Subtype.ext ((rows b).symm_apply_apply x.val)
  right_inv q := Subtype.ext ((rows b).apply_symm_apply q.val)

/-- The only doubled local output is 01. Its number of occurrences determines
the full multiplicity of each visible witness. -/
theorem preimage_count (b : ℕ) (v : Space (b+b)) (good : v∈models b) :
    (preimages b v).card=2^(Finset.univ.filter (fun i=>rows b v i=(0,1))).card := by
  rw [←Fintype.card_coe,Fintype.card_congr (splitFiber b v),Fintype.card_coe,Fintype.card_piFinset]
  simp_rw [local_count,if_neg (row_nonzero v good _)]
  simp [Finset.prod_ite]

def constantRows (b : ℕ) (v : Pair) := (rows b).symm (fun _=>v)

private theorem constant_good (b : ℕ) (v : Pair) (legal : v.1≠0 ∨ v.2≠0) : constantRows b v∈models b := by
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro i
  change (rows b (constantRows b v) i).1≠0 ∨ (rows b (constantRows b v) i).2≠0
  simpa only [constantRows,Equiv.apply_symm_apply] using legal

theorem contrasting_counts (b : ℕ) :
    (preimages b (constantRows b (0,1))).card=2^b ∧ (preimages b (constantRows b (1,0))).card=1 := by
  constructor
  · rw [preimage_count _ _ (constant_good _ _ (by decide))]
    simp [constantRows]
  · rw [preimage_count _ _ (constant_good _ _ (by decide))]
    simp [constantRows]

theorem zero_check_counts (b : ℕ) : (Finset.univ : Finset (Space 0)).card=1 ∧
    (accepted (noChecks b) 0 Finset.univ).card=4^b ∧ (models b).card=3^b := by
  refine ⟨by simp [Space,Fintype.card_fun],?_,ParityWitnessPairs.count b⟩
  rw [accept_all]
  calc
    _ = 2^(b+b) := by simp [Space,Fintype.card_fun,ZMod.card]
    _ = 4^b := by rw [←Nat.two_mul b,pow_mul]; norm_num

theorem exposes_raw_model (b : ℕ) (x : Space (b+b)) :
    (ParityWitnessPairs.formula b).eval ((ParityCutRank.word _).symm (expose b x))=true := by
  rw [←ParityWitnessPairs.represents_raw,Equiv.apply_symm_apply]
  exact exposes_model b x

end PhysicalPnp.ParityWitnessMultiplicity
