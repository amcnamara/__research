import PhysicalPnp.ClauseFrontierForestCycleFallback
import PhysicalPnp.IsingLocalHierarchy

/-! The forest obstruction and exhaustive fallback occur on ordinary binary
files. Variable names can be injected arbitrarily and the public clauses can
be presented in any order. The canonical files have linear record counts. -/
namespace PhysicalPnp.ClauseFrontierForestCycle

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseFrontierAffine (projected)
open ClauseFrontierForest (minimum plan solve)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

def file (n : ℕ) := HistoryCNF.serialize (formula n)

/-- In any selected bank the two rows on just one data site contradict each
other. Thus sixteen publicly identified clauses already give a refutation,
regardless of the number of other data sites. -/
def core (n : ℕ) : Formula (sites n) :=
  ((Transmission.assignments 3).product [false,true]).map (fun p=>row (p.1,(0 : Fin (n+2)),p.2))

theorem small_refutation (n : ℕ) : (core n).length=16 ∧
    (∀c∈core n,c∈formula n) ∧ ∀x,(core n).eval x=false := by
  refine ⟨?_,?_,?_⟩
  · have len := List.length_product (Transmission.assignments 3) [false,true]
    change ((Transmission.assignments 3).product [false,true]).length=_ at len
    simp [core,len,Transmission.length_assignments]
  · intro c mem
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp mem
    exact row_mem _
  · intro x; apply Bool.eq_false_iff.mpr; intro all_
    let i : Fin (n+2) := 0
    let bank := fun j=>x (addr n j)
    let b:=x (data i)
    let l : Label n := (bank,i,b)
    have hc : row l∈core n := by
      apply List.mem_map.mpr
      refine ⟨(bank,b),?_,rfl⟩
      cases b <;> simp [Transmission.mem_assignments]
    have hit:=List.all_eq_true.mp all_ (row l) hc
    rw [(row_false l x).mpr ⟨fun _=>rfl,rfl⟩] at hit
    contradiction

theorem records (n : ℕ) : LocalCNF.records (formula n)=80*(n+2) := by
  have fixed (F : Formula (sites n)) (h : ∀c∈F,c.length=4) : LocalCNF.records F=5*F.length := by
    induction F with
    | nil=>rfl
    | cons c cs ih=>
      change 1+c.length+LocalCNF.records cs=5*(cs.length+1)
      rw [h c List.mem_cons_self,ih (fun d hd=>h d (List.mem_cons_of_mem _ hd))]
      omega
  rw [fixed _ (fun c hc=>by obtain ⟨l,_,rfl⟩:=List.mem_map.mp hc; simp [row]),rows]
  omega

theorem file_length (n : ℕ) :
    (file n).length ≤ 1+(2*(sites n).size+3)*(80*(n+2)) := by
  simpa only [file,records] using HistoryCNF.serialize_length (formula n)

/-- Actual parser, branch guards and tested-assignment count. The hypothesis
allows any injective spelling, any clause order, and all files parsing to it. -/
theorem raw_presented (n : ℕ) (G : Formula (sites n)) (order : G.Perm (formula n))
    (f : Fin (sites n) ↪ ℕ) (w : Word) (source : HistoryCNF.parse w=some (G.relabel f)) :
    ∃p,SpectralRawFormula.parse w=some p ∧ minimum p.formula=0 ∧
      (plan p.formula).certified=false ∧ solve p.formula=(projected p.formula).result ∧
      (projected p.formula).result=none ∧ (projected p.formula).tested=2^(n+5) ∧
      ClauseFrontierForest.raw w=none ∧ HistoryCNF.binarySATLanguage w=false := by
  have c:=(control n).perm order
  let p:=SpectralRawFormula.pack (G.relabel f)
  have parsed : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,source,p]
  obtain ⟨e,same,_⟩:=ClauseOccurrenceQuotient.packing_names G c.used f
  have packed : Control p.formula := same ▸ c.rename e
  obtain ⟨zero,uncert,call,no,number⟩:=packed.executed
  have dim : p.names.length=n+5 := by
    have h:=Fintype.card_congr e
    simp only [Fintype.card_fin] at h
    change 3+(n+2)=p.names.length at h
    omega
  have answer : ClauseFrontierForest.raw w=none := by simp [ClauseFrontierForest.raw,parsed,call,no]
  exact ⟨p,parsed,zero,uncert,call,no,number.trans (congrArg (2^·) dim),answer,
    by rw [←ClauseFrontierForest.raw_verdict,answer]; rfl⟩

theorem raw_exact (n : ℕ) :
    ∃p,SpectralRawFormula.parse (file n)=some p ∧ minimum p.formula=0 ∧
      (plan p.formula).certified=false ∧ solve p.formula=(projected p.formula).result ∧
      (projected p.formula).result=none ∧ (projected p.formula).tested=2^(n+5) ∧
      ClauseFrontierForest.raw (file n)=none ∧ HistoryCNF.binarySATLanguage (file n)=false :=
  raw_presented n _ (.refl _) ⟨Fin.val,Fin.val_injective⟩ _ (HistoryCNF.parse_serialize _)

private theorem coarse_bits (n : ℕ) : (file n).length+1≤1202*(n+2)^2 := by
  have s : (sites n).size≤sites n := Nat.size_le.mpr Nat.lt_two_pow_self
  have a : 2*(sites n).size+3≤15*(n+2) := by change (sites n).size≤3+(n+2) at s; omega
  have mult:=Nat.mul_le_mul_right (80*(n+2)) a
  have len:=file_length n
  nlinarith

/-- Even a polynomial in the complete binary input length is eventually
smaller than the executed fallback's original-assignment check count. -/
theorem raw_growth (C d : ℕ) : ∃N : ℕ,∀n≥N,∃p,SpectralRawFormula.parse (file n)=some p ∧
    C*((file n).length+1)^d < (projected p.formula).tested := by
  obtain ⟨N,limit⟩:=Filter.eventually_atTop.mp (pow_dominates (C*1202^d) (2*d))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨p,parsed,_,_,_,_,checks,_,_⟩:=raw_exact n
  refine ⟨p,parsed,?_⟩
  calc
    _ ≤ C*(1202*(n+2)^2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (coarse_bits n) _)
    _ = (C*1202^d)*(n+2)^(2*d) := by rw [mul_pow,pow_mul]; ring
    _ < 2^(n+2) := limit (n+2) (by omega)
    _ ≤ (projected p.formula).tested := by rw [checks]; apply Nat.pow_le_pow_right (by decide); omega

end PhysicalPnp.ClauseFrontierForestCycle
