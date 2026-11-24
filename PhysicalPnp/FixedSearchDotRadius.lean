import PhysicalPnp.FixedSearchDotDelay
import PhysicalPnp.FixedSearchSharedTests

/-! Every clocked description of at most 4j+3 bits misses at least an
eighth of one explicit population. Balancing travel against the height of
the crossing transcript reduces the exponential rate in the file cutoff. -/
namespace PhysicalPnp.FixedSearch.DotRadius

open QuantumRawParity (Bits)
open OracleCantorCode (rank)
open ClockedDescription (decode)
open ClockedDescription.SharedTests (misses)
open private rank_upper from PhysicalPnp.FixedSearchClockedDescription

def span (j : ℕ) := 2^(j+1)
def dimension (j : ℕ) := (4*j+6)*span j+3
def casesAt (j : ℕ) := DotSpacer.population (dimension j) (span j)
def cutoff (j : ℕ) :=
  1+(2*(DotWitness.width (dimension j)).size+3)*(24*dimension j+5)+8*span j

theorem valid (j : ℕ) (p : Bits (dimension j) × Bits (dimension j)) :
    (casesAt j p).length ≤ cutoff j ∧ HistoryCNF.BinarySAT (casesAt j p) := by
  refine ⟨?_,DotSpacer.satisfiable ..⟩
  rw [casesAt,DotSpacer.population,DotSpacer.size]
  exact Nat.add_le_add_right (DotWitness.raw_size p.1 p.2).1 _

private theorem timer (j : ℕ) (c : Word) (small : c.length ≤ 4*j+3) :
    let (i,u) := (rank c).unpair
    i ≤ u → u < (span j)^2 := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  change i ≤ u → u < (span j)^2
  intro listed
  have atLeast : u^2 ≤ rank c := by
    rw [←Nat.pair_unpair (rank c)]
    change u^2 ≤ Nat.pair i u
    rw [Nat.pair,pow_two]
    split
    · omega
    · have same : i = u := by omega
      rw [same]
      omega
  have rankCap := (Nat.lt_of_succ_lt (rank_upper c)).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (show c.length+1 ≤ 4*j+4 by omega))
  have power : 2^(4*j+4) = ((span j)^2)^2 := by
    rw [span,←pow_mul,←pow_mul]
    congr 1
    ring
  exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp ((atLeast.trans_lt rankCap).trans_eq power)

private theorem room (j i u : ℕ) (listed : i ≤ u) (short : u < (span j)^2) :
    8*((u+1)*(i+5)+4)^(span j) ≤ 2^(dimension j) := by
  let T := (span j)^2
  have pos : 2 ≤ span j := by simp [span,pow_succ]; have := Nat.two_pow_pos j; omega
  have large : 4 ≤ T := Nat.pow_le_pow_left pos 2
  have limit : u+1 ≤ T := short
  have size := Nat.mul_le_mul limit (show i+5 ≤ T+4 by omega)
  have label : (u+1)*(i+5)+4 ≤ 4*T^2 := by nlinarith
  have digits : 4*T^2 = 2^(4*j+6) := by
    calc
      4*T^2 = 2^2*(((2:ℕ)^(j+1))^2)^2 := rfl
      _ = 2^(2+((j+1)*2)*2) := by
        conv_rhs => rw [pow_add,pow_mul 2 ((j+1)*2) 2,pow_mul 2 (j+1) 2]
      _ = _ := by congr 1; ring
  rw [digits] at label
  calc
    _ ≤ 8*(2^(4*j+6))^(span j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left label _)
    _ = 2^(dimension j) := by
      conv_rhs => rw [dimension,pow_add,pow_mul]
      omega

/-- All eligible tables run at their original timeout. Invalid words
miss every instance. No input-access, space or pass bound is assumed. -/
theorem frequent (j : ℕ) (c : Word) (small : c.length ≤ 4*j+3) :
    Fintype.card (Bits (dimension j) × Bits (dimension j)) ≤ 8*(misses (casesAt j) c).card := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  let n := dimension j
  let s := span j
  by_cases listed : i ≤ u
  · have clip : u < s^2 := timer j c small listed
    have early : u+1 ≤ 2*s*(s+1) := by nlinarith only [clip]
    have result := DotSpacer.eighth n s i u s (by simp [s,span]) (room _ _ _ listed clip) early
    have eq : misses (casesAt j) c = DotSpacer.failed n s (fun _ _ => Program.answer (catalog i) u) := by
      ext p
      simp only [misses,DotSpacer.failed,Finset.mem_filter,Finset.mem_univ,true_and]
      change (if i ≤ u then trial (Program.answer (catalog i) u) _ else none).isNone = true ↔ _
      rw [if_pos listed]
      rfl
    rw [eq]
    simpa only [n,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      two_mul,pow_add] using result
  · have all : misses (casesAt j) c = Finset.univ := by
      ext p
      simp only [misses,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      change (if i ≤ u then trial _ _ else none).isNone = true
      rw [if_neg listed]
      rfl
    rw [all,Finset.card_univ]
    omega

theorem radius_bound (j : ℕ) : ClockedDescription.FailureRadius.radius (4*j+3) ≤ cutoff j := by
  obtain ⟨_,_,bound⟩ := ClockedDescription.SharedTests.radius_from_density (casesAt j) (4*j+3) 8 (cutoff j)
    (by decide) (valid j) (frequent j)
  exact bound

theorem certificate (j : ℕ) : ∃files : List Word,files.length = 8*(4*j+4) ∧
    ClockedDescription.SharedTests.verify (4*j+3) (cutoff j) files = true :=
  ClockedDescription.SharedTests.list_certificate (casesAt j) (4*j+3) 8 (cutoff j) (by decide) (valid j) (frequent j)

end PhysicalPnp.FixedSearch.DotRadius
