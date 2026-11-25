import PhysicalPnp.WiringParityBasisMatching
import PhysicalPnp.SharingCircle

/-! An explicit three-incidence COPY and its adjacent ternary clause in
the public positive exact-one circle wiring. -/
namespace PhysicalPnp.WiringParityBasis.Circle

open SharingCircle (Site Junction Order triple data)

abbrev Port (n : ℕ) := Junction n × Fin 3

def siteAt (e σ : Order n) (p : Port n) : Site n :=
  ![(triple e σ p.1).a,(triple e σ p.1).b,(triple e σ p.1).c] p.2

def dataPorts (e : Order n) (i : Fin n) : Fin 3 → Port n :=
  ![((i,1),0),((i,0),0),((e.symm i,0),1)]

theorem distinct (e : Order n) (i : Fin n) : Function.Injective (dataPorts e i) := by
  intro p q eq
  fin_cases p <;> fin_cases q <;> simp_all [dataPorts,Prod.ext_iff]

/-- Exact occurrence list, also when two of the ports sit on a single
clause because the ordering permutation fixes the site. -/
theorem data_ports (e σ : Order n) (i : Fin n) (p : Port n) :
    siteAt e σ p = data i ↔ ∃ k,dataPorts e i k=p := by
  have enumerated : (∃ k,dataPorts e i k=p) ↔ p=((i,1),0) ∨ p=((i,0),0) ∨ p=((e.symm i,0),1) := by
    constructor
    · rintro ⟨k,rfl⟩; fin_cases k <;> simp [dataPorts]
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [enumerated]
  rcases p with ⟨⟨j,t⟩,l⟩
  fin_cases t <;> fin_cases l <;> simp [siteAt,triple,data,SharingCircle.copy,SharingCircle.left,
    SharingCircle.right,Prod.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

variable {K : Type*} [Field K]

theorem clause_entry (K : Type*) [Field K] (e σ : Order n) (j : Junction n) (x : Site n → Bool) :
    exactOne K (x (siteAt e σ (j,0))) (x (siteAt e σ (j,1))) (x (siteAt e σ (j,2)))=1 ↔
    (triple e σ j).Holds x := by
  simp [exactOne,siteAt,SharingCircle.Triple.Holds]

theorem raw_word (K : Type*) [Field K] (e σ : Order n) :
    HistoryCNF.BinarySAT (SharingCircle.word e σ) ↔ ∃ x : Site n → Bool,∀ j,
      exactOne K (x (siteAt e σ (j,0))) (x (siteAt e σ (j,1))) (x (siteAt e σ (j,2)))=1 := by
  rw [SharingCircle.word_iff]
  constructor
  · rintro ⟨a,pass⟩
    exact ⟨SharingCircle.lift a,fun j => (clause_entry K e σ j _).mpr (SharingCircle.checks_lift a pass j)⟩
  · rintro ⟨x,pass⟩
    exact ⟨_,SharingCircle.reduced_of_checks x (fun j => (clause_entry K e σ j x).mp (pass j))⟩

theorem incompatible_at_data (e : Order n) (i : Fin n) (A : Port n → Binary K)
    (regular : ∀ p,(A p).det≠0) :
    ¬(Definite (mounted (fun t => A ((i,1),t)) (exactOne K)) ∧
      Definite (mounted (fun t => dual (A (dataPorts e i t))) (copy K))) :=
  incidence _ _ 0 0 rfl (fun t => regular ((i,1),t))
    (fun t => dual_regular _ (regular (dataPorts e i t)))

theorem all_vertices (e : Order (n+1)) (A : Port (n+1) → Binary K) (regular : ∀ p,(A p).det≠0) :
    ¬((∀ j,Definite (mounted (fun t => A (j,t)) (exactOne K))) ∧
      (∀ i,Definite (mounted (fun t => dual (A (dataPorts e i t))) (copy K)))) := by
  rintro ⟨clauses,copies⟩
  exact incompatible_at_data e 0 A regular ⟨clauses (0,1),copies 0⟩

theorem matching_realizations (e : Order (n+1)) (A : Port (n+1) → Binary K) (regular : ∀ p,(A p).det≠0) :
    ¬((∀ j,Matching.Realized (mounted (fun t => A (j,t)) (exactOne K))) ∧
      (∀ i,Matching.Realized (mounted (fun t => dual (A (dataPorts e i t))) (copy K)))) := by
  rintro ⟨clauses,copies⟩
  exact all_vertices e A regular ⟨fun j => Matching.realized_definite (clauses j),
    fun i => Matching.realized_definite (copies i)⟩

end PhysicalPnp.WiringParityBasis.Circle
