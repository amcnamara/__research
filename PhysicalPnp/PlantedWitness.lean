import PhysicalPnp.FixedSearchSharedTests

/-! Finite planted distributions on ordinary SAT files. A seed specifies a
public file and one checked witness. Repeated files, repeated witnesses,
and additional valid witnesses are permitted. Integer seed weights represent
finite multiplicities. For prior work on planted and unplanted ensembles see
Zdeborová and Krzakala, *Quiet planting in the locked constraint satisfaction
problems* (2009), <https://arxiv.org/abs/0902.4185>. -/
namespace PhysicalPnp.PlantedWitness

open FixedSearch (assignment)
open FixedSearch.ClockedDescription (decode)
open FixedSearch.ClockedDescription.SharedTests (misses)

def check (x w : Word) : Bool :=
  match SpectralRawFormula.parse x with
  | none => false
  | some p => decide (w.length=p.names.length) && p.formula.eval (assignment w)

theorem check_iff (x w : Word) : check x w=true ↔ ∃p, SpectralRawFormula.parse x=some p ∧
    w.length=p.names.length ∧ p.formula.eval (assignment w)=true := by
  cases h : SpectralRawFormula.parse x <;> simp [check,h]

theorem check_sat (x w : Word) (ok : check x w=true) : HistoryCNF.BinarySAT x := by
  obtain ⟨p,parsed,_,valid⟩ := (check_iff x w).mp ok
  exact (SpectralRawFormula.parse_sat x).mpr ⟨p,parsed,_,valid⟩

theorem decode_checked {c x w : Word} (hit : decode c x=some w) : check x w=true := by
  let i := (OracleCantorCode.rank c).unpair.1
  let u := (OracleCantorCode.rank c).unpair.2
  change (if i≤u then FixedSearch.trial (FixedSearch.Program.answer (FixedSearch.catalog i) u) x else none)=some w at hit
  split at hit
  · exact (check_iff x w).mpr (FixedSearch.sound _ hit)
  · contradiction

structure Generator (S : Type*) where
  file : S → Word
  plant : S → Word
  checked : ∀s,check (file s) (plant s)=true

variable {S : Type*} [Fintype S]

def files (G : Generator S) : Finset Word := Finset.univ.image G.file
def fiber (G : Generator S) (x : Word) : Finset S := Finset.univ.filter (fun s => G.file s=x)
def plants (G : Generator S) (x : Word) : Finset Word := (fiber G x).image G.plant
def joint (G : Generator S) (x w : Word) : Finset S := (fiber G x).filter (fun s => G.plant s=w)

theorem file_valid (G : Generator S) {x : Word} (mem : x∈files G) :
    ∃ w∈plants G x, check x w=true := by
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨G.plant s,Finset.mem_image.mpr ⟨s,by simp [fiber],rfl⟩,G.checked s⟩

def mass (weight : S → ℕ) (s : Finset S) := ∑i∈s,weight i

/-- Exact disintegration on one file and its distinct planted witnesses. -/
theorem conditional (G : Generator S) (weight : S → ℕ) (x : Word) :
    mass weight (fiber G x) = ∑ w∈plants G x, mass weight (joint G x w) := by
  symm
  exact Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem G.plant hs) _

/-- If a deterministic decoder returns w on x, this counts how often it
recovers the sampled plant on that file. Every one of those seeds sees
the same valid returned witness, including seeds with a different plant. -/
theorem recover_given (G : Generator S) (weight : S → ℕ) {c x w : Word} (read : decode c x=some w) :
    mass weight ((fiber G x).filter (fun s => decode c x=some (G.plant s))) =
      mass weight (joint G x w) ∧ check x w=true := by
  refine ⟨?_,decode_checked read⟩
  simp [joint,read,eq_comm]

def failed (G : Generator S) (c : Word) := (files G).filter (fun x => (decode c x).isNone)

theorem file_mass (G : Generator S) (weight : S → ℕ) :
    (∑ x∈files G, mass weight (fiber G x)) = ∑s,weight s :=
  Finset.sum_fiberwise_of_maps_to (fun _ hs => Finset.mem_image_of_mem G.file hs) _

/-- Every failed *file* is counted with the total weight of its seeds. -/
theorem failure_mass (G : Generator S) (weight : S → ℕ) (c : Word) :
    (∑ x∈failed G c, mass weight (fiber G x)) = mass weight (misses G.file c) := by
  have sum := Finset.sum_fiberwise_eq_sum_filter Finset.univ (failed G c) G.file weight
  have eq : Finset.univ.filter (fun s => G.file s∈failed G c) = misses G.file c := by
    ext s
    simp [failed,files,misses]
  rw [eq] at sum
  exact sum

/-- Both directions of the loss when switching between weighted seeds and
uniform distinct files. All four masses are unnormalized exact counts. -/
theorem distortion (G : Generator S) (weight : S → ℕ) (c : Word) (lo hi : ℕ)
    (bounds : ∀x∈files G, lo ≤ mass weight (fiber G x) ∧ mass weight (fiber G x) ≤ hi) :
    let F := (files G).card
    let B := (failed G c).card
    let T := ∑s,weight s
    let W := mass weight (misses G.file c)
    lo*B*T ≤ hi*W*F ∧ lo*W*F ≤ hi*B*T := by
  have interval (U : Finset Word) (inside : U⊆files G) :
      lo*U.card ≤ ∑x∈U,mass weight (fiber G x) ∧ (∑x∈U,mass weight (fiber G x)) ≤ hi*U.card := by
    constructor
    · simpa [Nat.mul_comm lo] using Finset.sum_le_sum (s:=U) (fun x hx => (bounds x (inside hx)).1)
    · simpa [Nat.mul_comm hi] using Finset.sum_le_sum (s:=U) (fun x hx => (bounds x (inside hx)).2)
  have all := interval _ (Finset.Subset.refl (files G))
  have bad := interval (failed G c) (Finset.filter_subset _ (files G))
  rw [file_mass] at all
  rw [failure_mass] at bad
  constructor
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul bad.1 all.2
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul all.1 bad.2

end PhysicalPnp.PlantedWitness
