import PhysicalPnp.GroundReadoutGateSoundLower
import PhysicalPnp.GroundReadoutPairProjection
import PhysicalPnp.GroundReadoutGateBoundaryCount

/-! Change one independent legal occurrence to its illegal majority row.
A rejected Boolean relation closed under majority has a certificate on two
ports. Charging a lost acceptance to a rejected legal neighbor bounds the
total detection advantage of an entire binary apparatus. -/

namespace PhysicalPnp.GroundReadoutGateCorruption

open GroundReadoutGateSoundLower (Row Closed Valid criticalWord accepted)
open GroundReadoutGateError (critical)
open GroundReadoutGateBoundaryCount (ApartOnly frontier)

private abbrev TernaryWord := GroundReadoutGateSoundLower.Word

def fault (sign : Fin b→Bool) (w : TernaryWord b) (i : Fin b) (p : Fin b × Fin 3) : Bool :=
  if p.1=i then critical (sign i) 3 p.2 else criticalWord sign w p

theorem fault_invalid (sign : Fin b→Bool) (w : TernaryWord b) (i : Fin b) : ¬Valid sign (fault sign w i) := by
  have fails : ∀ s : Bool, GroundReadoutGate.gate s (critical s 3)=false := by decide
  intro valid
  have h := valid i
  simp [fault] at h
  rw [fails] at h
  contradiction

noncomputable def badAccepted (sign : Fin b→Bool) (R : Row b→Prop) : Finset (TernaryWord b × Fin b) := by
  classical exact Finset.univ.filter (fun p => R (fault sign p.1 p.2))

@[simp] theorem mem_badAccepted (sign : Fin b→Bool) (R : Row b→Prop) (p : TernaryWord b × Fin b) :
    p∈badAccepted sign R ↔ R (fault sign p.1 p.2) := by classical simp [badAccepted]

private theorem matches_ports : ∀ (s : Bool) (p q : Fin 3), ∃ j : Fin 3,
    critical s j.castSucc p=critical s 3 p ∧ critical s j.castSucc q=critical s 3 q := by decide

theorem loss_neighbor (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R)
    (w : TernaryWord b) (i : Fin b) (good : R (criticalWord sign w)) (lost : ¬ R (fault sign w i)) :
    ∃ v : TernaryWord b, ApartOnly w v i ∧ ¬R (criticalWord sign v) := by
  classical
  letI : Nonempty (Fin b × Fin 3) := ⟨(i,0)⟩
  obtain ⟨p,q,cert⟩ := GroundReadoutPairProjection.rejection_pair R closed _ lost
  obtain ⟨j,hp,hq⟩ := matches_ports (sign i) p.2 q.2
  let v := Function.update w i j
  have atPort (u : Fin b × Fin 3) (same : critical (sign i) j.castSucc u.2=critical (sign i) 3 u.2) :
      criticalWord sign v u=fault sign w i u := by
    by_cases atBlock : u.1=i
    · simpa [v,criticalWord,fault,atBlock] using same
    · simp [v,criticalWord,fault,atBlock]
  have rejected : ¬R (criticalWord sign v) := by
    intro h
    exact (cert _ h).elim (fun neq=>neq (atPort p hp)) (fun neq=>neq (atPort q hq))
  have off (u) (other : u≠i) : w u=v u := by simp [v,other]
  have differs : w i≠v i := by
    intro same
    have allEqual : w=v := by
      funext u
      by_cases eq : u=i
      · simpa only [eq] using same
      · exact off u eq
    exact rejected (allEqual ▸ good)
  exact ⟨v,⟨differs,off⟩,rejected⟩

/-- A rejected legal word has a certificate using at most two block
indices, regardless of how many hidden spins or cross-block tests it uses. -/
theorem small_certificate (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R)
    (y : TernaryWord b) (reject : ¬R (criticalWord sign y)) :
    ∃ indices : Finset (Fin b), indices.card≤2 ∧ ∀ x, R (criticalWord sign x) → ∃ i∈indices,x i≠y i := by
  classical
  by_cases sites : Nonempty (Fin b)
  · letI : Nonempty (Fin b) := sites
    obtain ⟨p,q,cert⟩ := GroundReadoutPairProjection.rejection_pair R closed _ reject
    refine ⟨{p.1,q.1},Finset.card_le_two,?_⟩
    have lift (x : TernaryWord b) (u : Fin b × Fin 3) (h : criticalWord sign x u≠criticalWord sign y u) :
        x u.1≠y u.1 := fun eq=>h (by simp only [criticalWord,eq])
    intro x hx
    rcases cert _ hx with l|r
    · exact ⟨p.1,by simp,lift x p l⟩
    · exact ⟨q.1,by simp,lift x q r⟩
  · refine ⟨∅,by simp,fun x hx=>?_⟩
    have same : x=y := funext fun i => (sites ⟨i⟩).elim
    exact (reject (same ▸ hx)).elim

theorem loss (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R) :
    (accepted sign R).card*b ≤ (badAccepted sign R).card+4*(3^b-(accepted sign R).card) := by
  classical
  let S := fun w => decide (R (criticalWord sign w))
  have cert (y : TernaryWord b) (no : S y=false) :
      ∃ I : Finset (Fin b),I.card≤2 ∧ ∀ x,S x=true → ∃ i∈I,x i≠y i := by
    obtain ⟨I,h,k⟩ := small_certificate sign R closed y (by simpa [S] using no)
    exact ⟨I,h,fun x hx=>k x (by simpa [S] using hx)⟩
  have count := GroundReadoutGateBoundaryCount.frontier_le S cert
  have cover : (accepted sign R) ×ˢ (Finset.univ : Finset (Fin b)) ⊆ badAccepted sign R ∪ frontier S := by
    rintro ⟨x,i⟩ h
    have good := (GroundReadoutGateSoundLower.mem_accepted ..).mp (Finset.mem_product.mp h).1
    by_cases ok : R (fault sign x i)
    · exact Finset.mem_union_left _ ((mem_badAccepted ..).mpr ok)
    · obtain ⟨v,apart,no⟩ := loss_neighbor sign R closed x i good ok
      apply Finset.mem_union_right
      change (x,i) ∈ Finset.univ.filter _
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa [S] using good,v,by simpa [S] using no,apart⟩
  have rejected : (Finset.univ.filter (fun y => S y=false)).card = 3^b-(accepted sign R).card := by
    have eq : Finset.univ.filter (fun y => S y=false) = (accepted sign R)ᶜ := by
      ext x
      simp [S]
    rw [eq,Finset.card_compl]
    simp [GroundReadoutGateSoundLower.Word]
  unfold GroundReadoutGateBoundaryCount.rejected at count
  rw [rejected] at count
  have sum := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at sum
  omega

end PhysicalPnp.GroundReadoutGateCorruption
