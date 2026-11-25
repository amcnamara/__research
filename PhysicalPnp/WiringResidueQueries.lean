import PhysicalPnp.WiringResidue
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A sensor may assign an arbitrary joint weight in F₅ to the copies it
interrogates. Its output sums that weight over the physical solutions.
Different adaptive rounds may interrogate different proper subsets. -/
namespace PhysicalPnp.WiringResidue

abbrev Scalar := ZMod 5

structure Probe (k d : ℕ) where
  seen : Finset (Fin k)
  weight : (seen→Bits (Fin d))→Scalar

def readout (W : Wiring (Fin k×Fin d)) (P : Probe k d) : Scalar :=
  ∑ x : Model W,P.weight (fun i j=>x.val (i.val,j))

def mass (α : Type) [Fintype α] (S : Finset (Fin k)) (f : (S→α)→Scalar) : Scalar :=
  ∑ x : Fin k→α,f (fun i=>x i.val)

/-- A joint weight on a strict subset is repeated once per completion
on the untouched coordinates, even if the observed sites are correlated. -/
theorem mass_factor (α : Type) [Fintype α] (S : Finset (Fin k)) (f : (S→α)→Scalar) :
    mass α S f=(∑ y : S→α,f y)*(Fintype.card α : Scalar)^(k-S.card) := by
  let T:={i : Fin k // i∉S}
  let e:=Equiv.piEquivPiSubtypeProd (fun i:Fin k=>i∈S) (fun _=>α)
  have separate : mass α S f=∑ y : (S→α)×(T→α),f y.1 := e.sum_comp (fun y=>f y.1)
  have num : Fintype.card T=k-S.card := by
    change Fintype.card {i : Fin k // i∉S}=_
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  rw [separate,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,num,Nat.cast_pow,
    ←Finset.mul_sum]
  exact mul_comm ..

theorem unobserved_zero (b : Bool) (S : Finset (Fin k)) (small : S.card<k)
    (f : (S→Model (base b))→Scalar) : mass (Model (base b)) S f=0 := by
  have five : (Fintype.card (Model (base b)) : Scalar)=0 := by
    change (models (base b):Scalar)=0
    rw [local_count]
    cases b <;> decide
  rw [mass_factor,five,zero_pow (by omega : k-S.card≠0),mul_zero]

/-- The independent latent settings may have extra physical sites, provided
each copy's recorded values depend only on its own latent setting. -/
theorem readout_zero_of (W : Wiring (Fin k×Fin d)) (b : Bool)
    (E : (Fin k→Model (base b)) ≃ Model W) (localValue : Fin k→Model (base b)→Bits (Fin d))
    (locality : ∀x i j,(E x).val (i,j)=localValue i (x i) j)
    (P : Probe k d) (small : P.seen.card<k) : readout W P=0 := by
  unfold readout
  rw [←E.sum_comp]
  simp_rw [locality]
  exact unobserved_zero b P.seen small (fun z=>P.weight (fun i=>localValue i.val (z i)))

theorem readout_zero (k : ℕ) (b : Bool) (P : Probe k 7) (small : P.seen.card<k) :
    readout (copies k b) P=0 :=
  readout_zero_of _ b (copyEquiv k b).symm (fun _ u=>u.val) (fun _ _ _=>rfl) P small

/-- Branches receive only the previous residues. The returned transcript
includes every answer as well as the final verdict. -/
inductive Experiment (k d : ℕ) (R : Type)
  | done (result : R)
  | ask (p : Probe k d) (small : p.seen.card<k) (next : Scalar→Experiment k d R)

def Experiment.run (D : Experiment k d R) (oracle : Probe k d→Scalar) : List Scalar × R :=
  match D with
  | .done a=>([],a)
  | .ask p _ next=>
    let v:=oracle p
    let tail:=(next v).run oracle
    (v::tail.1,tail.2)

theorem same_run (D : Experiment k d R) (u v : Probe k d→Scalar)
    (same : ∀p,p.seen.card<k→u p=v p) : D.run u=D.run v := by
  induction D with
  | done=>rfl
  | ask p small _ ih=>simp only [Experiment.run,same p small,ih]

theorem adaptive_equal (D : Experiment k 7 R) :
    D.run (readout (copies k true))=D.run (readout (copies k false)) :=
  same_run _ _ _ (fun P h=>(readout_zero _ true P h).trans (readout_zero _ false P h).symm)

private theorem marked_card (b : Bool) : Fintype.card {a : Model (base b) // a.val 4=true}
    =if b then 1 else 0 := by
  cases b
  · have empty : IsEmpty (Model (base false)) := Fintype.card_eq_zero_iff.mp (local_count false)
    exact Fintype.card_eq_zero
  · exact one_marked

/-- Pin just variable 4 in each block. This tests one binary site in every
copy and leaves a unique solution on the YES side. -/
def mark (k : ℕ) : Probe k 7 :=
  ⟨Finset.univ,fun y=>∏i : Fin k,if y ⟨i,Finset.mem_univ _⟩ 4 then 1 else 0⟩

theorem mark_readout (k : ℕ) (b : Bool) :
    readout (copies k b) (mark k)=(if b then 1 else 0 : Scalar)^k := by
  rw [readout,←(copyEquiv k b).symm.sum_comp]
  change (∑ x : Fin k→Model (base b),∏i : Fin k,if (x i).val 4 then 1 else 0 : Scalar)=_
  rw [←Fintype.prod_sum (fun (_:Fin k) (a:Model (base b))=>if a.val 4 then (1:Scalar) else 0)]
  have each : (∑u : Model (base b),if u.val 4 then 1 else 0 : Scalar)=if b then 1 else 0 := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [←Fintype.card_subtype,marked_card]
    cases b <;> decide
  simp [each]

end PhysicalPnp.WiringResidue
