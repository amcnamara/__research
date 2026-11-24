import PhysicalPnp.VerifierMaskHornHybridCoins

/-! An unrestricted one-sided classical search on public raw formula files.
The same file determines the deterministic deletion budget and sample count.
Cover computations and independent paired verifier trials are counted separately. -/
namespace PhysicalPnp.VerifierMaskHornHybrid

open VerifierMaskSlotSuperposition (h)
open VerifierMaskHybrid (pool)
open VerifierMaskHornSelect (coverReport)
open private scan from PhysicalPnp.VerifierMaskHornHybrid

def depth (x : Word) := h x/3
def exponent (x : Word) := (2*h x+2)/3
def draws (x : Word) := 2^(h x-depth x)

theorem balanced_sizes (x : Word) : 4^depth x≤2^exponent x ∧ draws x=2^exponent x := by
  have share:2*(h x/3)≤(2*h x+2)/3 := by omega
  have rest:h x-h x/3=(2*h x+2)/3 := by omega
  constructor
  · simpa only [depth,exponent,pow_mul] using (Nat.pow_le_pow_right (by decide : 0<2) share)
  · rw [draws,depth,rest,exponent]

private theorem budget (x : Word) : 3*2^h x≤draws x*(2^(depth x+2)-1) := by
  have full:draws x*2^depth x=2^h x := by
    rw [draws,depth,←pow_add,Nat.sub_add_cancel (Nat.div_le_self (h x) 3)]
  have pieces:3*2^depth x≤2^(depth x+2)-1 := by
    rw [pow_add]
    norm_num
    have positive:=Nat.two_pow_pos (depth x)
    omega
  calc
    _ = draws x*(3*2^depth x) := by rw [←full]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ pieces

/-- At least three quarters of the independent histories return an accepted
word on every yes-file, including at zero sign slots. -/
theorem balanced (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    4*Nat.card (Failures (depth x) x (draws x))≤Nat.card (Fin (draws x)→pool x) :=
  failure_fraction (depth x) x (draws x) 3 (by decide) yes (budget x)

theorem balanced_fair (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    4*Nat.card (CoinFailures (depth x) x (draws x))≤2^(draws x*h x) := by
  rw [Nat.card_congr (coinFailures (depth x) x (draws x))]
  have bound:=balanced x yes
  rwa [VerifierMaskHybrid.total_count,←pow_mul,Nat.mul_comm (h x) (draws x)] at bound

/-- Probes performed by the actual cover report in the parser-success branch
of `recover`. A parse failure performs zero cover queries. -/
def prefixProbes (k : ℕ) (x : Word) :=
  match SpectralRawFormula.parse x with
  | none=>0
  | some p=>(coverReport p.formula k).probes

theorem prefix_probes (k : ℕ) (x : Word) : prefixProbes k x≤1+4*x.length*4^k := by
  unfold prefixProbes
  cases ok:SpectralRawFormula.parse x with
  | none=>simp
  | some p=>
    have vars:=(SpectralRawFormula.parameter_bounds x p ok).1
    exact (VerifierMaskHornSelect.cover_probes p.formula k).trans (by gcongr)

/-- Pass an already executed deterministic prefix and its meter through to
the output. This interface lets a richer prefix counter share the same run. -/
def afterPrefix (pre : Option Word × α) (x : Word) (tape : Fin q→Seed x) : Report × α :=
  (match pre.1 with
   | some w=>⟨some w,0⟩
   | none=>scan x (fun i=>draw x (tape i)) (List.finRange q), pre.2)

theorem afterPrefix_eq (k : ℕ) (x : Word) (tape : Fin q→Seed x) (p : Option Word × α)
    (value : p.1=VerifierMaskHornSelect.recover k x) : afterPrefix p x tape=(fair k x tape,p.2) := by
  simp only [afterPrefix,value,fair,report]
  cases VerifierMaskHornSelect.recover k x <;> rfl

/-- Each paired candidate check can be run at `BinarySATMembership.clock`.
The public cover-query bound and private sample bound hold on every filing
and every supplied tape, regardless of whether a witness exists. -/
theorem operation_counts (x : Word) (tape : Fin (draws x)→Seed x) :
    prefixProbes (depth x) x≤1+4*x.length*2^exponent x ∧
    (fair (depth x) x tape).trials≤2^exponent x ∧
    (fair (depth x) x tape).trials*h x≤2^exponent x*h x := by
  obtain ⟨cover,size⟩:=balanced_sizes x
  have count:=(trials (depth x) x (fun i=>draw x (tape i))).1.trans_eq size
  exact ⟨(prefix_probes _ x).trans (by gcongr),count,Nat.mul_le_mul_right _ count⟩

theorem raw_exponent (x : Word) : exponent x≤(2*x.length+8)/9 := by
  have capacity:3*h x≤x.length := VerifierMaskSlots.third x
  unfold exponent
  omega

theorem raw_counts (x : Word) (tape : Fin (draws x)→Seed x) :
    prefixProbes (depth x) x≤1+4*x.length*2^((2*x.length+8)/9) ∧
      (fair (depth x) x tape).trials≤2^((2*x.length+8)/9) := by
  have ⟨pre,checks,_⟩:=operation_counts x tape
  have scale:=Nat.pow_le_pow_right (by decide : 0<2) (raw_exponent x)
  exact ⟨pre.trans (by gcongr),checks.trans scale⟩

end PhysicalPnp.VerifierMaskHornHybrid
