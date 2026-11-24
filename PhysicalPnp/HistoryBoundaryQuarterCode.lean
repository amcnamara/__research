import PhysicalPnp.HistoryBoundaryCodeFraction
import PhysicalPnp.ParityQueries
import Mathlib.Logic.Equiv.Finset

/-! The nonzero masks are the columns of the binary simplex code. For each
column we store its parity by lighting one of two rails and repeat both
rails twice. This gives an exact directed distance as well as a constant
weight. The resource measured is the number of binary ports per site.

For the generator matrix of the simplex code see Hollmann, Khathuria,
Riet and Skachek, *On some batch code properties of the simplex code*, §2.
<https://www.wcc2022.uni-rostock.de/storages/uni-rostock/Tagungen/WCC2022/Papers/WCC_2022_paper_24.pdf> -/
namespace PhysicalPnp.HistoryBoundaryQuarterCode

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (directed Distance Universal)
open ParityQueries (reply)
open scoped symmDiff

abbrev Bits (k : ℕ) := Fin k → Bool

def support (k : ℕ) : Bits k ≃ Finset (Fin k) where
  toFun x := Finset.univ.filter (fun i => x i)
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

def masks (k : ℕ) := (Finset.univ : Finset (Finset (Fin k))).erase ∅
abbrev Mask (k : ℕ) := ↥(masks k)
abbrev Port (k : ℕ) := Mask k × Bool × Bool

def width (k : ℕ) := 4*(2^k-1)

theorem mask_count (k : ℕ) : Fintype.card (Mask k) = 2^k-1 := by
  simp [Mask,masks,Finset.card_erase_of_mem]

theorem port_count (k : ℕ) : Fintype.card (Port k) = width k := by
  simp only [Port,Fintype.card_prod,mask_count,Fintype.card_bool,width]
  omega

/-- The same numbered ports serve every word and every fixed split of the budget. -/
def address (k : ℕ) : Port k ≃ Fin (width k) :=
  Encodable.fintypeEquivFin.trans (finCongr (port_count k))

private def rail {k : ℕ} (a : Finset (Fin k)) : Mask k × Bool ↪ Port k where
  toFun p := (p.1,reply a p.1.val,p.2)
  inj' := fun _ _ h => Prod.ext (congrArg (fun p : Port k => p.1) h)
    (congrArg (fun p : Port k => p.2.2) h)

def lit {k : ℕ} (a : Finset (Fin k)) : Finset (Port k) := Finset.univ.map (rail a)

theorem mem_lit {k : ℕ} (a : Finset (Fin k)) (p : Port k) :
    p ∈ lit a ↔ p.2.1 = reply a p.1.val := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  · rcases p with ⟨m,b,c⟩
    intro h
    change b = reply a m.val at h
    subst b
    exact Finset.mem_map.mpr ⟨(m,c),Finset.mem_univ _,rfl⟩

def code {k : ℕ} (x : Bits k) : Cells (width k) :=
  (lit (support k x)).map (address k).toEmbedding

theorem code_weight {k : ℕ} (x : Bits k) : (code x).card = 2*(2^k-1) := by
  simp only [code,lit,Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,mask_count]
  omega

/-- Toggling one mask coordinate on which the words disagree interchanges
agreeing and differing parities. The empty mask always agrees. -/
theorem differing_masks {k : ℕ} (a b : Finset (Fin k)) (ne : a≠b) :
    2*(Finset.univ.filter (fun m => reply a m ≠ reply b m)).card = 2^k := by
  have half := ParityQueries.random_mask_half (a ∆ b) (Finset.symmDiff_nonempty.mpr ne)
  have all_ := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Finset (Fin k)))) (fun m => reply (a ∆ b) m=false)
  have diff : Finset.univ.filter (fun m => reply a m≠reply b m) =
      Finset.univ.filter (fun m => ¬ reply (a ∆ b) m=false) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ParityQueries.reply_symmDiff]
    cases reply a m <;> cases reply b m <;> decide
  rw [diff]
  simp only [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at all_ half
  omega

/-- Each disagreeing mask contributes precisely its two lit copies. -/
theorem directed_eq {k : ℕ} (x y : Bits k) (ne : x≠y) :
    directed (code x) (code y) = 2^k := by
  let a := support k x
  let b := support k y
  let diff := Finset.univ.filter (fun m => reply a m≠reply b m)
  have atPort (p : Port k) : p∈lit a \ lit b ↔
      p.2.1=reply a p.1.val ∧ p.2.1≠reply b p.1.val := by simp only [Finset.mem_sdiff,mem_lit]
  have count : (lit a \ lit b).card = (diff ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun p _ => (p.1.val,p.2.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨on,off⟩ := (atPort p).mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,on ▸ off⟩,
        Finset.mem_univ _⟩
    · intro p hp q hq same
      have m : p.1=q.1 := Subtype.ext (congrArg Prod.fst same)
      exact Prod.ext m (Prod.ext
        (((atPort p).mp hp).1.trans ((congrArg (fun j : Mask k => reply a j.val) m).trans
          ((atPort q).mp hq).1.symm)) (congrArg (fun t : Finset (Fin k) × Bool => t.2) same))
    · rintro ⟨m,c⟩ h
      have different := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
      have nonempty : m ≠ ∅ := by rintro rfl; simp [reply] at different
      let j : Mask k := ⟨m,Finset.mem_erase.mpr ⟨nonempty,Finset.mem_univ _⟩⟩
      exact ⟨(j,reply a m,c),(atPort _).mpr ⟨rfl,different⟩,rfl⟩
  have rename : code x \ code y = (lit a \ lit b).map (address k).toEmbedding := by
    ext p
    simp only [code,Finset.mem_sdiff,Finset.mem_map_equiv,a,b]
  rw [directed,rename,Finset.card_map,count,Finset.card_product,Finset.card_univ,Fintype.card_bool,
    Nat.mul_comm]
  exact differing_masks a b (fun same => ne ((support k).injective same))

theorem distance (k : ℕ) {e s : ℕ} (budget : e+s≤2^k-1) : Distance (@code k) e s := by
  intro x y ne
  rw [directed_eq x y ne]
  have pos : 0<2^k := pow_pos (by decide) _
  omega

theorem universal (k : ℕ) {e s : ℕ} (budget : e+s≤2^k-1) : Universal (@code k) e s :=
  (HistoryBoundaryCodeNoise.universal_iff _ e s).mpr (distance k budget)

def wordIndex (k : ℕ) : Bits k ≃ Fin (2^k) :=
  ((support k).trans Encodable.fintypeEquivFin).trans (finCongr (by simp))

/-- Keep the first q words of the same public code for a smaller alphabet. -/
def numberedCode {q k : ℕ} (fit : q≤2^k) (i : Fin q) : Cells (width k) :=
  code ((wordIndex k).symm (Fin.castLE fit i))

theorem numbered_universal {q k e s : ℕ} (fit : q≤2^k) (budget : e+s≤2^k-1) :
    Universal (numberedCode fit) e s := by
  apply (HistoryBoundaryCodeNoise.universal_iff _ e s).mpr
  intro i j ne
  exact distance k budget _ _ (fun h => ne (Fin.castLE_injective fit ((wordIndex k).symm.injective h)))

/-- A competing code for the same logical words, required to cope with
at least a quarter of its own width, needs this many ports. -/
theorem least_width {k b e s : ℕ} (f : Bits k → Cells b) (good : Universal f e s)
    (quarter : b≤4*(e+s)) : width k≤b := by
  have upper := HistoryBoundaryCodeFraction.quarter_width f
    ((HistoryBoundaryCodeNoise.universal_iff f e s).mp good) quarter
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at upper
  unfold width
  omega

/-- At these widths the directed Plotkin bound is attained for every k.
The same result includes k=0, with one logical word and no ports. -/
theorem capacity_iff (S : Type) [Fintype S] (k e s : ℕ) (quarter : e+s=2^k-1) :
    (∃ f : S → Cells (width k), Universal f e s) ↔ Fintype.card S≤2^k := by
  constructor
  · rintro ⟨f,good⟩
    have upper := HistoryBoundaryCodeFraction.quarter_width f
      ((HistoryBoundaryCodeNoise.universal_iff f e s).mp good) (by simp [width,quarter])
    unfold width at upper
    have pos : 0<2^k := pow_pos (by decide) _
    omega
  · intro fit
    let index := Fintype.equivFin S
    refine ⟨numberedCode fit ∘ index,(HistoryBoundaryCodeNoise.universal_iff _ e s).mpr ?_⟩
    have apart := (HistoryBoundaryCodeNoise.universal_iff _ e s).mp (numbered_universal fit quarter.le)
    exact fun i j ne => apart (index i) (index j) (fun h => ne (index.injective h))

theorem hundred : ∃ f : Fin 100 → Cells 508, ∀ e s : ℕ, e+s=127 → Universal f e s := by
  exact ⟨numberedCode (k:=7) (by decide),fun _ _ h => numbered_universal (k:=7) (by decide) h.le⟩

end PhysicalPnp.HistoryBoundaryQuarterCode
