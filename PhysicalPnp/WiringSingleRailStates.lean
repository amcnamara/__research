import PhysicalPnp.WiringSingleRail
import PhysicalPnp.WiringNinePhaseRaw
import Mathlib.Tactic.Abel

/-! Count the Boolean degrees of freedom introduced by the rail change
and transfer bounded signed assignments to every parsed junction. -/
namespace PhysicalPnp.WiringSingleRail

open SharingCircle (Order rot Reduced)
open WiringNinePhase (Affine)
open private lanes route neighbor destination setting at_port from PhysicalPnp.WiringSingleRail

theorem unique_install (e p : Order n) (z : Fin (n*7) → Bool) (ok : Reduced (rot _) (copies e p) z) :
    install e (extract z)=z := by
  funext s
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective s
  change install e _ (port i l)=_
  rw [at_port]
  obtain ⟨zero,one,two,three,four,_⟩ := block_values e p z ok i
  have six := (block_values e p z ok (e i)).2.2.2.2.2
  rw [Equiv.symm_apply_apply] at six
  fin_cases l
  exacts [zero.symm,one.symm,two.symm,three.symm,four.symm,rfl,six.symm]

def modelEquiv (e p : Order n) :
    {x : Fin n → Bool // Reduced e p x} ≃ {z : Fin (n*7) → Bool // Reduced (rot _) (copies e p) z} where
  toFun x := ⟨install e x.val,install_correct e p _ x.property⟩
  invFun z := ⟨extract z.val,extract_correct e p _ z.property⟩
  left_inv x := Subtype.ext (funext fun i => at_port e x.val i 5)
  right_inv z := Subtype.ext (unique_install e p _ z.property)

private theorem port_coords {i j : Fin n} {l k : Lane} (eq : port i l=port j k) : i=j ∧ l=k :=
  Prod.ext_iff.mp (finProdFinEquiv.injective eq)

/-- Every reduced clause has three different sites as soon as the old copy
permutation has no fixed point. The old rail may have arbitrary fixed points. -/
theorem proper (e p : Order n) (none : ∀ i, p i≠i) (v : Fin (n*7)) :
    v≠rot _ v ∧ rot _ v≠copies e p v ∧ v≠copies e p v := by
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective v
  change port i l≠rot _ (port i l) ∧ rot _ (port i l)≠copies e p (port i l) ∧ port i l≠copies e p (port i l)
  rw [neighbor,destination]
  have layout : ∀ l : Lane, l≠rot 7 l ∧ rot 7 l≠lanes l ∧ (l≠5 → l≠lanes l) := by decide
  obtain ⟨first,second,last⟩ := layout l
  refine ⟨fun h => first (port_coords h).2,fun h => second (port_coords h).2,fun h => ?_⟩
  by_cases data : l=5
  · subst l
    exact none i (port_coords h).1.symm
  · exact last data (port_coords h).2

def installInt {A : Type*} [Ring A] (e : Order n) (x : Fin n → A) (s : Fin (n*7)) : A :=
  let i := (parts s).1
  ![0,1,0,0,1-x i,x i,x (e i)] (parts s).2

private theorem int_at {A : Type*} [Ring A] (e : Order n) (x : Fin n → A) (i : Fin n) (l : Lane) :
    installInt e x (port i l)=(![0,1,0,0,1-x i,x i,x (e i)] : Lane → A) l := by simp [installInt]

theorem affine {A : Type*} [Ring A] (e p : Order n) (x : Fin n → A) (h : Affine A e p x) :
    Affine A (rot _) (copies e p) (installInt e x) := by
  intro s
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective s
  change installInt e x (port i l)+installInt e x (rot _ (port i l))+installInt e x (copies e p (port i l))=1
  rw [neighbor,destination,int_at,int_at,int_at]
  fin_cases l
  · change (0:A)+1+0=1
    simp
  · change (1:A)+0+0=1
    simp
  · change (0:A)+0+1=1
    simp
  · change 0+(1-x i)+x (e (e.symm i))=1
    simp
  · change (1-x i)+x i+0=1
    simp
  · exact h i
  · change x (e i)+0+(1-x (e i))=1
    abel

def FourLevels (x : α → ℤ) := ∀ i, -1≤x i ∧ x i≤2

theorem four_levels (e : Order n) (x : Fin n → ℤ) (h : FourLevels x) : FourLevels (installInt e x) := by
  intro s
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=7)).surjective s
  change -1 ≤ installInt e x (port i l) ∧ installInt e x (port i l) ≤ 2
  rw [int_at]
  have base := h i
  have next := h (e i)
  fin_cases l <;> dsimp <;> omega

/-- Numerical values on every name of the physical file, including both
auxiliary bits at every station. All names outside its alphabet receive zero. -/
def onName {A : Type*} [Ring A] (e : Order n) (x : Fin n → A) (j : ℕ) : A :=
  if h : j<n*7*4 then WiringNinePhase.Raw.expand (installInt e x) (finProdFinEquiv.symm ⟨j,h⟩) else 0

private theorem at_name {A : Type*} [Ring A] (e : Order n) (x : Fin n → A) (u : SharingCircle.Site (n*7)) :
    onName e x (finProdFinEquiv u).val = WiringNinePhase.Raw.expand (installInt e x) u := by
  rw [onName,dif_pos (finProdFinEquiv u).isLt]
  exact congrArg (WiringNinePhase.Raw.expand (installInt e x)) (finProdFinEquiv.symm_apply_apply u)

theorem levels_on_names (e : Order n) (x : Fin n → ℤ) (h : FourLevels x) : FourLevels (onName e x) := by
  intro j
  unfold onName
  split
  next bound =>
    obtain ⟨i,l⟩ := finProdFinEquiv.symm (⟨j,bound⟩ : Fin (n*7*4))
    have here := four_levels e x h i
    fin_cases l <;> dsimp [WiringNinePhase.Raw.expand] <;> omega
  next => norm_num

open private sums_relabel from PhysicalPnp.WiringNinePhaseRaw

theorem raw_equations {A : Type*} [Ring A] (e p : Order n) (x : Fin n → A) (h : Affine A e p x) :
    ∃ G : Std.Sat.CNF ℕ, HistoryCNF.parse (SharingCircle.word (rot _) (copies e p))=some G ∧
      WiringNinePhase.Raw.Sums G (onName e x) := by
  refine ⟨_,HistoryCNF.parse_serialize _,?_⟩
  rw [SharingCircle.coded,sums_relabel,sums_relabel]
  have values : ((onName e x ∘ Fin.val) ∘ finProdFinEquiv)=WiringNinePhase.Raw.expand (installInt e x) :=
    funext (at_name e x)
  rw [values]
  exact WiringNinePhase.Raw.expand_sums _ _ _ (affine e p x h)

end PhysicalPnp.WiringSingleRail
