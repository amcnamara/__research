import PhysicalPnp.TourSwitchCutParity
import PhysicalPnp.TourSwitchRawBranch

/-! Each side of an arbitrary cut of a row-major adjacency word checks
the edges it sees for a given root-fixed coloring. Multiplying their two
indicators checks the entire board. Summing over colors in characteristic
two recovers whether a permutation board consists of one cycle. -/
namespace PhysicalPnp.TourSwitchCutFactors
open TourSwitchCutParity (Color paint Consistent weight)
open TourSwitchParse (Matrix matrix)

def address (i t : Fin v) : ℕ := i.val*v+t.val

def leftCell (data : Array Bool) (j : ℕ) (i t : Fin v) : Bool :=
  if address i t<j then data[address i t]?.getD false else false

def rightCell (data : Array Bool) (j : ℕ) (i t : Fin v) : Bool :=
  if address i t<j then false else data[address i t-j]?.getD false

theorem split_cell (l r : Word) (j : ℕ) (width : l.length=j) (i t : Fin v) :
    (leftCell l.toArray j i t || rightCell r.toArray j i t)=matrix v (l++r) i t := by
  change _=(l++r).toArray[address i t]?.getD false
  rw [List.getElem?_toArray]
  by_cases early : address i t<j
  · have inside : address i t<l.length := by rwa [width]
    simp [leftCell,rightCell,early,List.getElem?_append_left inside]
  · have outside : l.length≤address i t := by rw [width]; exact Nat.le_of_not_lt early
    simp [leftCell,rightCell,early,List.getElem?_append_right outside,width]

def accepts (c : Color n) (A : Matrix (n+1)) : Bool :=
  let sites:=List.finRange (n+1)
  sites.all (fun i=>sites.all (fun t=>decide (A i t=true → paint c t=paint c i)))

theorem accepts_iff (c : Color n) (A : Matrix (n+1)) :
    accepts c A=true ↔ ∀i t,A i t=true → paint c t=paint c i := by
  simp only [accepts,List.all_eq_true,List.mem_finRange,true_imp_iff,decide_eq_true_eq]

theorem accepts_or (c : Color n) (A B : Matrix (n+1)) :
    accepts c (fun i t=>A i t || B i t)=(accepts c A && accepts c B) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts_iff,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · intro union
    exact ⟨fun i t h=>union i t (Or.inl h),fun i t h=>union i t (Or.inr h)⟩
  · rintro ⟨left,right⟩ i t (hit|hit)
    · exact left i t hit
    · exact right i t hit

def indicator (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem indicator_and (a b : Bool) : indicator (a && b)=indicator a*indicator b := by
  cases a <;> cases b <;> simp [indicator]

def leftFactor (j : ℕ) (l : Word) (c : Color n) : ZMod 2 :=
  indicator (accepts c (leftCell l.toArray j))

def rightFactor (j : ℕ) (r : Word) (c : Color n) : ZMod 2 :=
  indicator (accepts c (rightCell r.toArray j))

theorem permutation_consistency (A : Matrix (n+1)) (p : Equiv.Perm (Fin (n+1)))
    (board : ∀i t,A i t=decide (t=p i)) (c : Color n) : accepts c A=true ↔ Consistent p c := by
  rw [accepts_iff]
  constructor
  · intro good i
    exact good i (p i) (by simp [board])
  · intro inv i t hit
    obtain rfl : t=p i := of_decide_eq_true ((board i t).symm.trans hit)
    exact inv i

theorem factor_weight (l r : Word) (j : ℕ) (p : Equiv.Perm (Fin (n+1))) (width : l.length=j)
    (board : ∀i t,matrix (n+1) (l++r) i t=decide (t=p i)) (c : Color n) :
    leftFactor j l c*rightFactor j r c=weight p c := by
  unfold leftFactor rightFactor
  rw [←indicator_and,←accepts_or]
  have glued : (fun i t : Fin (n+1)=>leftCell l.toArray j i t || rightCell r.toArray j i t)=
      matrix (n+1) (l++r) := funext (fun i=>funext (fun t=>split_cell l r j width i t))
  rw [glued]
  simp only [indicator,weight,permutation_consistency _ p board c]

theorem hamiltonian_iff (A : Matrix v) (p : Equiv.Perm (Fin v))
    (board : ∀i t,A i t=decide (t=p i)) :
    TourSwitchRawBranch.Hamiltonian A ↔ p.IsCycleOn Set.univ := by
  constructor
  · rintro ⟨q,edges,cycle⟩
    have same : q=p := Equiv.ext (fun i=>of_decide_eq_true ((board i (q i)).symm.trans (edges i)))
    exact same ▸ cycle
  · intro cycle
    exact ⟨p,fun i=>by simp [board],cycle⟩

open Classical in
theorem factor_tour (l r : Word) (j : ℕ) (p : Equiv.Perm (Fin (n+1))) (width : l.length=j)
    (board : ∀i t,matrix (n+1) (l++r) i t=decide (t=p i)) :
    (if p.IsCycleOn Set.univ then (1 : ZMod 2) else 0)=∑c : Color n,leftFactor j l c*rightFactor j r c := by
  rw [←TourSwitchCutParity.tour_parity]
  exact Finset.sum_congr rfl (fun c _=>(factor_weight l r j p width board c).symm)

open Classical in
theorem raw_factor (l r : Word) (j : ℕ) (p : Equiv.Perm (Fin (n+1))) (width : l.length=j)
    (board : ∀i t,matrix (n+1) (l++r) i t=decide (t=p i)) :
    (if TourSwitchRawBranch.Hamiltonian (matrix (n+1) (l++r)) then (1 : ZMod 2) else 0)=
      ∑c : Color n,leftFactor j l c*rightFactor j r c := by
  simpa only [hamiltonian_iff _ p board] using factor_tour l r j p width board

open Classical in
/-- Only the left width is needed at a cut. Out-of-range cells have the
same false default here as in the raw matrix reader. Both factors are
determined solely by the indicated raw substring and the shared color. -/
theorem separable (l : X→Word) (r : Y→Word) (j : ℕ) (p : X→Y→Equiv.Perm (Fin (n+1)))
    (width : ∀x,(l x).length=j) (board : ∀x y i t,matrix (n+1) (l x++r y) i t=decide (t=p x y i)) :
    ∃(a : X→Color n→ZMod 2) (b : Color n→Y→ZMod 2),∀x y,
      (if (p x y).IsCycleOn Set.univ then (1 : ZMod 2) else 0)=∑c : Color n,a x c*b c y :=
  ⟨fun x=>leftFactor j (l x),fun c y=>rightFactor j (r y) c,
    fun x y=>factor_tour (l x) (r y) j (p x y) (width x) (board x y)⟩

theorem label_count (n : ℕ) : Fintype.card (Color n)=2^n := by simp [Color]

end PhysicalPnp.TourSwitchCutFactors
