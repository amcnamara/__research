import PhysicalPnp.ReversibleLineHistory
import PhysicalPnp.Simulation

/-!
# A reversible line circuit for the observation of an ordinary machine

Shrinking consecutive rows of lengths 2T−1, 2T−3, …, 1 occupy T² fresh cells.
The initial word starts at site zero. The only initial information is its local
tape mark and the distinguished origin. Negative logical positions share one
physical blank. After the calculation a final routed swap brings the output
back to site zero.
-/

namespace PhysicalPnp.ReversibleLine

variable {S : Type} [DecidableEq S]

def cone (z : S) (rule : Rule S) : ℕ → (ℕ → ℕ) → ℕ → List (Gate (Cell S))
  | 0, _, _ => []
  | t+1, src, base => let w := 2*t+1
    sweepRow z rule src base w ++ cone z rule t (base+·) (base+w)

def answerSite : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, src, _ => src 0
  | t+1, _, base => answerSite t (base+·) (base+(2*t+1))

private theorem area_step (base t : ℕ) : base+(t+1)^2 = base+(2*t+1)+t^2 := by ring

theorem answerSite_lt (t : ℕ) (src : ℕ → ℕ) (base : ℕ)
    (before : ∀ j, j<2*t+1 → src j<base) : answerSite t src base < base+t^2 := by
  induction t generalizing src base with
  | zero => simpa [answerSite] using before 0 (by omega)
  | succ t ih => rw [answerSite,area_step]; exact ih _ _ (fun j h => by omega)

theorem cone_resources (z : S) (rule : Rule S) (t : ℕ) (src : ℕ → ℕ) (base N : ℕ)
    (before : ∀ j, j<2*t+1 → src j<base) (bound : base+t^2≤N) :
    Fits N (cone z rule t src base) ∧ (cone z rule t src base).length ≤ 6*N*t^2 := by
  induction t generalizing src base with
  | zero => simp [cone]
  | succ t ih =>
    rw [area_step] at bound
    have step := sweepRow_resources z rule src base (2*t+1) N
      (fun j h => before j (by omega)) (by omega)
    have rest := ih (base+·) (base+(2*t+1)) (fun j h => by dsimp; omega) bound
    refine ⟨(fits_append ..).mpr ⟨step.1,rest.1⟩,?_⟩
    simp only [cone,List.length_append]
    calc
      _ ≤ 6*N*(2*t+1)+6*N*t^2 := Nat.add_le_add step.2 rest.2
      _ = _ := by ring

theorem cone_eq (z : S) (rule : Rule S) (t : ℕ) (src : ℕ → ℕ) (base : ℕ)
    (x : Tape (Cell S)) (line : ℤ → S) (start : ℤ)
    (before : ∀ j, j<2*t+1 → src j<base)
    (loaded : ∀ j, j<2*t+1 → (x (src j)).value=line (start+j))
    (blank : ∀ k, base≤k → x k=fresh z) :
    (run (cone z rule t src base) x (answerSite t src base)).value =
      evolve rule line t (start+t) := by
  induction t generalizing src base x line start with
  | zero => simpa [cone,answerSite,evolve] using loaded 0 (by omega)
  | succ t ih =>
    have step := sweepRow_eq z rule src base (2*t+1) x (fun j h => before j (by omega))
      (fun j _ => blank (base+j) (by omega))
    have next (j : ℕ) (h : j<2*t+1) :
        ((run (sweepRow z rule src base (2*t+1)) x) (base+j)).value =
        tickLine rule line (start+1+j) := by
      rw [step.1 j h,loaded j (by omega),loaded (j+1) (by omega),loaded (j+2) (by omega)]
      simp only [tickLine,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      congr 2 <;> omega
    simp only [cone,answerSite,run_append]
    rw [ih (base+·) (base+(2*t+1)) _ (tickLine rule line) (start+1)
      (fun j h => by dsimp; omega) next (fun k h => (step.2 k (.inr h)).trans (blank k (by omega))),
      evolve_after_tick,show start+1+(t:ℤ)=start+(t+1:ℕ) by omega]

/-- Consecutive nonnegative positions carry the ordinary input, its delimiter, then blanks. -/
def input (D : LocalDevice) (x : Word) (i : ℕ) : Cell D.State :=
  ⟨D.start x i,D.load false .blank,D.load false .blank⟩

theorem input_blank (D : LocalDevice) (x : Word) (i : ℕ) (h : x.length < i) :
    input D x i = fresh (D.load false .blank) := by
  have pos : (i:ℤ)≠0 := by omega
  have gone : ((x.map Mark.bit ++ [.delimiter])[i]?)=none :=
    List.getElem?_eq_none (by simp; omega)
  simp [input,LocalDevice.start,layout,pos,fresh,gone,show i ≠ 0 by omega]

def sourceIndex (n t j : ℕ) : ℕ := if j<t then n+t+1 else j-t

def firstFresh (n t : ℕ) := n+t+2

def space (n t : ℕ) := firstFresh n t+t^2

theorem source_before (n t j : ℕ) (h : j<2*t+1) : sourceIndex n t j<firstFresh n t := by
  unfold sourceIndex firstFresh
  split <;> omega

theorem source_load (D : LocalDevice) (x : Word) (t j : ℕ) :
    (input D x (sourceIndex x.length t j)).value = D.start x (-(t:ℤ)+j) := by
  by_cases h : j<t
  · rw [sourceIndex,if_pos h,input_blank D x (x.length+t+1) (by omega)]
    have neg : -(t:ℤ)+j<0 := by omega
    simp [fresh,LocalDevice.start,layout,neg,ne_of_lt neg]
  · simp only [sourceIndex,if_neg h,input]
    congr 1
    omega

/-- Return the answer to the same port at every input length, including time zero. -/
def bringHome (A : Type) (k : ℕ) : List (Gate A) :=
  if k=0 then [] else remote 0 k (swapTable A)

omit [DecidableEq S] in
theorem bringHome_eq (x : Tape S) (k : ℕ) : run (bringHome S k) x 0 = x k := by
  by_cases e : k=0
  · simp [e,bringHome]
  · simp [bringHome,e,remote_eq (by omega : 0<k),swapTable]

theorem bringHome_resources (A : Type) (k N : ℕ) (h : k<N) :
    Fits N (bringHome A k) ∧ (bringHome A k).length≤2*N := by
  by_cases e : k=0
  · simp [bringHome,e]
  · simp only [bringHome,if_neg e]
    exact ⟨remote_fits (by omega) h _,remote_length h _⟩

def circuit (D : LocalDevice) [DecidableEq D.State] (n t : ℕ) : List (Gate (Cell D.State)) :=
  cone (D.load false .blank) D.tick t (sourceIndex n t) (firstFresh n t) ++
    bringHome _ (answerSite t (sourceIndex n t) (firstFresh n t))

theorem circuit_resources (D : LocalDevice) [DecidableEq D.State] (n t : ℕ) :
    Fits (space n t) (circuit D n t) ∧
    (circuit D n t).length ≤ 6*space n t*t^2+2*space n t := by
  have step := cone_resources (D.load false .blank) D.tick t (sourceIndex n t) (firstFresh n t)
    (space n t) (source_before n t) (le_refl _)
  have home := bringHome_resources (Cell D.State) _ _ (answerSite_lt t _ _ (source_before n t))
  exact ⟨(fits_append ..).mpr ⟨step.1,home.1⟩, List.length_append .. ▸ Nat.add_le_add step.2 home.2⟩

theorem circuit_output (D : LocalDevice) [DecidableEq D.State] (x : Word) (t : ℕ) :
    D.read ((run (circuit D x.length t) (input D x)) 0).value = D.output x t := by
  simp only [circuit,run_append,bringHome_eq]
  have eq := cone_eq (D.load false .blank) D.tick t (sourceIndex x.length t)
    (firstFresh x.length t) (input D x) (D.start x) (-(t:ℤ)) (source_before x.length t)
    (fun j _ => source_load D x t j) (fun k hk => input_blank D x k (by unfold firstFresh at hk; omega))
  simpa [LocalDevice.output] using congrArg D.read eq

end PhysicalPnp.ReversibleLine
