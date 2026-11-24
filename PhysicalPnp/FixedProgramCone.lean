import PhysicalPnp.FixedProgramBoard
import PhysicalPnp.Verification

/-! Observe any original radius-one line through a 2d+1-site volume at a
specified deadline d. Endpoints clamp to themselves. The center's depth-d
cone is independent of this choice. The input mark at each prepared site
comes directly from the original paired binary tape. -/
namespace PhysicalPnp.FixedProgram.Cone

open PhysicalPnp.FixedProgram

abbrev Sites (d : ℕ) := Fin (2*d+1)

def center (d : ℕ) : Sites d := ⟨d,by omega⟩
def pos (d : ℕ) (j : Sites d) : ℤ := (j.val:ℤ)-d
def left (d : ℕ) (j : Sites d) : Sites d := ⟨j.val-1,by omega⟩
def right (d : ℕ) (j : Sites d) : Sites d := ⟨min (j.val+1) (2*d),by omega⟩

theorem interior (R : Rule (Fin k)) (u : ℤ→Fin k) (d t : ℕ) (j : Sites d)
    (lo : t≤j.val) (hi : j.val+t≤2*d) :
    Table.graphRun R (left d) (right d) (fun i=>u (pos d i)) t j = evolve R u t (pos d j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have next : (right d j).val = j.val+1 := Nat.min_eq_left (by omega)
    have prev : (left d j).val = j.val-1 := rfl
    have lp : pos d (left d j)=pos d j-1 := by unfold pos; rw [prev]; omega
    have rp : pos d (right d j)=pos d j+1 := by unfold pos; rw [next]; omega
    rw [Table.graphRun,Table.nextState,evolve,tickLine,
      ih (left d j) (by omega) (by omega),ih j (by omega) (by omega),
      ih (right d j) (by omega) (by omega),lp,rp]

def tag : Mark→Fin 4 | .blank=>0 | .bit false=>1 | .bit true=>2 | .delimiter=>3

def mark : Fin 4→Mark := ![.blank,.bit false,.bit true,.delimiter]

@[simp] theorem mark_tag (m : Mark) : mark (tag m)=m := by
  cases m with
  | blank => rfl
  | delimiter => rfl
  | bit b => cases b <;> rfl

def origin (d : ℕ) (j : Sites d) : Fin 2 := if pos d j=0 then 1 else 0

def source (x w : Word) (d : ℕ) (j : Sites d) := tag (layout x w (pos d j))

def transition (D : LocalDevice) (e : D.State ≃ Fin k) : Rule (Fin k) :=
  fun a b c=>e (D.tick (e.symm a) (e.symm b) (e.symm c))

def loading (D : LocalDevice) (e : D.State ≃ Fin k) (o : Fin 2) (m : Fin 4) :=
  e (D.load (decide (o=1)) (mark m))

def reading (D : LocalDevice) (e : D.State ≃ Fin k) (s : Fin k) := D.read (e.symm s)

private theorem local_input (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (d : ℕ) (i : Sites d) :
    loading D e (origin d i) (source x w d i)=e (Verification.loadPair D x w (pos d i)) := by
  by_cases isOrigin : pos d i=0 <;> simp [loading,origin,source,Verification.loadPair,isOrigin]

private theorem conjugacy (D : LocalDevice) (e : D.State ≃ Fin k) (u : ℤ→D.State) (t : ℕ) (i : ℤ) :
    evolve (transition D e) (fun j=>e (u j)) t i=e (evolve D.tick u t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [evolve,tickLine,ih,transition,Equiv.symm_apply_apply]

def seed (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (d : ℕ) : ℤ→Cell :=
  Table.prepared (transition D e) (loading D e) (reading D e) (source x w d)
    (origin d) (left d) (right d) d (center d)

def deadline (k d : ℕ) := Table.clock k (origin d) (left d) (right d) d (center d)
def rail (k d : ℕ) := Table.rail k (origin d) (left d) (right d) d (center d)

/-- The hardware and its observation port are identical for every D and
every deadline. The schedule uses only k and d. The stored table and the
bits describing the paired input sit on the ordinary work track. -/
theorem verdict (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (d : ℕ) :
    hardware.read (evolve hardware.tick (seed D e x w d) (deadline k d) 0)=
      D.read (evolve D.tick (Verification.loadPair D x w) d 0) := by
  rw [seed,deadline,Table.fixed_output]
  have input := funext (local_input D e x w d)
  rw [input,interior (transition D e) (fun i=>e (Verification.loadPair D x w i)) d d
    (center d) (by rfl) (by simp [center]; omega),conjugacy]
  simp [reading,center,pos]

theorem resources (k d : ℕ) :
    (rail k d).length≤3*Table.commandBudget k (2*d+1) d ∧
    deadline k d≤2*Table.commandBudget k (2*d+1) d :=
  Table.resources k (origin d) (left d) (right d) d (center d)

/-- For a fixed source alphabet the actual simulation time and the public
instruction image grow at most cubically in the original deadline. -/
theorem cubic (k d : ℕ) :
    deadline k d≤4096*(k+1)^8*(d+1)^3 ∧ (rail k d).length≤4096*(k+1)^8*(d+1)^3 := by
  have raw : 3*Table.commandBudget k (2*d+1) d≤4096*(k+1)^8*(d+1)^3 := by
    unfold Table.commandBudget Table.accessBudget Table.size Table.roundCost
    ring_nf
    omega
  have bounds:=resources k d
  exact ⟨bounds.2.trans ((Nat.mul_le_mul_right _ (by decide : 2≤3)).trans raw),bounds.1.trans raw⟩

/-- Four one-hot source ports per logical position read its original mark. -/
theorem source_port (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (d : ℕ)
    (j : Sites d) (m : Fin 4) :
    (seed D e x w d (Table.address k (2*d+1) (Table.markBit j m))).2.1 =
      decide (tag (layout x w (pos d j))=m) :=
  Table.data_at _ (Table.markBit j m)

/-- Every physical cell beyond both finite images has blank data, an
idle incoming instruction and no head. -/
theorem finite_seed (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (d : ℕ) (i : ℤ)
    (outside : i<0 ∨ max (rail k d).length (Table.size k (2*d+1))≤i) :
    seed D e x w d i=(idle,false,none) := by
  have posSize : 0<Table.size k (2*d+1) := by unfold Table.size; omega
  have nonzero : i≠0 := by omega
  have prog := Table.rail_outside (rail k d) i (by omega)
  have data_ := Table.data_outside (Table.image (transition D e) (loading D e) (reading D e)
    (source x w d)) i (by omega)
  change (tapeImage (rail k d) 0 i,_,if (0:ℤ)=i then some (true,false) else none)=_
  rw [prog,if_neg (Ne.symm nonzero)]
  exact Prod.ext rfl (Prod.ext data_ rfl)

end PhysicalPnp.FixedProgram.Cone
