import PhysicalPnp.ShellSerialStride
import PhysicalPnp.ShellSerialNativeSweep

/-! Uniform native evolution of the actual finite box surface. The public
side, horizon and row-major coordinate determine every unary cursor position.
The hypothesis on initial scratch contents specifies wall flags and initial
site states; no transition outcomes or neighbor tables are preloaded. -/
namespace PhysicalPnp.ShellSerial.Native

open ShellCursor
open private timeline_commute from PhysicalPnp.ShellSerial

def grid (d m : ℕ) : Layout d where
  base:=volume d m
  length:=volume d m
  taps j:=let n:=volume d m; let z:=portIndex d j
          if z.2 then n+stride m z else n-stride m z

def Encoded (m : ℕ) (side : Bool) (row : Site d m → A) (mem : ℕ→Square d A) : Prop :=
  ∀ p : Coord d m, seen side (mem (volume d m+(number m d p).val)) =
    (site? p).map (fun q=>(walls q.val,row q))

theorem prepared_of_layout (m : ℕ) (row : Site d m → A) (mem : ℕ→Square d A)
    (layout : ∀ p : Coord d m, mem (volume d m+(number m d p).val)=
      (site? p).map (fun q=>(walls q.val,(row q,row q)))) : Encoded m false row mem := by
  intro p
  rw [layout]
  cases site? p <;> rfl

private theorem recorded (m : ℕ) (side : Bool) {row : Site d m→A} {mem : ℕ→Square d A}
    (initial : Encoded m side row mem) (p : Coord d m) :
    observe side (mem (volume d m+(number m d p).val))=(site? p).map row := by
  have eq:=congrArg (Option.map Prod.snd) (initial p)
  simpa [observe,seen,Option.map_map,Function.comp_def] using eq

private theorem tap_address (p q : Coord d m) (z : Port d) (h : shift p z=some q) :
    (grid d m).taps ((portIndex d).symm z)+(number m d p).val =
      volume d m+(number m d q).val := by
  have address:=shifted_rank p q z h
  have fits:=stride_le_volume m z
  cases b:z.2 <;> simp only [grid,Equiv.apply_symm_apply,b,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem physical_port (m : ℕ) (side : Bool) {row : Site d m→A} {mem : ℕ→Square d A}
    (initial : Encoded m side row mem) (p : Site d m) (z : Port d) :
    (if walls p.val z then none else
      neighbors (grid d m) side mem (number m d p.val).val ((portIndex d).symm z)) =
      (neighbor p z).map row := by
  have wall:=clear_shift p.val z
  cases move:shift p.val z with
  | none=>
    have blocked : walls p.val z=true := by cases v:walls p.val z <;> simp_all
    simp [blocked,neighbor,move]
  | some q=>
    have openPort : walls p.val z=false := by cases v:walls p.val z <;> simp_all
    simpa [openPort,neighbors,tap_address p.val q z move,neighbor,move] using recorded m side initial q

private theorem written (D : Device d A) (side : Bool) (s : Square d A) (ns : Cache d A) :
    seen (!side) (result D side s ns) =
      (seen side s).map (fun v=>(v.1,D.tick v.1 v.2 (fun z=>if v.1 z then none else ns ((portIndex d).symm z)))) := by
  cases s <;> cases side <;> rfl

theorem encoded_round (D : Device d A) (m : ℕ) (side : Bool) {row : Site d m→A}
    {mem : ℕ→Square d A} (initial : Encoded m side row mem) :
    Encoded m (!side) (next D row) (image D (grid d m) side mem (volume d m)) := by
  intro p
  have inside := (number m d p).isLt
  have used : (grid d m).base ≤ volume d m+(number m d p).val ∧
      volume d m+(number m d p).val < (grid d m).base+volume d m := by
    change volume d m ≤ _ ∧ _ < volume d m+volume d m
    omega
  simp only [image,if_pos used,written,initial p]
  cases hp:site? p with
  | none=>rfl
  | some q=>
    have loc : q.val=p := by
      unfold site? at hp
      split at hp
      · exact (congrArg Subtype.val (Option.some.inj hp)).symm
      · contradiction
    subst p
    simp only [grid, Nat.add_sub_cancel_left, Option.map,next]
    congr 3
    funext z
    exact physical_port m side initial q z

def ticks (d m t : ℕ) := t*roundCost d (volume d m)+2

private theorem from_round (D : Device (d+1) A) (x w : Word) (m k : ℕ)
    (u : ℕ) (side : Bool) (mem : ℕ→Square (d+1) A) (row : Site (d+1) m→A)
    (initial : Encoded m side row mem) :
    ∃ out, Path (program D) x w (.inl (.time side)) (bank (grid (d+1) m) (u+k) u 0 mem)
      (ticks (d+1) m k) (.inr (D.read (timeline D row k (origin d m)))) out := by
  induction k generalizing u side mem row with
  | zero=>
    have ready:= recorded m side initial (origin d m).val
    simp only [number_origin d m,Nat.add_zero,site_on,Option.map] at ready
    have done:=finish_path D x w (grid (d+1) m) side u mem
    simp only [show (grid (d+1) m).base=volume (d+1) m from rfl,ready,Option.map,Option.getD_some] at done
    exact ⟨_,by simpa [ticks,timeline] using done⟩
  | succ k ih=>
    let g:=grid (d+1) m
    let dst:=image D g side mem (volume (d+1) m)
    have first:=round_path D x w g side (u+(k+1)) u mem (by omega)
    obtain ⟨out,next⟩:=ih (u+1) (!side) dst (ShellSerial.next D row) (encoded_round D m side initial)
    rw [show u+1+k=u+(k+1) by omega] at next
    refine ⟨out,?_⟩
    have both:=first.join next
    have eq : roundCost (d+1) g.length+ticks (d+1) m k=ticks (d+1) m (k+1) := by
      simp only [ticks,g,grid,Nat.succ_mul]; omega
    rw [eq,timeline_commute] at both
    exact both

/-- One fixed program for all sides, horizons, raw words and certificates.
Tick count includes both plane directions, all port reads and the final read. -/
theorem prepared (D : Device (d+1) A) (x w : Word) (m t : ℕ) (mem : ℕ→Square (d+1) A)
    (initial : Encoded m false (load D x w) mem) :
    ∃ out, Path (program D) x w (.inl (program D).start) (bank (grid (d+1) m) t 0 0 mem)
      (ticks (d+1) m t) (.inr (answer D m t x w)) out := by
  simpa [answer] using from_round D x w m t 0 false mem (load D x w) initial

theorem position_cap (d m t : ℕ) (mem : ℕ→Square d A) (z : Reg d) :
    (bank (grid d m) t 0 0 mem).pos z ≤ 2*volume d m+t := by
  cases z with
  | tap j=>
    have small:=stride_le_volume m (portIndex d j)
    simp only [bank,positions,grid,Nat.add_zero]
    split <;> omega
  | _=>simp [bank,positions,grid] <;> omega

/-- Actual one-head transition count from the corresponding prepared work
tape. `ShellCursor.native` applies from raw blank work after a loader supplies
the stated `Encoded` invariant and unary initial positions. -/
theorem tape (D : Device (d+1) A) (x w : Word) (m t : ℕ) (mem : ℕ→Square (d+1) A)
    (initial : Encoded m false (load D x w) mem) :
    ∃ (v : ℕ) (out : Bank (Reg (d+1)) (Square (d+1) A)),
      v ≤ ticks (d+1) m t*(2*(2*volume (d+1) m+t)+ticks (d+1) m t+3) ∧
      (Tape.table (program D)).run (Tape.frame (program D) x w (.inl (program D).start)
        (bank (grid (d+1) m) t 0 0 mem)) v =
        Tape.frame (program D) x w (.inr (answer D m t x w)) out := by
  obtain ⟨out,path⟩:=prepared D x w m t mem initial
  obtain ⟨v,small,done⟩:=follows (program D) path _ (position_cap _ _ _ _)
  exact ⟨v,out,small,done⟩

end PhysicalPnp.ShellSerial.Native
