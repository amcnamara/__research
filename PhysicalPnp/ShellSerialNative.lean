import PhysicalPnp.ShellSerial
import PhysicalPnp.ShellCursorNative
import Mathlib.Tactic.DeriveFintype

/-! A single finite cursor program for any given local rule and dimension.
The two planes alternate roles. The head walks right across every slot, then
rewinds with its port cursors. Geometry and time enter only through initial
cursor positions and immutable wall flags on the work tape. -/
namespace PhysicalPnp.ShellSerial.Native

open ShellCursor

abbrev Square (d : ℕ) (A : Type) := Option (Tags d × (A × A))
abbrev Channels (d : ℕ) := Fin (d*2)
abbrev Cache (d : ℕ) (A : Type) := Channels d → Option A

inductive Reg (d : ℕ)
  | head | tap (j : Channels d) | begin | endPos | elapsed | limit
  deriving DecidableEq, Fintype

inductive Mode (d : ℕ) (A : Type)
  | time (side : Bool) | front (side : Bool)
  | sample (side : Bool) (k : Fin (d*2+1)) (seen : Cache d A)
  | back (side : Bool) | returnTap (side : Bool) (k : Fin (d*2+1))
  | output (side : Bool)
  deriving Fintype

def lane (side : Bool) (s : A × A) := if side then s.2 else s.1

def seen (side : Bool) (s : Square d A) := s.map (fun v=>(v.1,lane side v.2))

def observe (side : Bool) (s : Square d A) : Option A := s.map (fun v=>lane side v.2)

def result (D : Device d A) (side : Bool) (s : Square d A) (ns : Cache d A) : Square d A :=
  s.map fun v=>
    let out:=D.tick v.1 (lane side v.2) (fun z=>if v.1 z then none else ns ((portIndex d).symm z))
    (v.1,if side then (out,v.2.2) else (v.2.1,out))

theorem preserves (D : Device d A) (side : Bool) (s : Square d A) (ns : Cache d A) :
    seen side (result D side s ns)=seen side s := by cases s <;> cases side <;> rfl

private def pred (k : Fin (h+1)) (pos : 0<k.val) : Fin h := ⟨k.val-1,by have := k.isLt; omega⟩

private def selected (q : Mode d A) : Reg d := match q with
  | .time _=>.elapsed
  | .sample _ k _ | .returnTap _ k=>if h:0<k.val then .tap (pred k h) else .head
  | _=>.head

def program (D : Device d A) : Program (Reg d) (Square d A) (Mode d A) where
  start := .time false
  blank := none
  select := selected
  act q v := match q with
    | .time side => if v.here .limit then ⟨v.work,.stay,.inl (.output side)⟩
        else ⟨v.work,.right,.inl (.front side)⟩
    | .front side => if v.here .endPos then ⟨v.work,.stay,.inl (.back side)⟩
        else ⟨v.work,.stay,.inl (.sample side (Fin.last _) (fun _=>none))⟩
    | .sample side k ns => if h:0<k.val then
        let i:=pred k h
        ⟨v.work,.right,.inl (.sample side i.castSucc (Function.update ns i (observe side v.work)))⟩
        else ⟨result D side v.work ns,.right,.inl (.front side)⟩
    | .back side => if v.here .begin then ⟨v.work,.stay,.inl (.time (!side))⟩
        else ⟨v.work,.left,.inl (.returnTap side (Fin.last _))⟩
    | .returnTap side k => if h:0<k.val then
        let i:=pred k h
        ⟨v.work,.left,.inl (.returnTap side i.castSucc)⟩
        else ⟨v.work,.stay,.inl (.back side)⟩
    | .output side => ⟨v.work,.stay,.inr (((observe side v.work).map D.read).getD false)⟩

/-- The entire descriptor consists of unary cursor positions. -/
structure Layout (d : ℕ) where
  base : ℕ
  length : ℕ
  taps : Channels d → ℕ

def positions (g : Layout d) (t u head : ℕ) (ports : Channels d→ℕ) : Reg d→ℕ
  | .head=>g.base+head
  | .tap i=>g.taps i+ports i
  | .begin=>g.base
  | .endPos=>g.base+g.length
  | .elapsed=>u
  | .limit=>t

def bank (g : Layout d) (t u j : ℕ) (mem : ℕ→Square d A) : Bank (Reg d) (Square d A) :=
  ⟨positions g t u j (fun _=>j),mem⟩

private theorem store_same (b : Bank (Reg d) A) (r : Reg d) (dir : Direction) (k : Q⊕Bool) :
    store b r ⟨b.mem (b.pos r),dir,k⟩=⟨Function.update b.pos r (advance dir (b.pos r)),b.mem⟩ := by
  simp [store,Function.update_eq_self]

private theorem once {P : Program (Reg d) A Q} {x w : Word} {q : Q}
    {b b' : Bank (Reg d) A} {k : Q⊕Bool} (h : step P x w q b=(k,b')) :
    Path P x w (.inl q) b 1 k b' := by apply Path.step; rw [h]; exact .nil _ _

private def advanced (j k : ℕ) (i : Fin h) := if k ≤ i.val then j+1 else j

private def cache (g : Layout d) (side : Bool) (mem : ℕ→Square d A) (j k : ℕ) : Cache d A :=
  fun i=>if k ≤ i.val then observe side (mem (g.taps i+j)) else none

def neighbors (g : Layout d) (side : Bool) (mem : ℕ→Square d A) (j : ℕ) : Cache d A :=
  fun i=>observe side (mem (g.taps i+j))

private def sampled (g : Layout d) (t u j k : ℕ) (mem : ℕ→Square d A) : Bank (Reg d) (Square d A) :=
  ⟨positions g t u j (advanced j k),mem⟩

private theorem sample_one (D : Device d A) (x w : Word) (g : Layout d) (side : Bool)
    (t u j : ℕ) (mem : ℕ→Square d A) (i : Channels d) :
    step (program D) x w (.sample side i.succ (cache g side mem j (i.val+1)))
      (sampled g t u j (i.val+1) mem) =
    (.inl (.sample side i.castSucc (cache g side mem j i.val)),sampled g t u j i.val mem) := by
  have back : pred i.succ (Nat.zero_lt_succ _) = i := Fin.ext (by simp [pred])
  simp only [step,program,selected,Fin.val_succ,Nat.zero_lt_succ,dif_pos,back,view]
  congr 1
  · congr 2
    funext z
    by_cases e:z=i
    · subst z
      simp [cache,sampled,positions,advanced]
    · simp only [Function.update_of_ne e,cache]
      have ne : z.val ≠ i.val := fun h=>e (Fin.ext h)
      by_cases h:i.val ≤ z.val
      · simp [h,show i.val+1 ≤ z.val by omega]
      · simp [h,show ¬i.val+1 ≤ z.val by omega]
  · rw [store_same]
    congr 1
    funext r
    cases r with
    | tap z=>
      by_cases e:z=i
      · subst z; simp [sampled,positions,advanced,advance,Nat.add_assoc]
      · have ne : z.val≠i.val := fun h=>e (Fin.ext h)
        simp only [sampled,positions,Function.update_of_ne (show Reg.tap z ≠ Reg.tap i by simpa using e),advanced]
        by_cases h:i.val ≤ z.val
        · simp [h,show i.val+1 ≤ z.val by omega]
        · simp [h,show ¬i.val+1 ≤ z.val by omega]
    | _=>rfl

private theorem sample_path (D : Device d A) (x w : Word) (g : Layout d) (side : Bool)
    (t u j : ℕ) (mem : ℕ→Square d A) (k : ℕ) (h : k ≤ d*2) :
    Path (program D) x w (.inl (.sample side ⟨k,by omega⟩ (cache g side mem j k)))
      (sampled g t u j k mem) k (.inl (.sample side 0 (cache g side mem j 0)))
      (sampled g t u j 0 mem) := by
  induction k with
  | zero=>exact .nil _ _
  | succ k ih=>
    apply Path.step
    have first : step (program D) x w (.sample side ⟨k+1,by omega⟩ (cache g side mem j (k+1))) (sampled g t u j (k+1) mem) =
        (.inl (.sample side ⟨k,by omega⟩ (cache g side mem j k)),sampled g t u j k mem) :=
      sample_one D x w g side t u j mem (⟨k,by omega⟩ : Channels d)
    rw [first]
    exact ih (by omega)

def writeAt (D : Device d A) (g : Layout d) (side : Bool) (j : ℕ) (mem : ℕ→Square d A) :=
  Function.update mem (g.base+j) (result D side (mem (g.base+j)) (neighbors g side mem j))

theorem site_visit (D : Device d A) (x w : Word) (g : Layout d) (side : Bool)
    (t u j : ℕ) (mem : ℕ→Square d A) (inside : j<g.length) :
    Path (program D) x w (.inl (.front side)) (bank g t u j mem) (d*2+2)
      (.inl (.front side)) (bank g t u (j+1) (writeAt D g side j mem)) := by
  have start : Path (program D) x w (.inl (.front side)) (bank g t u j mem) 1
      (.inl (.sample side (Fin.last _) (cache g side mem j (d*2)))) (sampled g t u j (d*2) mem) := by
    apply once
    simp only [step,program,selected,view,bank,positions]
    rw [if_neg (by simp; omega)]
    have c : cache g side mem j (d*2)=fun _=>none := funext fun i=>by simp [cache,Nat.not_le_of_gt i.isLt]
    have p : advanced (h:=d*2) j (d*2)=fun _=>j := funext fun i=>by simp [advanced,Nat.not_le_of_gt i.isLt]
    simp [store,advance,sampled,p,c,positions,Function.update_eq_self]
  have stop : Path (program D) x w (.inl (.sample side 0 (cache g side mem j 0)))
      (sampled g t u j 0 mem) 1 (.inl (.front side)) (bank g t u (j+1) (writeAt D g side j mem)) := by
    apply once
    simp only [step,program,selected,Fin.val_zero,Nat.lt_irrefl,dif_neg,view,sampled,positions]
    apply congrArg (Prod.mk _)
    unfold store bank
    congr 1
    · funext r
      cases r <;> simp [positions,advanced,advance,Nat.add_assoc]
    · have same : cache g side mem j 0=neighbors g side mem j := by funext z; simp [cache,neighbors]
      simp [same,writeAt,positions]
  have merged:= (start.join (sample_path D x w g side t u j mem (d*2) (le_refl _))).join stop
  convert merged using 1; omega

end PhysicalPnp.ShellSerial.Native
