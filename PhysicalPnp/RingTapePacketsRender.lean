import PhysicalPnp.RingTapePackets

/-! The finite clause printer uses the original itinerary as read-only data.
Four boundary cursors delimit three fields. A fifth cursor replays each
selected source literal and returns to zero. -/
namespace PhysicalPnp.RingTapePackets.Native
open Std.Sat HistoryWriter HistoryWriter.Nested HistoryWriter.RecordCode

inductive Cursor | first | second | third | last | scratch deriving DecidableEq, Fintype

def slots (a b c d : ℕ) : Cursor → ℕ
  | .first => a | .second => b | .third => c | .last => d | .scratch => 0

def low : Fin 3 → Cursor := pick .first .second .third
def high : Fin 3 → Cursor := pick .second .third .last

theorem low_ne (v : Fin 3) : low v ≠ .scratch := by fin_cases v <;> decide
theorem high_ne (v : Fin 3) : high v ≠ .scratch := by fin_cases v <;> decide

theorem mark_bit (pre tail : Word) (v : Bool) :
    layout (pre ++ v :: tail) [] (pre.length : ℤ) = .bit v := by
  simp [layout,List.append_assoc,List.getElem?_append_right (show (pre.map Mark.bit).length ≤ pre.length by simp)]

theorem mark_end (pre : Word) : layout pre [] (pre.length : ℤ) = .delimiter := by
  simp [layout,List.getElem?_append_right (show (pre.map Mark.bit).length ≤ pre.length by simp)]

def trueBit (m : Mark) : Bool := decide (m = .bit true)

def slice (v : Fin 3) : Script Cursor :=
  .loop .scratch (high v) (.on .scratch (fun _ r => r (low v)) .skip
    (.on .scratch (fun m _ => trueBit m) (.bit true) (.bit false)))

def address (v : Port) : Script Cursor :=
  .seq (.on (low v.1) (fun m _ => trueBit m)
    (text (lanePrefix v.2 true)) (text (lanePrefix v.2 false))) (slice v.1)

def literal (l : Port × Bool) : Script Cursor := .seq (text [true,l.2]) (address l.1)

def rowProgram (c : CNF.Clause Port) : Script Cursor :=
  batch [text [true],batch (c.map literal),text [false]]

def table (F : CNF Port) : Script Cursor := batch (F.map rowProgram)

theorem table_safe (F : CNF Port) : (table F).Safe := by
  apply (safe_batch _).mpr
  intro p hp
  obtain ⟨c,_,rfl⟩:=List.mem_map.mp hp
  have hl (l : Port × Bool) : (literal l).Safe := by
    simp [literal,address,slice,Script.Safe,Script.changes,Ne.symm (high_ne _)]
  have hb : (batch (c.map literal)).Safe := by
    apply (safe_batch _).mpr
    intro q hq
    obtain ⟨l,_,rfl⟩:=List.mem_map.mp hq
    exact hl l
  simpa only [rowProgram,batch,Script.Safe,safe_text,true_and,and_true] using hb

theorem table_quiet (F : CNF Port) (r : Cursor) (h:r ≠ .scratch) : ¬(table F).changes r := by
  intro hp
  obtain ⟨q,hq,change⟩ := (changes_batch _ _).mp hp
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
  have hb : ¬(batch (c.map literal)).changes r := by
    intro t
    obtain ⟨g,hg,chg⟩:=(changes_batch _ _).mp t
    obtain ⟨l,_,rfl⟩:=List.mem_map.mp hg
    simp [literal,address,slice,Script.changes,h] at chg
  simp only [rowProgram,batch,Script.changes,changes_text,hb,false_or,or_false] at change

private theorem fold_add (f : ℕ→Word) (i a b : ℕ) :
    fold f i (a+b)=fold f i a++fold f (i+a) b := by
  induction a generalizing i with
  | zero=>simp [fold]
  | succ a ih=>
    rw [Nat.succ_add,fold,fold,ih]
    simp only [List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private def atOrAfter (x : Word) (lo i : ℕ) : Word :=
  if i<lo then [] else [trueBit (layout x [] i)]

private theorem fold_before (x : Word) (lo i a : ℕ) (h:i+a≤lo) :
    fold (atOrAfter x lo) i a=[] := by
  induction a generalizing i with
  | zero=>rfl
  | succ a ih=>simp [fold,atOrAfter,show i<lo by omega,ih (i+1) (by omega)]

private theorem fold_during (lo : ℕ) (pre s tail : Word) (h:lo≤pre.length) :
    fold (atOrAfter (pre++s++tail) lo) pre.length s.length=s := by
  induction s generalizing pre with
  | nil=>rfl
  | cons b s ih=>
    simp only [List.length_cons,fold]
    have rest:=ih (pre++[b]) (by simp;omega)
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at rest ⊢
    rw [rest]
    simp only [atOrAfter,if_neg (not_lt.mpr h),List.cons_append,mark_bit,trueBit]
    cases b <;> rfl

theorem slice_value (role : Fin 3) (a : Cursor→ℕ) (pre s tail : Word)
    (left : a (low role)=pre.length) (right : a (high role)=pre.length+s.length) :
    (slice role).value (pre++s++tail) a=s := by
  let x:=pre++s++tail
  change fold _ 0 (a (high role))=s
  have piece (u : ℕ) :
      (Script.on Cursor.scratch (fun _ r=>r (low role)) .skip
        (.on Cursor.scratch (fun m _=>trueBit m) (.bit true) (.bit false))).value x
          (Function.update a Cursor.scratch u)=atOrAfter x pre.length u := by
    simp only [Script.value,testAt,Function.update_self,Function.update_of_ne (low_ne role),left,
      decide_eq_true_eq,atOrAfter]
    split <;> simp_all
    cases trueBit (layout x [] u) <;> rfl
  rw [funext piece,right,fold_add,fold_before _ _ _ _ (by omega)]
  simpa only [List.nil_append,Nat.zero_add] using fold_during pre.length pre s tail (le_refl _)

private theorem tag (pre s : Word) :
    trueBit (layout (pre++s) [] pre.length)=nonempty (cut s).1 := by
  cases s with
  | nil=>simp [trueBit,mark_end,cut,nonempty]
  | cons b s=>
    rw [mark_bit]
    cases b <;> cases s <;> rfl

theorem address_value (v : Port) (a : Cursor→ℕ) (pre s : Word)
    (left:a (low v.1)=pre.length) (right:a (high v.1)=pre.length+(cut s).1.length) :
    (address v).value (pre++s) a=lanePrefix v.2 (nonempty (cut s).1)++(cut s).1 := by
  have copy:=slice_value v.1 a pre (cut s).1 (cut s).2 left right
  rw [List.append_assoc,cut_split] at copy
  simp only [address,Script.value,testAt,left,tag,value_text,copy]
  cases nonempty (cut s).1 <;> rfl

def delimit (pre s : Word) : Cursor→ℕ :=
  let f:=parts s
  slots pre.length (pre.length+f.first.length)
    (pre.length+f.first.length+f.second.length)
    (pre.length+f.first.length+f.second.length+f.third.length)

theorem replay (pre s : Word) (v : Port) :
    (address v).value (pre++s) (delimit pre s)=
      let f:=parts s
      let w:=pick f.first f.second f.third v.1
      lanePrefix v.2 (nonempty w)++w := by
  obtain ⟨r,l⟩:=v
  fin_cases r
  · exact address_value _ _ _ _ rfl rfl
  · have h:=address_value (1,l) (delimit pre s) (pre++(cut s).1) (cut s).2
        (by simp [delimit,parts,slots,low,pick,Nat.add_assoc]) (by simp [delimit,parts,slots,high,pick,Nat.add_assoc])
    rw [List.append_assoc,cut_split] at h
    exact h
  · have h:=address_value (2,l) (delimit pre s) (pre++(cut s).1++(cut (cut s).2).1) (cut (cut s).2).2
        (by simp [delimit,parts,slots,low,pick,Nat.add_assoc]) (by simp [delimit,parts,slots,high,pick,Nat.add_assoc])
    simp only [List.append_assoc,cut_split] at h
    exact h

theorem table_value (F : CNF Port) (pre s : Word) :
    (table F).value (pre++s) (delimit pre s)=render (fun v:Port=>
      let f:=parts s
      let w:=pick f.first f.second f.third v.1
      lanePrefix v.2 (nonempty w)++w) F := by
  simp [table,rowProgram,render,clause,literal,Script.value,replay,List.flatMap_map,Function.comp_def]

theorem station_value (pre s : Word) :
    (table template).value (pre++s) (delimit pre s)=
      body (parts s).first (parts s).second (parts s).third := table_value _ _ _

end PhysicalPnp.RingTapePackets.Native
