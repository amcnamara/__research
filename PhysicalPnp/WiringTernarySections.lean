import PhysicalPnp.WiringTernaryRead

/-! A public seven-name section reader. Each local ternary elimination and
peel reads actual junction rows. After joining the answers, the reader checks
every clause of the original raw file. The number of public sections is
inferred from the number of six-row records, never from the largest name. -/
namespace PhysicalPnp.WiringTernary.Sections

open Std.Sat
open SharingCircle (Triple)
open WiringResidue (Wiring formula move)

def label (i : ℕ) (j : Fin 7) := j.val+7*i

def cells (bs : Fin k→Wiring (Fin 7)) : Wiring (Fin k×Fin 7) :=
  (List.finRange k).flatMap (fun i=>(bs i).map (move (Prod.mk i)))

def printed (ids : List (Fin k)) (bs : Fin k→Wiring (Fin 7)) : Wiring ℕ :=
  ids.flatMap (fun i=>(bs i).map (move (label i.val)))

theorem move_rows (t : Triple α) (f : α→β) : (move f t).rows=t.rows.relabel f := rfl

theorem formula_move (W : Wiring α) (f : α→β) : formula (W.map (move f))=(formula W).relabel f := by
  induction W with
  | nil=>rfl
  | cons t ts ih=>simp [formula,CNF.relabel,move_rows,List.map_append] at ih ⊢; exact ih

theorem named (bs : Fin k→Wiring (Fin 7)) : HistoryCNF.parse (WiringResidue.emit (cells bs))=
    some (formula (printed (List.finRange k) bs)) := by
  rw [WiringResidue.emit,HistoryCNF.parse_serialize,WiringResidue.numbered,←formula_move,←formula_move]
  congr 2
  simp [cells,printed,List.map_flatMap,List.map_map,Function.comp_def,move,label,finProdFinEquiv];rfl

def localRows (W : Wiring ℕ) (i : ℕ) : Wiring (Fin 7) :=
  (W.filter fun t=>t.a/7==i).map (move (fun v : ℕ=>(v : Fin 7)))

theorem section_append (P Q : Wiring ℕ) (i : ℕ) : localRows (P++Q) i=localRows P i++localRows Q i := by
  simp [localRows,List.filter_append]

theorem section_local (W : Wiring (Fin 7)) (j i : ℕ) :
    localRows (W.map (move (label j))) i=if j=i then W else [] := by
  induction W with
  | nil=>simp [localRows]
  | cons t ts ih=>
    have div (v : Fin 7) : label j v/7=j:=by simp [label,Nat.add_mul_div_left,Nat.div_eq_of_lt v.isLt]
    have cast (v : Fin 7) : (label j v : Fin 7)=v:=by apply Fin.ext;simp [label]
    have id_ : move (fun v : ℕ=>(v : Fin 7)) (move (label j) t)=t:=by cases t;simp [move,cast]
    simp only [List.map_cons]
    change localRows ([move (label j) t]++_) i=_
    rw [section_append,ih]
    by_cases eq:j=i
    · rw [if_pos eq,if_pos eq]
      have hits : (move (label j) t).a/7=i:=(div t.a).trans eq
      simp [localRows,hits,id_]
    · rw [if_neg eq,if_neg eq]
      have misses : (move (label j) t).a/7≠i:=fun h=>eq ((div t.a).symm.trans h)
      simp [localRows,misses]

theorem section_absent (ids : List (Fin k)) (bs : Fin k→Wiring (Fin 7)) (i : Fin k)
    (absent : i∉ids) : localRows (printed ids bs) i.val=[] := by
  induction ids with
  | nil=>rfl
  | cons j js ih=>
    have neq:j.val≠i.val:=fun h=>absent (by simp [Fin.ext h])
    change localRows (((bs j).map _)++printed js bs) i.val=_
    rw [section_append,section_local,if_neg neq,ih (fun h=>absent (List.mem_cons_of_mem _ h))]
    rfl

theorem section_present (ids : List (Fin k)) (bs : Fin k→Wiring (Fin 7)) (i : Fin k)
    (nd : ids.Nodup) (hi : i∈ids) : localRows (printed ids bs) i.val=bs i := by
  induction ids with
  | nil=>simp at hi
  | cons j js ih=>
    obtain ⟨abs,unique⟩:=List.nodup_cons.mp nd
    change localRows (((bs j).map _)++printed js bs) i.val=_
    rw [section_append,section_local]
    by_cases eq:j=i
    · subst j;simp [section_absent js bs i abs]
    · have neq : j.val≠i.val:=fun h=>eq (Fin.ext h)
      simp [neq,ih unique ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))]

theorem section_all (bs : Fin k→Wiring (Fin 7)) (i : Fin k) :
    localRows (printed (List.finRange k) bs) i.val=bs i :=
  section_present _ _ _ (List.nodup_finRange _) (List.mem_finRange _)

def cell (W : Wiring ℕ) (i : ℕ) : Vector Bool 7 :=
  match solve (localRows W i) with | .witness u=>u | _=>Vector.replicate 7 false

def candidate (W : Wiring ℕ) : ℕ→Bool :=
  let k:=W.length/6
  let bank : Vector (Vector Bool 7) k:=Vector.ofFn (fun i=>cell W i.val)
  fun v=>if h:v/7<k then (bank.get ⟨v/7,h⟩).get (v : Fin 7) else false

def read (w : Word) : Option (ℕ→Bool) := do
  let F ← HistoryCNF.parse w
  let W ← parseRows F
  let x:=candidate W
  if F.eval x then return x else none

theorem read_sound (w : Word) (x : ℕ→Bool) (got : read w=some x) :
    ∃F,HistoryCNF.parse w=some F ∧ F.eval x=true := by
  cases raw:HistoryCNF.parse w with
  | none=>simp [read,raw] at got
  | some F=>
    cases loaded:parseRows F with
    | none=>simp [read,raw,loaded] at got
    | some W=>
      by_cases ok:F.eval (candidate W)=true
      · obtain rfl: candidate W=x:=by simpa [read,raw,loaded,ok] using got
        exact ⟨F,rfl,ok⟩
      · simp [read,raw,loaded,ok] at got

theorem printed_length (ids : List (Fin k)) (bs : Fin k→Wiring (Fin 7)) (shape : ∀i,(bs i).length=6) :
    (printed ids bs).length=ids.length*6 := by
  induction ids with
  | nil=>rfl
  | cons i ids ih=>
    change (((bs i).map _)++printed ids bs).length=_
    simp [ih,shape,Nat.succ_mul,Nat.add_comm]

theorem candidate_label (bs : Fin k→Wiring (Fin 7)) (shape : ∀i,(bs i).length=6) (i : Fin k) (j : Fin 7) :
    candidate (printed (List.finRange k) bs) (label i.val j)=(cell (printed (List.finRange k) bs) i.val).get j := by
  have cast : (label i.val j : Fin 7)=j:=by apply Fin.ext;simp [label]
  have div : label i.val j/7=i.val:=by simp [label,Nat.add_mul_div_left,Nat.div_eq_of_lt j.isLt]
  have md : label i.val j%7=j.val:=congrArg Fin.val cast
  simp [md,candidate,printed_length _ _ shape,div,cast,i.isLt,Vector.get]

theorem read_all (bs : Fin k→Wiring (Fin 7)) (shape : ∀i,(bs i).length=6)
    (localSuccess : ∀i,∃v,solve (bs i)=.witness v) :
    (read (WiringResidue.emit (cells bs))).isSome=true := by
  let W:=printed (List.finRange k) bs
  have good : (formula W).eval (candidate W)=true := by
    rw [WiringResidue.checks]
    intro t mem
    obtain ⟨i,_,l,hl,rfl⟩:=(by simpa [W,printed] using mem :
      ∃i : Fin k,True ∧ ∃l∈bs i,move (label i.val) l=t)
    rw [WiringResidue.move_holds]
    obtain ⟨v,vv⟩:=localSuccess i
    have same : candidate W ∘ label i.val=v.get:=by
      funext j;rw [Function.comp_apply,candidate_label _ shape];simp [cell,section_all,vv]
    rw [same]
    exact (WiringResidue.checks ..).mp (solve_model _ v vv) l hl
  simp [read,named,parse_formula,W] at good ⊢
  simp [good]

end PhysicalPnp.WiringTernary.Sections
