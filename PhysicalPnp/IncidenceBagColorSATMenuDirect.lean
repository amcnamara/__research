import PhysicalPnp.IncidenceBagColorSATMenuRaw

/-! The exponential menu size is attained. An input-dependent reader instead
extracts the forced signs from the original singleton clauses and constructs
one successful full proposal. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu

open Std.Sat

def colorClass (g : Fin n→Palette) (u : ℕ) : Bool := if h:u<n then g ⟨u,h⟩==2 else false

private theorem on_class (g : Fin n→Palette) (i : Fin n) : i∈sites (colorClass g) n ↔ g i=2 := by
  simp [sites,colorClass,i.isLt]

theorem class_valid (es : Edges n) (g : Fin n→Palette) (h : Proper es g) :
    Third.Valid es Finset.univ (sites (colorClass g) n) := by
  refine ⟨Finset.subset_univ _,?_,?_⟩
  · intro e edge l r
    exact h e edge (((on_class ..).mp l).trans ((on_class ..).mp r).symm)
  · refine ⟨fun i=>decide (g i=1),fun e edge l r=>?_⟩
    have binary : ∀a b : Palette,a≠2→b≠2→a≠b→decide (a=1)≠decide (b=1):=by decide
    exact binary _ _ (fun yes=>(Finset.mem_sdiff.mp l).2 ((on_class ..).mpr yes))
      (fun yes=>(Finset.mem_sdiff.mp r).2 ((on_class ..).mpr yes)) (h e edge)

def choice (s : Bits k) : ℕ→Bool := colorClass (fromModel (source s) s)

theorem accepted_choice (s : Bits k) :
    (Third.check (raw (file s)).edges Finset.univ (sites (choice s) (raw (file s)).sites)).value.isSome=true := by
  rw [raw_board,Third.check_iff]
  exact class_valid _ _ (color_proper _ _ ((eval_iff s s).mpr rfl))

theorem optimal (k : ℕ) : Fintype.card (Bits k)=2^k ∧
    ∀s : Bits k,∃j : Bits k,(Third.check (raw (file s)).edges Finset.univ
      (sites (choice j) (raw (file s)).sites)).value.isSome=true := by
  exact ⟨by simp [Bits],fun s=>⟨s,accepted_choice s⟩⟩

def signs (F : CNF ℕ) (n : ℕ) : Bits n := fun i=>decide ([(i.val,true)]∈F)

theorem signs_read (s : Bits k) : signs ((source s).relabel Fin.val) k=s := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [signs,decide_eq_true_eq]
  constructor
  · intro hit
    obtain ⟨c,entry,found⟩:=List.mem_map.mp hit
    obtain ⟨j,_,inside⟩:=List.mem_flatMap.mp entry
    rcases (show c=unit j (s j) ∨ c=taut j from by simpa using inside) with rfl|rfl
    · have eq : j.val=i.val ∧ s j=true := by simpa [CNF.Clause.relabel,unit] using found
      exact (Fin.ext eq.1) ▸ eq.2
    · simp [CNF.Clause.relabel,taut] at found
  · intro pos
    exact List.mem_map.mpr ⟨unit i (s i),List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩,
      by simp [CNF.Clause.relabel,unit,pos]⟩

def readFile (x : Word) : ℕ→Bool :=
  match HistoryCNF.parse x with
  | none=>fun _=>false
  | some F=>choice (signs F (F.length/2))

theorem read_once (s : Bits k) : readFile (file s)=choice s := by
  have count : (source s).length=2*k:=by
    simpa [source] using (group_sizes (List.finRange k) s).1
  have len : ((source s).relabel Fin.val).length/2=k := by
    change ((source s).map (CNF.Clause.relabel Fin.val)).length/2=k
    rw [List.length_map,count,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [readFile,file,HistoryCNF.parse_serialize]
  change choice (signs ((source s).relabel Fin.val) (((source s).relabel Fin.val).length/2))=choice s
  rw [len,signs_read]

theorem one_proposal (s : Bits k) :
    (Third.check (raw (file s)).edges Finset.univ
      (sites (readFile (file s)) (raw (file s)).sites)).value.isSome=true := by
  rw [read_once]; exact accepted_choice s

def installed (s : Bits k) : Finset ℕ :=
  (Finset.range (3+13*k)).filter (fun i=>choice s i=true)

def readsSet (B : Board) (H : Finset ℕ) : Bool :=
  (Third.check B.edges Finset.univ (sites (fun u=>decide (u∈H)) B.sites)).value.isSome

theorem installed_ok (s : Bits k) : readsSet (raw (file s)) (installed s)=true := by
  have extent : (raw (file s)).sites=3+13*k:= (congrArg Board.sites (raw_board s)).trans (source_sizes s).1
  have eq : sites (fun u=>decide (u∈installed s)) (raw (file s)).sites=
      sites (choice s) (raw (file s)).sites := by
    ext i
    have fits : i.val<3+13*k:=extent ▸ i.isLt
    simp [installed,fits]
  rw [readsSet,eq]
  exact accepted_choice s

theorem sets_lower (k : ℕ) (menu : Finset (Finset ℕ))
    (covers : ∀s : Bits k,∃H∈menu,readsSet (raw (file s)) H=true) : 2^k≤menu.card := by
  have result:=raw_menu (Γ:=↥menu) k (fun q i=>decide (i∈q.val)) (fun s=>by
    obtain ⟨q,mem,h⟩:=covers s
    exact ⟨⟨q,mem⟩,h⟩)
  simpa using result

def fullMenu (k : ℕ) : Finset (Finset ℕ) := (Finset.univ : Finset (Bits k)).image installed

theorem exact_sets (k : ℕ) : (fullMenu k).card=2^k ∧
    ∀s : Bits k,∃H∈fullMenu k,readsSet (raw (file s)) H=true := by
  have covers (s : Bits k) : ∃H∈fullMenu k,readsSet (raw (file s)) H=true :=
    ⟨installed s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,installed_ok s⟩
  have cap : (fullMenu k).card≤2^k:=by
    simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
      (Finset.card_image_le (s:=(Finset.univ : Finset (Bits k))) (f:=installed))
  exact ⟨cap.antisymm (sets_lower k _ covers),covers⟩

/-- Scan the unit signs into a retained vector and construct one full
finite proposal using the canonical model coloring of this family. -/
def publicSet (x : Word) : Finset ℕ :=
  match HistoryCNF.parse x with
  | none=>∅
  | some F=>let row:=Vector.ofFn (signs F (F.length/2)); installed row.get

theorem public_set (s : Bits k) :
    readsSet (raw (file s)) (publicSet (file s))=true := by
  have count : ((source s).relabel Fin.val).length/2=k:=by
    have rows : (source s).length=2*k:=by
      simpa [source] using (group_sizes (List.finRange k) s).1
    change ((source s).map (CNF.Clause.relabel Fin.val)).length/2=k
    rw [List.length_map,rows,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have layout : publicSet (file s)=installed s := by
    rw [publicSet,file,HistoryCNF.parse_serialize]
    change installed (Vector.ofFn (signs ((source s).relabel Fin.val) (((source s).relabel Fin.val).length/2))).get=installed s
    rw [count,signs_read]
    apply congrArg installed
    funext i
    simp [Vector.get]
  exact layout ▸ installed_ok s

end PhysicalPnp.IncidenceBag.Color.SAT.Menu
