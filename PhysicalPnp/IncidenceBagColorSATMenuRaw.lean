import PhysicalPnp.IncidenceBagColorSATMenu
import PhysicalPnp.SerializedCNFSize

/-! The canonical binary files keep the physical numbering of the typed
boards. Each original name has three consecutive occurrences, so the
dense name packer returns the identity order, for every choice of signs. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu

open Std.Sat

def file (s : Bits k) := HistoryCNF.serialize (source s)

private theorem keys (ids : List (Fin k)) (s : Bits k) (distinct : ids.Nodup) :
    SpectralRawFormula.names ((groups ids s).relabel Fin.val)=ids.map Fin.val := by
  induction ids with
  | nil=>rfl
  | cons i ids ih=>
    obtain ⟨apart,nd⟩:=List.nodup_cons.mp distinct
    have rest : (SpectralRawFormula.occurrences ((groups ids s).relabel Fin.val)).dedup=ids.map Fin.val:=ih nd
    change (i.val::i.val::i.val::SpectralRawFormula.occurrences ((groups ids s).relabel Fin.val)).dedup=
      i.val::ids.map Fin.val
    rw [List.dedup_cons_of_mem (by simp),List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_not_mem' (by rw [rest]; exact fun h=>apart ((List.mem_map_of_injective Fin.val_injective).mp h)),rest]

theorem packed_names (s : Bits k) :
    (SpectralRawFormula.pack ((source s).relabel Fin.val)).names=List.range k := by
  exact (keys _ s (List.nodup_finRange k)).trans (List.map_coe_finRange k)

private theorem lift_injective (f : α→β) (inj : Function.Injective f) :
    Function.Injective (CNF.relabel f) := by
  apply List.map_injective_iff.mpr
  apply List.map_injective_iff.mpr
  intro a b eq
  obtain ⟨x,u⟩:=a
  obtain ⟨y,v⟩:=b
  change (f x,u)=(f y,v) at eq
  exact Prod.ext (inj (congrArg Prod.fst eq)) (congrArg (fun p : β×Bool=>p.2) eq)

private theorem relabel_twice (F : CNF α) (f : α→β) (g : β→γ) :
    (F.relabel f).relabel g=F.relabel (g∘f) := by
  simp [CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem compile_cast (F : CNF (Fin n)) (eq : n=m) : compile (F.relabel (Fin.cast eq))=compile F := by
  subst m
  rw [show Fin.cast (rfl : n=n)=id from rfl,CNF.relabel_id]

theorem raw_board (s : Bits k) : raw (file s)=compile (source s) := by
  let p:=SpectralRawFormula.pack ((source s).relabel Fin.val)
  have got : SpectralRawFormula.parse (file s)=some p := by simp [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize,p]
  have names : p.names=List.range k:=packed_names s
  have count : p.names.length=k:=by rw [names,List.length_range]
  have num (i : Fin p.names.length) : p.names.get i=i.val := by
    simp [List.get_eq_getElem,names]
  have restored : p.formula.relabel p.names.get=(source s).relabel Fin.val:=SpectralRawFormula.restore _
  have display : p.formula.relabel (Fin.cast count)=source s := by
    apply lift_injective Fin.val Fin.val_injective
    rw [relabel_twice]
    exact (congrArg (fun f=>p.formula.relabel f) (funext (fun i=>(num i).symm))).trans restored
  rw [raw,got]
  exact (compile_cast _ count).symm.trans (congrArg compile display)

theorem file_sat (s : Bits k) : HistoryCNF.BinarySAT (file s) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨s,(eval_iff s s).mpr rfl⟩

theorem file_injective (k : ℕ) : Function.Injective (file (k:=k)) := by
  intro s t same
  have parsed:=congrArg HistoryCNF.parse same
  simp only [file,HistoryCNF.parse_serialize,Option.some.injEq] at parsed
  have eq:=lift_injective Fin.val Fin.val_injective parsed
  apply (eval_iff t s).mp
  rw [←eq]
  exact (eval_iff s s).mpr rfl

def bitLength (k : ℕ) := 1+13*k+6*((List.finRange k).map (fun i=>i.val.size)).sum

theorem file_length (s : Bits k) : (file s).length=bitLength k := by
  have sum (ids : List (Fin k)) : ((groups ids s).map (fun c=>2+SerializedCNFSize.body c)).sum=
      13*ids.length+6*(ids.map (fun i=>i.val.size)).sum := by
    induction ids with
    | nil=>rfl
    | cons i ids ih=>
      have digits : SerializedCNFSize.digits i.val=i.val.size:=
        (SerializedCNFSize.digits_spec i.val).symm.trans (Nat.size_eq_bits_len _)
      change 2+SerializedCNFSize.body (unit i (s i))+(2+SerializedCNFSize.body (taut i)+
        ((groups ids s).map (fun c=>2+SerializedCNFSize.body c)).sum)=_
      rw [ih]
      simp only [SerializedCNFSize.body,unit,taut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.length_cons,digits]
      omega
  rw [file,SerializedCNFSize.exact_size,SerializedCNFSize.length,source,sum,List.length_finRange,bitLength]
  omega

theorem raw_menu {Γ : Type} [Fintype Γ] (k : ℕ) (proposal : Γ→ℕ→Bool)
    (enough : ∀s : Bits k,∃j,(Third.check (raw (file s)).edges Finset.univ
      (sites (proposal j) (raw (file s)).sites)).value.isSome=true) : 2^k≤Fintype.card Γ := by
  apply menu_lower k proposal
  intro s
  obtain ⟨j,ok⟩:=enough s
  rw [raw_board] at ok
  exact ⟨j,(Third.check_iff ..).mp ok⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Menu
