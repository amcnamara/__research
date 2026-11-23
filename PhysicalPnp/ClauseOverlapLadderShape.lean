import PhysicalPnp.ClauseOverlapLadder

/-! Exact public resources and matched wire incidence for the two-chain family. -/
namespace PhysicalPnp.ClauseOverlapLadder

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

def Group.ports (g : Group n) := [g.left,g.middle,g.right]
def shape (F : Formula n) := F.map (List.map Prod.fst)

theorem Group.emit_shape (g : Group n) : shape g.emit = List.replicate 4 g.ports := rfl

theorem shape_compile (gs : List (Group n)) :
    shape (compile gs) = gs.flatMap (fun g => List.replicate 4 g.ports) := by
  simp only [shape,compile,List.map_flatMap]
  rfl

/-- Every ordered clause occurrence has exactly the same ordered site occurrences
for every programming of both independent sign arrays. -/
theorem matched_shape (a d a' d' : Word b) : shape (formula a d) = shape (formula a' d') := by
  simp [formula,shape_compile,groups,halfGroups,List.flatMap_map,Group.ports,edge]

theorem Group.map_row (g : Group n) (p q : Bool) : (g.row p q).map Prod.fst=g.ports := rfl

private theorem row_ports (g : Group n) {c : CNF.Clause (Fin n)} (mem : c∈g.emit) :
    c.map Prod.fst = g.ports := by
  simp only [Group.emit,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rfl

theorem edge_proper (side : Bool) (i : Fin b) (rhs : Bool) : (edge side i rhs).ports.Nodup := by
  cases side <;> simp [Group.ports, edge, node,separator,inlet,Fin.ext_iff]

theorem lock_proper (side : Bool) (j : Fin (b+1)) (bit : Bool) :
    (lock side j bit).ports.Nodup := by
  cases side <;> simp [Group.ports, lock,node,pad,inlet]

private theorem half_proper (side : Bool) (a : Word b) (g : Group (count b))
    (mem : g∈halfGroups side a) : g.ports.Nodup := by
  simp only [halfGroups,List.mem_cons,List.mem_append,List.mem_map,List.mem_finRange,
    true_and,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | ⟨i,rfl⟩ | rfl
  · exact lock_proper ..
  · exact edge_proper ..
  · exact lock_proper ..

theorem clause_shape (a d : Word b) {c : CNF.Clause (Fin (count b))} (mem : c∈formula a d) :
    c.length=3 ∧ (c.map Prod.fst).Nodup := by
  obtain ⟨g,mg,mc⟩ := List.mem_flatMap.mp mem
  have names := row_ports g mc
  refine ⟨?_, names ▸ ?_⟩
  · simpa only [List.length_map] using congrArg List.length names
  · rcases List.mem_append.mp mg with h|h <;> exact half_proper _ _ _ h

theorem group_count (a d : Word b) : (groups a d).length = 2*b+4 := by
  simp [groups,halfGroups]
  omega

theorem clause_count (a d : Word b) : (formula a d).length = 8*b+16 := by
  have len (gs : List (Group (count b))) : (compile gs).length = 4*gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change (g.emit ++ compile gs).length = 4*(_+1)
      rw [List.length_append,ih]
      change 4+4*gs.length=_
      omega
  rw [formula,len, group_count]
  omega

theorem literal_count (a d : Word b) : ((formula a d).map List.length).sum = 24*b+48 := by
  have h : (formula a d).map List.length = (formula a d).map (fun _ => 3) :=
    List.map_congr_left fun _ mem => (clause_shape a d mem).1
  rw [h,List.map_const', List.sum_replicate_nat,clause_count]
  omega

private def encodedShape (s : List (List (Fin n))) : ℕ :=
  1+(s.map (fun c=>2+(c.map (fun i=>3+2*SerializedCNFSize.digits i.val)).sum)).sum

private theorem encoded_shape (F : Formula n) : (HistoryCNF.serialize F).length=encodedShape (shape F) := by
  simp [SerializedCNFSize.exact_size, SerializedCNFSize.length, SerializedCNFSize.body,
    encodedShape, shape, List.map_map, Function.comp_def]

theorem matched_length (a d a' d' : Word b) :
    (HistoryCNF.serialize (formula a d)).length=(HistoryCNF.serialize (formula a' d')).length := by
  rw [encoded_shape, encoded_shape, matched_shape a d a' d']

theorem raw_sat_iff (hb : 0<b) (a d : Word b) :
    HistoryCNF.binarySATLanguage (HistoryCNF.serialize (formula a d))=true ↔ total a=total d := by
  rw [HistoryCNF.binarySATLanguage_correct, HistoryCNF.serialize_sat_iff,joined_sat_iff hb]

/-- In a nonempty chain, every suffix of separator bits has precisely one
accepted extension at its first coordinate. -/
def separatorEquiv (a : Word (b+1)) : {s : Word (b+1) // total s = !total a} ≃ Word b where
  toFun s := Fin.tail s.val
  invFun r := ⟨Fin.cons ((!total a) ^^ total r) r, by
    change (((!total a) ^^ total r) ^^ total r) = !total a
    cases total a <;> cases total r <;> rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      change ((!total a) ^^ total (Fin.tail s.val)) = s.val 0
      have h : (s.val 0 ^^ total (Fin.tail s.val)) = !total a := s.property
      have cancel : ∀ u v w : Bool, (u ^^ v) = w → (w ^^ v) = u := by decide
      exact cancel _ _ _ h
    | succ i => rfl
  right_inv _ := rfl

theorem separator_count (a : Word (b+1)) :
    Fintype.card {s : Word (b+1) // total s = !total a} = 2^b := by
  simpa using Fintype.card_congr (separatorEquiv a)

end PhysicalPnp.ClauseOverlapLadder
