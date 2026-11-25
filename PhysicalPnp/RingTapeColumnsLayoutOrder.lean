import PhysicalPnp.RingTapeColumnsLinks
import PhysicalPnp.RingTapeOrbitMathRows
import PhysicalPnp.RingTapeScheduleLookup
import Mathlib.Data.List.Perm.Subperm

/-! The first printed column is a bijective enumeration of all physical
station numbers. The other two fields on every row are the two actual
permutation images, including the wrap within each repeated-name fiber. -/
namespace PhysicalPnp.RingTapeColumns
open RingTape WiringTripleRouting RingTapeOrbitMath
open SharingCircle (Triple)

def links (o : Occ m) : List (Place m) :=
  colors.flatMap (fun a=>colors.map (link o a))
def originals (i : Fin m) : List (Place m) := colors.map (original i)
def places (m : ℕ) := (occurrences m).flatMap links++(List.finRange m).flatMap originals

def stamp (F : List (Triple ℕ)) (c : Color) (v : Place F.length) :=
  number F.length (column (next (name F)) c v)

def order (F : List (Triple ℕ)) := (places F.length).map (stamp F 0)

private theorem in_colors (c : Color) : c∈colors := by fin_cases c <;> decide

theorem includes (m : ℕ) (z : Place m) : z∈places m := by
  cases z with
  | inl x=>
    obtain ⟨o,a,k⟩:=x
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨o,occurs _,List.mem_flatMap.mpr
      ⟨a,in_colors a,List.mem_map.mpr ⟨k,in_colors k,rfl⟩⟩⟩)
  | inr y=>
    obtain ⟨i,r⟩:=y
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨r,in_colors r,rfl⟩⟩)

private theorem flat_length (xs : List A) (f : A→List B) (k : ℕ) (len : ∀a,(f a).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil=>simp
  | cons a l ih=>simp [len,ih,Nat.succ_mul,Nat.add_comm]

theorem order_perm (F : List (Triple ℕ)) : (order F).Perm (List.finRange (30*F.length)) := by
  have all (i : Fin (30*F.length)) : i∈order F := by
    obtain ⟨z,eq⟩:=((column (next (name F)) 0).trans (number F.length)).surjective i
    exact List.mem_map.mpr ⟨z,includes _ _,eq⟩
  have l : (order F).length=30*F.length := by
    simp only [order,places,List.length_map,List.length_append,
      flat_length _ links 9 (fun _=>rfl),flat_length _ originals 3 (fun _=>rfl),
      occurrence_count,List.length_finRange]
    omega
  exact (((List.nodup_finRange _).subperm (fun i _=>all i)).perm_of_length_le
    (by simp [l])).symm

def three (F : List (Triple ℕ)) (v : Place F.length) : Word := keys (colors.map (fun c=>(stamp F c v).val))

theorem as_input (F : List (Triple ℕ)) :
    (places F.length).flatMap (three F)=RingTapeSchedule.input (rail F) (copy F) (order F) := by
  rw [RingTapeSchedule.input_fields]
  simp only [order,List.flatMap_map,Function.comp_def]
  apply congrArg (List.flatMap · _)
  funext v
  simp only [three,colors,keys,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    rail,copy,compile_eq,stamp,endpoint_row,List.append_assoc]

private theorem num_link (o : Occ m) (a t : Color) :
    (number m (Sum.inl (o,a,t))).val=9*ordinal o+3*a.val+t.val := by
  change t.val+3*a.val+9*ordinal o=_
  omega
private theorem num_anchor (o : Occ m) : (number m (Sum.inr o)).val=9*(m*3)+ordinal o := by
  change (m*3)*(3*3)+ordinal o=_
  omega

theorem link_value (F : List (Triple ℕ)) (o : Occ F.length) (a k c : Color) :
    (linkAddress a k c).value (F.length*3) (ordinal o) (ordinal (next (name F) o)) =
      (stamp F c (link o a k)).val := by
  change (linkAddress a k c).value _ _ _=(number _ (forward _ c (.inl (o,a,k)))).val
  by_cases hu:c-(a+k)=0
  · simp only [linkAddress,forward,if_pos hu,primary]
    split_ifs <;> simp [Address.value,anchor,strand,num_link,num_anchor]
  · simp only [linkAddress,forward,if_neg hu,aux,Address.value,num_link,Nat.add_assoc]

theorem original_value (F : List (Triple ℕ)) (i : Fin F.length) (r c : Color) :
    (originalAddress r c).value 0 (3*i.val) 0=(stamp F c (original i r)).val := by
  change _=(number _ (Sum.inl ((i,c-r),c,0))).val
  rw [num_link]
  change 9*(3*i.val)+(9*(c-r).val+3*c.val)=9*((c-r).val+3*i.val)+3*c.val+0
  omega

theorem link_group (F : List (Triple ℕ)) (o : Occ F.length) :
    rendering linkFields (F.length*3) (ordinal o) (ordinal (next (name F) o))=
      (links o).flatMap (three F) := by
  simp only [rendering,linkFields,links,three,keys,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,
    List.map_map,Function.comp_def,link_value]

theorem original_group (F : List (Triple ℕ)) (i : Fin F.length) :
    rendering originalFields 0 (3*i.val) 0=(originals i).flatMap (three F) := by
  simp only [rendering,originalFields,originals,three,keys,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,
    List.map_map,Function.comp_def,original_value]

private theorem link_tail (F : List (Triple ℕ)) (xs : List (Occ F.length)) (j : ℕ)
    (ordered : ∀ i : Fin xs.length,ordinal (xs.get i)=j+i.val) :
    linksAt (F.flatMap Triple.sites) j (xs.map (name F))=
      xs.flatMap (fun o=>(links o).flatMap (three F)) := by
  induction xs generalizing j with
  | nil=>rfl
  | cons o os ih=>
    have curr:ordinal o=j:=by simpa using ordered ⟨0,by simp⟩
    have follow:=ih (j+1) (fun i=>by
      have h:=ordered i.succ
      change ordinal (os.get i)=j+(i.val+1) at h
      omega)
    simp only [List.map_cons,linksAt,List.flatMap_cons,follow,flat_count]
    rw [←curr,nextKey_flat,link_group]

theorem links_layout (F : List (Triple ℕ)) : let xs:=F.flatMap Triple.sites
    linksAt xs 0 xs=((occurrences F.length).flatMap links).flatMap (three F) := by
  rw [List.flatMap_assoc]
  exact (congrArg (linksAt (F.flatMap Triple.sites) 0) (key_order F)).trans
    (link_tail F _ 0 (fun i=>by simpa using ordered_occurrences F.length i))

end PhysicalPnp.RingTapeColumns
