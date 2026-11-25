import PhysicalPnp.RingTapeScheduleEmit
import PhysicalPnp.RingTapePacketsBinary
import PhysicalPnp.WiringSingleRail
import Mathlib.Data.List.OfFn

/-! The twenty-one fields are precisely the three addresses at each of
seven consecutive stations of the prescribed single-rail embedding. -/
namespace PhysicalPnp.RingTapeSchedule
open SharingCircle (Order rot)
open WiringSingleRail (port copies)
open private destination neighbor route lanes from PhysicalPnp.WiringSingleRail

def numbersAt (e p : Order n) (i : Fin n) := numbers i.val n (e i).val (p i).val (e.symm i).val

private theorem seam (i : Fin n) : (port (rot n i) 0).val=if i.val+1<n then 7*i.val+7 else 0 := by
  have step : (rot n i).val=(i.val+1)%n := by
    simpa [WiringRectangular.stride] using WiringRectangular.stride_val n 1 i
  change 0+7*(rot n i).val=_
  rw [step,zero_add]
  by_cases h:i.val+1<n
  · rw [if_pos h,Nat.mod_eq_of_lt h];omega
  · have eq:i.val+1=n:=by omega
    rw [if_neg h,eq,Nat.mod_self,Nat.mul_zero]

private theorem roles (e p : Order n) (i : Fin n) :
    (List.finRange 7).flatMap (fun l=>
      let k:=port i l;[k.val,(rot (n*7) k).val,(copies e p k).val])=numbersAt e p i := by
  have source (j : Fin n) (l : Fin 7) : (port j l).val=l.val+7*j.val:=rfl
  have follow (l : Fin 7) (h:l≠6) :
      (rot (n*7) (port i l)).val = (rot 7 l).val + 7*i.val := by
    rw [neighbor,if_neg h,source]
  have end_ : (rot (n*7) (port i 6)).val=if i.val+1<n then 7*i.val+7 else 0 := by
    rw [neighbor,if_pos rfl]
    exact seam i
  have dest (l : Fin 7) : (copies e p (port i l)).val=(lanes l).val+7*(route e p (lanes l) i).val := by
    rw [destination,source]
  simp only [show List.finRange 7=[0,1,2,3,4,5,6] by decide,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,follow _ (by decide : (0:Fin 7)≠6),follow _ (by decide : (1:Fin 7)≠6),
    follow _ (by decide : (2:Fin 7)≠6),follow _ (by decide : (3:Fin 7)≠6),follow _ (by decide : (4:Fin 7)≠6),
    follow _ (by decide : (5:Fin 7)≠6),end_,dest,source,numbersAt,numbers]
  let k:=7*i.val
  change [0+k,1+k,3+k,1+k,2+k,0+k,2+k,3+k,1+k,3+k,4+k,6+7*(e.symm i).val,
    4+k,5+k,2+k,5+k,6+k,5+7*(p i).val,6+k,if i.val+1<n then k+7 else 0,4+7*(e i).val]=_
  simp only [k,Nat.zero_add,Nat.add_comm]

/-- The finite Cartesian enumeration is increasing in the original numeric
labels, including at the seam and for the empty ring. -/
theorem grouped (e p : Order n) :
    (List.finRange (n*7)).flatMap (fun k=>[k.val,(rot (n*7) k).val,(copies e p k).val])=
      (List.finRange n).flatMap (numbersAt e p) := by
  let g (k : Fin (n*7)) := [k.val,(rot (n*7) k).val,(copies e p k).val]
  have eq (i : Fin n) (l : Fin 7) (h:i.val*7+l.val<n*7) :
      (⟨i.val*7+l.val,h⟩ : Fin (n*7))=port i l := Fin.ext (by change i.val*7+l.val=l.val+7*i.val;omega)
  change ((List.finRange _).map g).flatten=_
  rw [←List.ofFn_eq_map,List.ofFn_mul]
  simp_rw [eq]
  simp only [List.ofFn_eq_map,List.flatten_flatten,List.map_map,Function.comp_def]
  change (List.finRange n).flatMap (fun i=>(List.finRange 7).flatMap (fun j=>g (port i j)))=_
  exact congrArg (List.flatMap · (List.finRange n)) (funext (roles e p))

theorem binary_grouped (e p : Order n) :
    RingTapePackets.Binary.convert ((List.finRange n).flatMap (fun i=>RingTape.keys (numbersAt e p i)))=
      RingTapePackets.itinerary (rot (n*7)) (copies e p) := by
  have bind (xs : List (Fin n)) : xs.flatMap (fun i=>RingTape.keys (numbersAt e p i))
      =(xs.flatMap (numbersAt e p)).flatMap (fun k=>List.replicate k true++[false]) := by
    simp only [RingTape.keys,List.flatMap_assoc]
    rfl
  rw [bind,RingTapePackets.Binary.fields,←grouped]
  simp only [List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    RingTapePackets.itinerary,RingTapePackets.packet,List.append_assoc]

end PhysicalPnp.RingTapeSchedule
