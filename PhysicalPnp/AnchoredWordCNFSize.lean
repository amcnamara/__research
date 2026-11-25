import PhysicalPnp.AnchoredWordCNFRaw

/-! Output-size controls. Two constrained endpoints and k free positions
produce exactly 2^k anchored patterns in that order. A permutation placing
the endpoints first needs just one pattern. Tautologies may make every
middle address occur in the public file without adding rules. -/
namespace PhysicalPnp.AnchoredWordCNF.Size

open Std.Sat
open AnchoredWord (Ban)

theorem all_covered (c : Clause n) : ScopeCovered n c := by
  right
  have bound : (slots c).length≤n:=by
    simp only [slots,positions,List.length_map,List.length_ofFn,span];exact (Nat.sub_le ..).trans (hi_le c)
  exact List.count_le_length.trans bound

theorem universal (π : Equiv.Perm (Fin n)) (F : CNF (Fin n)) : (compile n π F).isSome=true :=
  (compile_isSome_iff ..).mpr (fun _ _=>all_covered _)

theorem clause_width (c : Clause n) (p : Ban) (mem : p ∈ bans c) : p.pattern.length ≤ n := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
  simpa only [slots, positions, List.length_map, List.length_ofFn, span,
    pattern_length (slots c) w hw] using (Nat.sub_le (hi c) (lo c)).trans (hi_le c)

private theorem collect_width (h : ℕ) (F : CNF (Fin n)) (rs : List Ban)
    (ok : collect h F = some rs) (p : Ban) (mem : p ∈ rs) : p.pattern.length ≤ n := by
  induction F generalizing rs with
  | nil => obtain rfl := Option.some.inj ok; simp at mem
  | cons c cs ih =>
    cases a : clause h c with
    | none => simp [collect, a] at ok
    | some first =>
      cases b : collect h cs with
      | none => simp [collect, a, b] at ok
      | some rest =>
        obtain rfl : first ++ rest = rs := by simpa [collect, a, b] using ok
        rcases List.mem_append.mp mem with hf | hr
        · exact clause_width c p (clause_eq h c first a ▸ hf)
        · exact ih rest b hr

theorem compile_width (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) (rs : List Ban)
    (compiled : compile h order F = some rs) (p : Ban) (mem : p ∈ rs) : p.pattern.length ≤ n :=
  collect_width h (F.relabel order.symm) rs compiled p mem

theorem load_width (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban)
    (loaded : load h w = some ⟨n, rs⟩) (p : Ban) (mem : p ∈ rs) : p.pattern.length ≤ n := by
  cases hx : SpectralRawFormula.parse w with
  | none => simp [load, loadWith, hx] at loaded
  | some packed =>
    cases c : compile h 1 packed.formula with
    | none => simp [load, loadWith, hx, c] at loaded
    | some out =>
      have eq : (⟨packed.names.length, out⟩ : Loaded) = ⟨n, rs⟩ := by
        simpa [load, loadWith, hx, c] using loaded
      cases eq
      exact compile_width h 1 packed.formula _ c p mem

def ends (k : ℕ) : Clause (k+2) := [(0,true),(Fin.last (k+1),false)]

@[simp] theorem lo_ends (k : ℕ) : lo (ends k)=0 := by simp [lo,lower,ends]
@[simp] theorem hi_ends (k : ℕ) : hi (ends k)=k+2 := by simp [hi,ends]
@[simp] theorem span_ends (k : ℕ) : span (ends k)=k+2 := by simp [span]

theorem cells_ends (k : ℕ) :
    slots (ends k)=Cell.fixed false :: List.replicate k Cell.free ++ [Cell.fixed true] := by
  have enumeration : positions (ends k)=List.finRange (k+2) := by
    apply List.ext_getElem
    · simp [positions]
    · intro i h j;apply Fin.ext;simp only [positions,List.getElem_ofFn,List.getElem_finRange,atPos,Fin.coe_cast,lo_ends,zero_add]
  rw [slots,enumeration,List.finRange_succ (n:=k+1),List.finRange_succ_last (n:=k)]
  have not0 : (Fin.last (k+1) : Fin (k+2))≠0:=fun e=>by have z:=congrArg Fin.val e;simp at z
  have origin : cell (ends k) 0=Cell.fixed false:=by simp [cell,ends,not0,Ne.symm not0]
  have finish : cell (ends k) (Fin.last (k+1))=Cell.fixed true:=by
    simp [cell,ends,not0,Ne.symm not0]
  have mid (i : Fin k) : cell (ends k) i.castSucc.succ=Cell.free := by
    have lower : i.castSucc.succ≠0:=Fin.succ_ne_zero _
    have upper : i.castSucc.succ≠Fin.last (k+1):=by intro e;have v:=congrArg Fin.val e;change i.val+1=k+1 at v;omega
    simp [cell,ends,lower,upper,Ne.symm lower,Ne.symm upper]
  simp [origin,finish,List.map_map,Function.comp_def,mid]

theorem ends_scope (k h : ℕ) : ScopeCovered h (ends k) ↔ k≤h := by
  simp [ScopeCovered,cells_ends,List.count_cons]

theorem ends_output (k : ℕ) : (bans (ends k)).length=2^k := by
  simp [bans,expand_length,cells_ends,List.count_cons]

def pairFirst (k : ℕ) : Equiv.Perm (Fin (k+2)) := Equiv.swap (1 : Fin (k+2)) (Fin.last (k+1))

theorem moved (k : ℕ) : (ends k).relabel (pairFirst k).symm=[(0,true),(1,false)] := by
  have e : (0 : Fin (k+2))≠Fin.last (k+1):=by intro h;have v:=congrArg Fin.val h;simp at v
  have f : (0 : Fin (k+2))≠1:=by intro h;have v:=congrArg Fin.val h;change 0=1%(k+2) at v;simp at v
  simp [ends,CNF.Clause.relabel,pairFirst,Equiv.swap_apply_of_ne_of_ne f e]

theorem adjacent (k : ℕ) : ScopeCovered 0 ((ends k).relabel (pairFirst k).symm) := by
  rw [moved]
  apply interval_cover _ 0 2 (by omega)
  intro i
  have v1 : (1 : Fin (k+2)).val=1:=by
    change 1 % (k+2)=1;exact Nat.mod_eq_of_lt (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Nat.zero_le,true_and]
  constructor
  · rintro ⟨b,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact (by decide : 0<2)
    · rw [v1];decide
  · intro h
    by_cases z:i.val=0
    · exact ⟨true,.inl ⟨Fin.ext z,rfl⟩⟩
    · exact ⟨false,.inr ⟨Fin.ext (by rw [v1];omega),rfl⟩⟩

end PhysicalPnp.AnchoredWordCNF.Size
