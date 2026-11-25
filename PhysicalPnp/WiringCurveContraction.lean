import PhysicalPnp.WiringCurveBlocks
import PhysicalPnp.WiringCurveWriter

/-! Independent public permutations in each block give a raw family of
six choices per block. Their transfer is intersection of three possible
phases. The raw count scanner and its polynomial fresh-tape curve writer
apply without receiving the program as advice. -/
namespace PhysicalPnp.WiringCurve.Blocks

open Std.Sat SharingCircle
open private rotate_mod from PhysicalPnp.SharingCircle
open private count_nonzero from PhysicalPnp.WiringCurveReadout
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def live (ps : Program r) : Finset (Fin 3) := Finset.univ.filter (fun p=>∀j,p∈allowed (ps j))

private theorem two_ahead (j : Fin (r+1)) (l p : Fin 3) : phase p (straight _ (pos j l))=decide ((l.val+2)%3=p.val) := by
  have h : 3∣3*r+3:=by omega
  have one:=rotate_mod h (pos j l);have two:=rotate_mod h (rot _ (pos j l))
  change decide ((rot _ (rot _ (pos j l))).val%3=p.val)=_
  rw [two,←Nat.mod_add_mod (rot _ (pos j l)).val 3 1,one,Nat.mod_add_mod]
  change decide ((3*j.val+l.val+1+1)%3=p.val)=_
  rw [show 3*j.val+l.val+1+1=3*j.val+(l.val+2) by omega,Nat.mul_add_mod]

theorem survivors_eq (ps : Program r) : survivors (wires ps)=live ps := by
  ext p;simp only [survivors,live,allowed,Finset.mem_filter,Finset.mem_univ,true_and]
  have straight_:=phase_straight (3*r+3) (by omega) p
  constructor
  · intro h j l;have eq:=h (pos j l);have old:=straight_ (pos j l)
    rw [wire_at,two_ahead] at eq;rw [two_ahead] at old
    cases a:decide (((ps j l).val+2)%3=p.val) <;> cases b:decide ((l.val+2)%3=p.val) <;> simp_all
  · intro h i;obtain ⟨⟨j,l⟩,rfl⟩:=(addresses r).surjective i
    have old:=straight_ (pos j l)
    change (phase p (pos j l)).toNat+(phase p (rot _ (pos j l))).toNat+(phase p (wires ps (pos j l))).toNat=1
    rw [wire_at,two_ahead,h j l,←two_ahead];exact old

private noncomputable def coreEquiv (ps : Program r) : ↥(survivors (wires ps)) ≃ Core (rot _) (wires ps) := by
  let f (p : ↥(survivors (wires ps))) : Core (rot _) (wires ps) := ⟨phase p.val,(Finset.mem_filter.mp p.property).2⟩
  apply Equiv.ofBijective f;constructor
  · exact fun p q eq=>Subtype.ext (phase_injective r (congrArg Subtype.val eq))
  · intro a;obtain ⟨p,hp⟩:=exhaustive ps a
    exact ⟨⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp ▸ a.property⟩⟩,Subtype.ext hp.symm⟩

theorem models (ps : Program r) :
    Fintype.card {x : Fin ((3*r+3)*4)→Bool // (coded (rot _) (wires ps)).eval x=true}=(live ps).card * 4^(r+1) := by
  rw [coded_count,full_count,←Fintype.card_congr (coreEquiv ps),Fintype.card_coe,survivors_eq,
    show 3*r+3-(3*r+3)/3=2*(r+1) by omega,pow_mul];rfl

theorem sat_iff (ps : Program r) : HistoryCNF.BinarySAT (file ps) ↔ (live ps).Nonempty := by
  rw [file,word_iff,←survivors_eq];constructor
  · rintro ⟨a,h⟩;exact ⟨_,((coreEquiv ps).symm ⟨a,h⟩).property⟩
  · rintro ⟨p,h⟩;exact ⟨_,(Finset.mem_filter.mp h).2⟩

theorem coefficient (ps : Program r) : Scan.coefficient (file ps)=4^(r+1)*((live ps).card:ℕ) := by
  rw [file,coefficient_value,survivors_eq]

theorem exact_residue (ps : Program r) : Scan.coefficient (file ps) =
    (Fintype.card {x : Fin ((3*r+3)*4)→Bool // (coded (rot _) (wires ps)).eval x=true} : Five.Scalar) := by
  rw [coefficient,models];push_cast;ring

theorem trace_iff (ps : Program r) : Five.trace (Scan.coefficient (file ps))≠0 ↔ HistoryCNF.BinarySAT (file ps) := by
  rw [ne_eq,Five.zero_iff,coefficient,sat_iff,mul_eq_zero,or_iff_right (pow_ne_zero _ (by decide : (4:Five.Scalar)≠0))]
  exact count_nonzero _

theorem projective_iff (ps : Program r) : Nat.card (Five.curve (Scan.coefficient (file ps))).toProjective.Point≠6 ↔
    HistoryCNF.BinarySAT (file ps) := by rw [←trace_iff,Five.projective_count,Five.trace];omega

theorem native : ∃M : Machine,∀(r : ℕ) (ps : Program r),let w:=file ps
    ((M.run (M.initial w []) (w.length+1)).control=.halt true ↔ HistoryCNF.BinarySAT w) := by
  obtain ⟨M,run⟩:=Scan.native (fun c=>decide (Five.trace c≠0))
  refine ⟨M,fun r ps=>?_⟩;dsimp only;rw [run];simp [trace_iff]

/-- A fresh three-bit description of the coefficient of x in the cubic. -/
theorem writes_curve : MachineReduction.Writes (fun w=>Writer.spell ((Scan.coefficient w)^2)) := Writer.writes (fun c : Five.Scalar=>c^2)

private theorem relabel_inj (f : α→β) (ok : Function.Injective f) : Function.Injective (CNF.relabel f) := by
  apply List.map_injective_iff.mpr;apply List.map_injective_iff.mpr
  rintro ⟨u,a⟩ ⟨v,b⟩ eq;change (f u,a)=(f v,b) at eq
  exact Prod.ext (ok (congrArg Prod.fst eq)) (congrArg (fun z : β×Bool=>z.2) eq)

private theorem chunks (xs : List α) (f g : α→List β) (sizes : ∀j,(f j).length=(g j).length)
    (eq : xs.flatMap f=xs.flatMap g) : ∀j∈xs,f j=g j := by
  induction xs with
  | nil=>simp
  | cons j js ih=>
    obtain ⟨first,rest⟩:=List.append_inj (by simpa only [List.flatMap_cons] using eq) (sizes j)
    intro i hi;rcases List.mem_cons.mp hi with rfl|h;exact first;exact ih rest i h

set_option maxHeartbeats 1000000 in
theorem file_injective (r : ℕ) : Function.Injective (@file r) := by
  intro ps qs eq
  have parsed:=congrArg HistoryCNF.parse eq
  simp only [file,word,HistoryCNF.parse_serialize,Option.some.injEq] at parsed
  have same:=relabel_inj _ Fin.val_injective parsed
  have source:=relabel_inj _ finProdFinEquiv.injective same
  have rows:=chunks (List.finRange (3*r+3)) (block (rot _) (wires ps)) (block (rot _) (wires qs)) (fun _=>rfl) source
  funext j;apply Equiv.ext;intro l
  have row:=rows (pos j l) (List.mem_finRange _)
  have sourcePorts : wires ps (pos j l)=wires qs (pos j l):=congrArg (fun cs : CNF (Site (3*r+3))=>((cs[0]!)[2]!).1.1) row
  rw [wire_at,wire_at] at sourcePorts
  have shifted:=(straight _).injective sourcePorts
  exact Fin.ext (by have num:=congrArg Fin.val shifted;change 3*j.val+(ps j l).val=3*j.val+(qs j l).val at num;omega)

theorem program_count (r : ℕ) : Fintype.card (Program r)=6^(r+1) := by
  simp [Program,Order,Fintype.card_fun,Fintype.card_perm];rfl

end PhysicalPnp.WiringCurve.Blocks
