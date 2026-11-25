import PhysicalPnp.IncidenceBagColorNeutralCount

/-! A local preference removes the order-dependent degeneracy. Keep the
previous carry unless it is false and the current literal is true. The
condition sees only the two inputs and the left helper of the same cell.
For each fixed model the resulting proper row coloring is unique. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral

open Std.Sat

def prefer (before value : Bool) := !before && value

theorem chosen_cell (x y : Bool) (z u v : Palette) (binary : z≠2)
    (bonds : Fits (bitColor x) (bitColor y) z u v) (tie : (u==2)=prefer x y) :
    z=bitColor (x||y) ∧ (u,v)=helpers x y := by
  revert binary bonds tie
  unfold Fits
  cases x <;> cases y <;> fin_cases z <;> fin_cases u <;> fin_cases v <;> decide

def Preferred (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette) : Prop :=
  Proper (rowLinks c) (Sum.elim (commonColor a) h) ∧
  ∀ j : Fin c.length,(h (.inr (j,0))==2) =
    prefer (h (.inl j.castSucc)==1) (a (c.get j).1 == (c.get j).2)

theorem preferred_model (c : CNF.Clause (Fin n)) (a : Bits n) (yes : c.eval a=true) :
    Preferred c a (extendRow c a) := by
  refine ⟨extendRow_proper _ _ yes,?_⟩
  intro j
  let x:=seen c a j.val
  let y:=a (c.get j).1 == (c.get j).2
  change ((helpers x y).1==2) = prefer (bitColor x==1) y
  cases x <;> cases y <;> decide

theorem preferred_unique (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette)
    (ok : Preferred c a h) : h=extendRow c a := by
  obtain ⟨start,_,binary,cell⟩:=(row_spec c _).mp ok.1
  have node (j : Fin c.length) (x : Bool) (hx : h (.inl j.castSucc)=bitColor x) :
      h (.inl j.succ)=bitColor (x || (a (c.get j).1 == (c.get j).2)) ∧
      (h (.inr (j,0)),h (.inr (j,1)))=helpers x (a (c.get j).1 == (c.get j).2) := by
    apply chosen_cell
    · exact binary _
    · have step:=cell j
      simpa only [carry,aux,Sum.elim_inr,Sum.elim_inl,literal_color,hx] using step
    · have tie:=ok.2 j
      have get : (bitColor x==1)=x := by cases x <;> decide
      simpa only [hx,get] using tie
  have carries (j : Fin (c.length+1)) : h (.inl j)=bitColor (seen c a j.val) := by
    induction j using Fin.induction with
    | zero =>
      have first : h (.inl 0)≠1 := start
      have range : h (.inl 0)≠2 := binary 0
      have zero : ∀z : Palette,z≠1→z≠2→z=0:=by decide
      exact zero _ first range
    | succ j ih => rw [Fin.val_succ,seen_step]; exact (node j _ ih).1
  funext i
  rcases i with j|⟨j,q⟩
  · exact carries j
  · have xy:=(node j _ (carries j.castSucc)).2
    fin_cases q
    · exact congrArg Prod.fst xy
    · exact congrArg Prod.snd xy

theorem unique_iff (c : CNF.Clause (Fin n)) (a : Bits n) :
    (∃! h : Local c.length → Palette,Preferred c a h) ↔ c.eval a=true := by
  constructor
  · rintro ⟨h,ok,_⟩; exact (row_iff c a).mp ((row_named ..).mpr ⟨h,ok.1⟩)
  · intro yes
    exact ⟨_,preferred_model c a yes,fun h ok=>preferred_unique c a h ok⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral
