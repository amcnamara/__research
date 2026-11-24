import PhysicalPnp.ClauseSyndromeReader
import Mathlib.Data.Finset.SymmDiff

/-! Three physical pairs can present four independent parity bits. No pair or
two-pair subblock of this tile saturates its own span. Independent tiles can be
placed on arbitrarily many lanes and decoded by the same certified reader. -/
namespace PhysicalPnp.ClauseSyndrome.Tile

open scoped symmDiff

def cells : List (Cell 4) :=
  [⟨{0},{1}⟩,⟨{2},{3}⟩,⟨{0,2},{1,3}⟩]

theorem all_four : outputs cells=Finset.univ := by decide +kernel

theorem proper : ∀g∈cells.sublists, 0<g.length → g.length<3 → ¬span (columns g)⊆outputs g := by
  decide +kernel

/-- Restricting each of three pairs to zero or one fixed local signal gives
at most eight readings even if its two possible signals are chosen freely. -/
theorem binary_capacity (xs : List (Signal r)) : (span xs).card≤2^xs.length := by
  induction xs with
  | nil=>simp [span]
  | cons a xs ih=>
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add ih (Finset.card_image_le.trans ih)).trans_eq
      (by simp [pow_succ,Nat.mul_two]))

theorem three_binary (a b c : Signal 4) : span [a,b,c]≠Finset.univ := by
  intro eq
  have bound := binary_capacity [a,b,c]
  rw [eq,Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at bound
  change 16 ≤ 2^3 at bound
  omega

def liftCell (f : Signal r → Signal d) (c : Cell r) : Cell d := ⟨f c.left,f c.right⟩

theorem lifted_columns (f : Signal r → Signal d) (g : List (Cell r)) :
    columns (g.map (liftCell f))=(columns g).map f := by
  induction g with
  | nil=>rfl
  | cons c g ih=>change _::_::columns (g.map (liftCell f)) = _::_::(columns g).map f; rw [ih]; rfl

theorem lifted_outputs (f : Signal r → Signal d) (zero : f ∅=∅)
    (add : ∀a b,f (a ∆ b)=f a ∆ f b) (g : List (Cell r)) :
    outputs (g.map (liftCell f))=(outputs g).image f := by
  induction g with
  | nil=>simp [outputs,zero]
  | cons c g ih=>simp [outputs,ih,liftCell,Finset.image_union,Finset.image_image,Function.comp_def,add]

theorem lifted_full (f : Signal 4 → Signal d) (zero : f ∅=∅) (add : ∀a b,f (a ∆ b)=f a ∆ f b)
    (prev : List (Signal d)) : promotes prev (cells.map (liftCell f))=true := by
  rw [promotes_iff,lifted_columns,map_span _ zero add,lifted_outputs _ zero add,all_four]
  intro s hs
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hs
  exact ⟨f a,Finset.mem_image_of_mem _ (Finset.mem_univ _),by simpa only [symmDiff_self] using zero_span prev⟩

def lane (i : Fin m) (j : Fin 4) : Fin (m*4) := finProdFinEquiv (i,j)

theorem lane_injective (i : Fin m) : Function.Injective (lane i) :=
  fun _ _ h=>(Prod.mk.inj (finProdFinEquiv.injective h)).2

def send (i : Fin m) (s : Signal 4) : Signal (m*4) := s.image (lane i)

theorem send_add (i : Fin m) (x y : Signal 4) : send i (x ∆ y)=send i x ∆ send i y :=
  Finset.image_symmDiff _ _ (lane_injective i)

def bank (m : ℕ) := (List.finRange m).map (fun i=>cells.map (liftCell (send i)))

theorem ready (is : List (Fin m)) :
    certified (is.map (fun i=>cells.map (liftCell (send i))))=true := by
  induction is with
  | nil=>rfl
  | cons i is ih=>simp [certified,ih,lifted_full (send i) (by simp [send]) (send_add i)]

theorem echos (i : Fin m) (j : Fin 4) :
    ({lane i j} : Signal (m*4)) ∈ span (columns (cells.map (liftCell (send i)))) := by
  have src : ({j} : Signal 4)∈outputs cells := all_four ▸ Finset.mem_univ _
  apply outputs_span _
  rw [lifted_outputs _ (by simp [send]) (send_add i)]
  simpa [send] using Finset.mem_image_of_mem (send i) src

theorem lane_in_bank (i : Fin m) (j : Fin 4) :
    ({lane i j} : Signal (m*4)) ∈ span (columns (bank m).flatten) := by
  have atom : ({j} : Signal 4)∈columns cells := by revert j; decide +kernel
  have member : ({lane i j} : Signal (m*4))∈columns (cells.map (liftCell (send i))) := by
    rw [lifted_columns]; simpa [send] using List.mem_map_of_mem (f:=send i) atom
  apply generator
  obtain ⟨c,inTile,hc⟩ := List.mem_flatMap.mp member
  change _ ∈ List.flatMap _ _
  exact List.mem_flatMap.mpr ⟨c,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,inTile⟩,hc⟩

theorem all_signals (m : ℕ) (t : Signal (m*4)) : t∈outputs (bank m).flatten := by
  have good : certified (bank m)=true := ready (List.finRange m)
  rw [certified_span (bank m) good]
  induction t using Finset.induction_on with
  | empty=>exact zero_span _
  | @insert j t fresh ih=>
    obtain ⟨⟨i,k⟩,rfl⟩:=finProdFinEquiv.surjective j
    have add := span_add _ _ _ (lane_in_bank i k) ih
    have eq : ({lane i k} : Signal (m*4)) ∆ t=insert (lane i k) t := by
      ext a
      by_cases h : a=lane i k
      · subst a; simpa [Finset.mem_symmDiff,lane] using (show finProdFinEquiv (i,k)∉t from fresh)
      · simp [Finset.mem_symmDiff,h]
    rwa [eq] at add

theorem written (m : ℕ) (t : Signal (m*4)) :
    ∃ ks,(build (bank m)).run t=some ks ∧ reading (bank m).flatten ks=some t := by
  obtain ⟨ks,ok⟩:=Option.isSome_iff_exists.mp ((complete _ t).mpr (all_signals m t))
  exact ⟨ks,ok,sound _ _ _ ok⟩

end PhysicalPnp.ClauseSyndrome.Tile
