import PhysicalPnp.ClauseSyndromeBlock

/-! A block reader on arbitrary inputs. Once a suffix covers its entire affine
span, every compatible choice can be completed there. Otherwise the reader
tries the legal rows of the next block, preserving completeness. -/
namespace PhysicalPnp.ClauseSyndrome

open scoped symmDiff

theorem reading_append (cs ds : List (Cell r)) (ks ls : List Choice) (a b : Signal r)
    (left : reading cs ks=some a) (right : reading ds ls=some b) :
    reading (cs++ds) (ks++ls)=some (a ∆ b) := by
  induction cs generalizing ks a with
  | nil=>
    cases ks with
    | nil=>have eq : ∅=a := Option.some.inj left; subst a; simpa using right
    | cons k ks=>simp [reading] at left
  | cons c cs ih=>
    cases ks with
    | nil=>simp [reading] at left
    | cons k ks=>
      obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp left
      simp [reading,ih _ _ ok,symmDiff_assoc]

theorem outputs_split (cs ds : List (Cell r)) (s : Signal r) :
    s∈outputs (cs++ds) ↔ ∃a∈outputs cs,a ∆ s∈outputs ds := by
  induction cs generalizing s with
  | nil=>simp [outputs]
  | cons c cs ih=>
    rw [List.cons_append,mem_cons]
    constructor
    · rintro ⟨k,ok⟩
      obtain ⟨a,ha,rest⟩ := (ih _).mp ok
      exact ⟨c.read k ∆ a,(mem_cons ..).mpr ⟨k,by simpa⟩,by
        simpa only [symmDiff_assoc,symmDiff_left_comm (c.read k) a] using rest⟩
    · rintro ⟨a,ha,rest⟩
      obtain ⟨k,tail⟩ := (mem_cons ..).mp ha
      refine ⟨k,(ih _).mpr ⟨c.read k ∆ a,tail,?_⟩⟩
      simpa only [symmDiff_assoc,symmDiff_left_comm a (c.read k),symmDiff_symmDiff_cancel_left] using rest

def certified : List (List (Cell r)) → Bool
  | []=>true
  | g::gs=>certified gs && promotes (columns gs.flatten) g

theorem certified_span (gs : List (List (Cell r))) (ok : certified gs=true) :
    outputs gs.flatten=span (columns gs.flatten) := by
  apply Finset.Subset.antisymm (outputs_span _)
  induction gs with
  | nil=>exact fun _ h=>h
  | cons g gs ih=>
    obtain ⟨tail,block⟩ := Bool.and_eq_true_iff.mp ok
    intro t ht
    have linear : t∈span (columns g++columns gs.flatten) := by simpa [columns] using ht
    obtain ⟨a,good,rest⟩ := (lookup_iff ..).mp (absorbs _ g block t linear)
    exact (outputs_split ..).mpr ⟨a,good,ih tail rest⟩

structure Reader (r : ℕ) where
  cols : List (Signal r)
  saturated : Bool
  run : Signal r → Option (List Choice)

private def extendRow (tail : Reader r) (t : Signal r) (p : Signal r × List Choice) :=
  (tail.run (p.1 ∆ t)).map (fun rest=>p.2++rest)

def build : List (List (Cell r)) → Reader r
  | []=>⟨[],true,fun t=>if t=∅ then some [] else none⟩
  | g::gs=>
    let tail := build gs
    let rows := menu g
    ⟨columns g++tail.cols,tail.saturated && (relaxed (columns g)).all (fun t=>(lookup tail.cols rows t).isSome),
      fun t=>if tail.saturated then (lookup tail.cols rows t).bind (extendRow tail t)
             else rows.findSome? (extendRow tail t)⟩

theorem build_data (gs : List (List (Cell r))) :
    (build gs).cols=columns gs.flatten ∧ (build gs).saturated=certified gs := by
  induction gs with
  | nil=>exact ⟨rfl,rfl⟩
  | cons g gs ih=>simp [build,ih.1,ih.2,certified,promotes,columns]

private theorem first_some {A B : Type*} (xs : List A) (f : A → Option B) (v : B)
    (hit : xs.findSome? f=some v) : ∃x∈xs,f x=some v := by
  induction xs with
  | nil=>simp at hit
  | cons x xs ih=>
    cases h : f x with
    | none=>
      obtain ⟨z,m,e⟩:=ih (by simpa [List.findSome?,h] using hit)
      exact ⟨z,List.mem_cons_of_mem _ m,e⟩
    | some y=>exact ⟨x,List.mem_cons_self,by simpa [List.findSome?,h] using hit⟩

private theorem some_iff {A B : Type*} (xs : List A) (f : A → Option B) :
    (xs.findSome? f).isSome=true ↔ ∃x∈xs,(f x).isSome=true := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>cases h : f x <;> simp [List.findSome?,h,ih]

theorem sound (gs : List (List (Cell r))) (t : Signal r) (ks : List Choice)
    (found : (build gs).run t=some ks) : reading gs.flatten ks=some t := by
  induction gs generalizing t ks with
  | nil=>
    by_cases h : t=∅ <;> simp [build,h] at found
    subst ks; simp [reading,h]
  | cons g gs ih=>
    let tail := build gs
    have selected : ∃p∈menu g,extendRow tail t p=some ks := by
      change (if tail.saturated then (lookup tail.cols (menu g) t).bind (extendRow tail t)
        else (menu g).findSome? (extendRow tail t))=some ks at found
      split at found
      · obtain ⟨p,m,e⟩ := Option.bind_eq_some_iff.mp found
        exact ⟨p,List.mem_of_find?_eq_some m,e⟩
      · exact first_some _ _ _ found
    obtain ⟨⟨a,front⟩,m,e⟩ := selected
    obtain ⟨back,sol,rfl⟩ := Option.map_eq_some_iff.mp e
    simpa using reading_append g gs.flatten front back a (a ∆ t) ((menu_iff ..).mp m) (ih _ _ sol)

theorem complete (gs : List (List (Cell r))) (t : Signal r) :
    ((build gs).run t).isSome=true ↔ t∈outputs gs.flatten := by
  refine ⟨fun h=>?_,fun h=>?_⟩
  · obtain ⟨ks,ok⟩:=Option.isSome_iff_exists.mp h
    exact (reachable ..).mpr ⟨ks,sound gs t ks ok⟩
  · induction gs generalizing t with
    | nil=>simpa [build,outputs] using h
    | cons g gs ih=>
      obtain ⟨a,possible,rest⟩ := (outputs_split g gs.flatten t).mp h
      let tail := build gs
      change ((if tail.saturated then (lookup tail.cols (menu g) t).bind (extendRow tail t)
        else (menu g).findSome? (extendRow tail t)) : Option (List Choice)).isSome=true
      by_cases free : tail.saturated=true
      · rw [if_pos free]
        have eq := certified_span gs ((build_data gs).2 ▸ free)
        have cols : tail.cols=columns gs.flatten := (build_data gs).1
        have someRow : (lookup tail.cols (menu g) t).isSome=true := by
          rw [cols,lookup_iff]; exact ⟨a,possible,eq ▸ rest⟩
        obtain ⟨p,hp⟩:=Option.isSome_iff_exists.mp someRow
        have agrees := (lookup_sound _ _ _ _ hp).2
        rw [cols,←eq] at agrees
        simpa [hp,extendRow,tail] using ih _ agrees
      · rw [if_neg free,some_iff]
        obtain ⟨front,ok⟩ := (reachable ..).mp possible
        exact ⟨(a,front),(menu_iff ..).mpr ok,by simpa [extendRow,tail] using ih _ rest⟩

end PhysicalPnp.ClauseSyndrome
