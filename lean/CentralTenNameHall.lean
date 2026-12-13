import Std.Tactic

/- One cube of original Hall names. Cyclically rotate its three coordinates
   so that the tag of the common lower answer is the first coordinate. -/
namespace CentralTenNameHall

inductive Tag where
  | a | b | c

structure Cube (W : Type) where
  name : Bool → Bool → Bool → W
  tag : W → Tag
  fav : Tag → Bool → W
  distinct : ∀ t, fav t false ≠ fav t true
  center : W
  highA : Bool → Bool → Prop
  highB : Bool → Bool → Prop
  highC : Bool → Bool → Prop
  /- Each low intersection keeps its name at the central restriction.
     Its fixed first coordinate would prescribe the indicated favorite. -/
  lowB : ∀ a c, ¬ highB a c → center = fav .a a
  lowC : ∀ a b, ¬ highC a b → center = fav .a a
  /- These are four of the six cyclic comparisons after the rotation. -/
  alongAB : ∀ c, ∃ b, highA b c
  alongBC : ∀ a, ∃ c, highB a c
  eqA : ∀ b c, highA b c → ∀ a a', name a b c = name a' b c
  eqB : ∀ a c, highB a c → ∀ b b', name a b c = name a b' c
  eqC : ∀ a b, highC a b → ∀ c c', name a b c = name a b c'
  /- Only the three following consequences of high-name feasibility are used. -/
  useA : ∀ a b c, highB a c → tag (name a b c) = .a → name a b c = fav .a a
  useB : ∀ a b c, highC a b → tag (name a b c) = .b → name a b c = fav .b b
  useC : ∀ a b c, highB a c → tag (name a b c) = .c → name a b c = fav .c c

variable {W : Type} (g : Cube W)

theorem fullFace : ∃ a, (∀ b, g.highC a b) ∧ (∀ c, g.highB a c) := by
  have choice : ∃ a, g.center ≠ g.fav .a a := by
    by_cases h : g.center = g.fav .a false
    · exact ⟨true, fun e => g.distinct .a (h.symm.trans e)⟩
    · exact ⟨false, h⟩
  obtain ⟨a, ha⟩ := choice
  exact ⟨a, fun b => Classical.byContradiction fun h => ha (g.lowC a b h),
    fun c => Classical.byContradiction fun h => ha (g.lowB a c h)⟩

include g in
theorem impossible : False := by
  obtain ⟨i, hc, hb⟩ := fullFace g
  let w := g.name i false false
  have same (b c : Bool) : w = g.name i b c :=
    (g.eqB i false (hb false) false b).trans (g.eqC i b (hc b) false c)
  have tagA : g.tag w = .a := by
    cases h : g.tag w with
    | a => rfl
    | b =>
      have both (b : Bool) : w = g.fav .b b :=
        (same b false).trans (g.useB i b false (hc b) (by rw [← same]; exact h))
      exact False.elim (g.distinct .b ((both false).symm.trans (both true)))
    | c =>
      have both (c : Bool) : w = g.fav .c c :=
        (same false c).trans (g.useC i false c (hb c) (by rw [← same]; exact h))
      exact False.elim (g.distinct .c ((both false).symm.trans (both true)))
  have both (a : Bool) : w = g.fav .a a := by
    obtain ⟨c, h⟩ := g.alongBC a
    obtain ⟨b, k⟩ := g.alongAB c
    have eq := (same b c).trans (g.eqA b c k i a)
    exact eq.trans (g.useA a b c h (by rw [← eq]; exact tagA))
  exact g.distinct .a ((both false).symm.trans (both true))

#print axioms fullFace
#print axioms impossible

end CentralTenNameHall
