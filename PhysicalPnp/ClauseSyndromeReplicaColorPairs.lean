import PhysicalPnp.ClauseSyndromeReplicaColor

/-! Modulo three, the square of a switch factor is a signed character times
the original factor. Translating each legal choice by the sum of its two
rails leaves three labeled options, and their fiber has ordinary nonnegative
integer cardinality. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.ColorPairs

open scoped BigOperators symmDiff
open ClauseWalsh (character parity)
open private field_spectrum from PhysicalPnp.ClauseSyndromeReplicaResidue

def offset : List (Cell r) → Signal r
  | [] => ∅
  | c::cs => (c.left ∆ c.right) ∆ offset cs

theorem factor_twice (c : Cell r) (x : Fin r → Bool) :
    (factor c x : ZMod 3)^2 =
      -(character (c.left ∆ c.right) x : ZMod 3) * (factor c x : ZMod 3) := by
  rw [ClauseWalsh.character_symmDiff]
  simp only [factor,ClauseWalsh.character]
  cases parity c.left x <;> cases parity c.right x <;> decide

theorem spin_twice (cs : List (Cell r)) (x : Fin r → Bool) :
    (spin cs x : ZMod 3)^2 = (-1:ZMod 3)^cs.length *
      (character (offset cs) x : ZMod 3) * (spin cs x : ZMod 3) := by
  induction cs with
  | nil => simp [spin,offset]
  | cons c cs ih =>
    change (((factor c x * spin cs x : ℤ) : ZMod 3))^2 = _
    rw [Int.cast_mul,mul_pow,factor_twice,ih]
    simp only [List.length_cons,pow_succ,offset,ClauseWalsh.character_symmDiff,Int.cast_mul]
    change _ = _ * (((factor c x * spin cs x : ℤ) : ZMod 3))
    rw [Int.cast_mul]
    ring

private theorem two_unit (r : ℕ) : (2:ZMod 3)^r ≠ 0 := pow_ne_zero r (by decide)

/-- All targets of a two-copy experiment are translated single-copy target
counts with one common sign in the field of three elements. -/
theorem double_shift (cs : List (Cell r)) (t : Signal r) :
    (count (copies cs 2) t : ZMod 3) = (-1:ZMod 3)^cs.length * (count cs (offset cs ∆ t) : ZMod 3) := by
  apply mul_left_cancel₀ (two_unit r)
  calc
    _ = ∑ x : Fin r → Bool, (character t x : ZMod 3)*(spin (copies cs 2) x : ZMod 3) :=
      field_spectrum 3 _ _
    _ = (-1:ZMod 3)^cs.length *
        ∑ x : Fin r → Bool, (character (offset cs ∆ t) x : ZMod 3)*(spin cs x : ZMod 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [copies_spin,Int.cast_pow,spin_twice,ClauseWalsh.character_symmDiff,Int.cast_mul]
      ring
    _ = _ := by rw [←field_spectrum]; ring

private theorem odd_power (z : ZMod 3) (k : ℕ) (odd : Odd k) : z^k = z := by
  obtain ⟨j,rfl⟩ := odd
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,pow_add,ih]
    simpa only [pow_succ' z 2] using (ZMod.pow_card z)

theorem odd_copy (cs : List (Cell r)) (t : Signal r) (k : ℕ) (odd : Odd k) :
    (count (copies cs k) t : ZMod 3) = (count cs t : ZMod 3) := by
  apply mul_left_cancel₀ (two_unit r)
  rw [field_spectrum,field_spectrum]
  apply Finset.sum_congr rfl
  intro x _
  rw [copies_spin,Int.cast_pow,odd_power _ k odd]

/-- Every positive even level gives the same translated fiber as two copies. -/
theorem even_copy (cs : List (Cell r)) (t : Signal r) (k : ℕ) (even : Even k) (pos : 0 < k) :
    (count (copies cs k) t : ZMod 3) = (-1:ZMod 3)^cs.length * (count cs (offset cs ∆ t) : ZMod 3) := by
  rw [← double_shift]
  apply mul_left_cancel₀ (two_unit r)
  rw [field_spectrum,field_spectrum]
  apply Finset.sum_congr rfl
  intro x _
  have previous : Odd (k-1) := by
    obtain ⟨j,eq⟩ := even
    exact ⟨j-1,by omega⟩
  rw [copies_spin,copies_spin,Int.cast_pow,Int.cast_pow]
  conv_lhs => rw [show k = (k-1)+1 by omega,pow_succ,odd_power _ _ previous]
  rw [pow_two]

/-- The three choices are distinct incidence labels even when their resulting
syndromes coincide. For a path on a,b,c they pick (a,c), (b,c), (a,b). -/
def selected (c : Cell r) : Choice → Signal r
  | .off => c.left ∆ c.right
  | .left => c.right
  | .right => c.left

theorem selected_eq (c : Cell r) (k : Choice) :
    selected c k = (c.left ∆ c.right) ∆ c.read k := by
  cases k <;> simp [selected,Cell.read,symmDiff_assoc,symmDiff_left_comm]

/-- XOR the two selected incidences from each position and reject a tape of
the wrong length. -/
def pairRead : List (Cell r) → List Choice → Option (Signal r)
  | [],[] => some ∅
  | c::cs,k::ks => (pairRead cs ks).map (fun s => selected c k ∆ s)
  | _,_ => none

theorem translated_read (cs : List (Cell r)) (ks : List Choice) :
    pairRead cs ks = (reading cs ks).map (fun s => offset cs ∆ s) := by
  induction cs generalizing ks with
  | nil => cases ks <;> simp [pairRead,reading,offset]
  | cons c cs ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [pairRead,reading,ih,selected_eq,offset]
      cases reading cs ks <;> simp [symmDiff_assoc,symmDiff_left_comm]

theorem pair_read_iff (cs : List (Cell r)) (ks : List Choice) (t : Signal r) :
    pairRead cs ks = some t ↔ reading cs ks = some (offset cs ∆ t) := by
  rw [translated_read]
  constructor
  · intro h
    obtain ⟨a,hit,eq⟩ := Option.map_eq_some_iff.mp h
    have back := congrArg (fun s => offset cs ∆ s) eq
    simpa using hit.trans (congrArg some (show a=offset cs ∆ t by simpa using back))
  · intro hit
    simp [hit]

/-- Number of settings, counting multiple choices with the same parity
separately. A zero target requires even incidence at every junction. -/
def pairCount (cs : List (Cell r)) (t : Signal r) := count cs (offset cs ∆ t)

theorem pair_card (cs : List (Cell r)) (t : Signal r) :
    Nat.card {ks : List Choice // pairRead cs ks=some t} = pairCount cs t :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun ks => pair_read_iff cs ks t))).trans (card cs _)


abbrev Triple (r : ℕ) := Fin r × Fin r × Fin r

def ports (e : Triple r) : Choice → Fin r × Fin r
  | .off => (e.1,e.2.2)
  | .left => (e.2.1,e.2.2)
  | .right => (e.1,e.2.1)

theorem path_ports (e : Triple r) (k : Choice) :
    selected (Color.path e) k = ClauseTwoTerminal.edge (ports e k).1 (ports e k).2 := by
  cases k <;> simp [ports,selected,Color.path,ClauseTwoTerminal.edge,symmDiff_assoc]

/-- Each selected pair contributes two entries, even when both name the same junction. -/
def incidences : List (Triple r) → List Choice → List (Fin r)
  | e::es,k::ks => (ports e k).1 :: (ports e k).2 :: incidences es ks
  | _,_ => []

private def boundary : List (Fin r) → Signal r
  | [] => ∅
  | v::vs => {v} ∆ boundary vs

private theorem boundary_odd (vs : List (Fin r)) (v : Fin r) :
    v ∈ boundary vs ↔ Odd (vs.count v) := by
  induction vs with
  | nil => simp [boundary]
  | cons a vs ih =>
    by_cases same : v = a
    · subst a; simp [boundary,Finset.mem_symmDiff,ih,Nat.odd_add_one]
    · simp [boundary,Finset.mem_symmDiff,ih,same,Ne.symm same,List.count_cons]

private theorem boundary_zero (vs : List (Fin r)) :
    boundary vs = ∅ ↔ ∀ v, Even (vs.count v) := by
  rw [Finset.eq_empty_iff_forall_not_mem]
  simp only [boundary_odd,Nat.not_odd_iff_even]

theorem pair_incidence (es : List (Triple r)) (ks : List Choice) :
    pairRead (Color.triples es) ks =
      if ks.length = es.length then some (boundary (incidences es ks)) else none := by
  induction es generalizing ks with
  | nil => cases ks <;> simp [pairRead,Color.triples,incidences,boundary]
  | cons e es ih =>
    cases ks with
    | nil => simp [pairRead,Color.triples]
    | cons k ks =>
      change (pairRead (Color.triples es) ks).map (fun s=>selected (Color.path e) k ∆ s) = _
      rw [ih,path_ports]
      by_cases same : ks.length=es.length <;>
        simp [same,incidences,boundary,ClauseTwoTerminal.edge,symmDiff_assoc]

abbrev EvenChoices (es : List (Triple r)) :=
  {ks : List Choice // ks.length = es.length ∧ ∀ v, Even ((incidences es ks).count v)}

theorem even_iff (es : List (Triple r)) (ks : List Choice) :
    pairRead (Color.triples es) ks = some ∅ ↔
      ks.length = es.length ∧ ∀ v, Even ((incidences es ks).count v) := by
  rw [pair_incidence]
  by_cases same : ks.length=es.length <;> simp [same,boundary_zero]

theorem even_card (es : List (Triple r)) :
    Nat.card (EvenChoices es) = pairCount (Color.triples es) ∅ :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun ks => (even_iff es ks).symm))).trans (pair_card ..)

/-- The exact local NAE indicator in characteristic three. The three terms
refer to the three pairs of positions, including coincident addresses. -/
theorem local_expansion (e : Triple r) (x : Fin r → Bool) :
    (if Color.mixed e x then (1:ZMod 3) else 0) =
      -((character (ClauseTwoTerminal.edge e.1 e.2.1) x : ZMod 3) +
        (character (ClauseTwoTerminal.edge e.2.1 e.2.2) x : ZMod 3) +
        (character (ClauseTwoTerminal.edge e.1 e.2.2) x : ZMod 3)) := by
  simp only [Color.mixed,ClauseTwoTerminal.edge,ClauseWalsh.character,
    ClauseWalsh.parity_symmDiff,ClauseWalsh.parity_singleton]
  let sig (a b : Bool) : ZMod 3 := ((if a.xor b then (-1:ℤ) else 1 : ℤ) : ZMod 3)
  have table (a b c : Bool) : (if (a != b) || (b != c) then (1:ZMod 3) else 0) =
      -(sig a b + sig b c + sig a c) := by
    cases a <;> cases b <;> cases c <;> decide
  exact table (x e.1) (x e.2.1) (x e.2.2)

/-- At arbitrary target the color-character sum is a single signed multiple
of an ordinary, nonnegative count. The labels themselves have unit weight. -/
theorem signed_count (es : List (Triple r)) (t : Signal r) :
    (∑ x ∈ Color.properColors es, (character t x : ZMod 3)) =
      (-1:ZMod 3)^es.length * 2^r * (pairCount (Color.triples es) t : ZMod 3) := by
  have same : Color.cuts (Color.triples es) = Color.properColors es := by
    simp [Color.cuts,Color.triples,Color.properColors,List.all_map,Function.comp_def,Color.path_crosses]
  rw [←same,←Color.two_copy,double_shift,pairCount]
  simp only [Color.triples,List.length_map]
  ring

theorem proper_count (es : List (Triple r)) :
    ((Color.properColors es).card : ZMod 3) =
      (-1:ZMod 3)^es.length * 2^r * (Nat.card (EvenChoices es) : ZMod 3) := by
  rw [even_card]
  simpa using signed_count es ∅

/-- A star with one central vertex and three labeled leaves. An occupied
external leg deletes its leaf from the internal matching. A subset of the
three spokes matches the center exactly once and every undeleted leaf once. -/
def starMatchings (occupied : Finset (Fin 3)) : Finset (Finset (Fin 3)) :=
  Finset.univ.filter fun spokes => spokes.card = 1 ∧ ∀ i, (i ∈ spokes ↔ i ∉ occupied)

theorem star_count (occupied : Finset (Fin 3)) :
    (starMatchings occupied).card = if occupied.card = 2 then 1 else 0 := by
  revert occupied
  decide +kernel

theorem star_pairs (occupied : Finset (Fin 3)) :
    (starMatchings occupied).card = 1 ↔
      occupied = {0,2} ∨ occupied = {1,2} ∨ occupied = {0,1} := by
  revert occupied
  decide +kernel

/-- Three distinct pair labels can all contribute even parity at the same
physical junction. With only two addresses equal there is one such label. -/
theorem repeated_addresses :
    let self : List (Triple 1) := [(0,0,0)]
    let twice : List (Triple 2) := [(0,0,1)]
    (Color.properColors self).card = 0 ∧ pairCount (Color.triples self) ∅ = 3 ∧
      (Color.properColors twice).card = 2 ∧ pairCount (Color.triples twice) ∅ = 1 := by
  decide +kernel

end PhysicalPnp.ClauseSyndrome.Replica.ColorPairs
