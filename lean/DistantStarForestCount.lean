import RobustWire

/-! A finite incidence-forest certificate for genuine four-site marks and complete
queried stars. Rows, pivot sites and exterior names have separate vertex types. -/
namespace DistantStar
open RobustLift

inductive Node where
  | row (n : Nat) | pivot (n : Nat) | exterior (n : Nat)
  deriving DecidableEq

structure Row where
  name : Nat
  a : Nat
  b : Nat

structure Mark where
  center : Nat
  left : Row
  right : Row

structure Star where
  center : Nat
  rows : List Row

abbrev Edge := Node × Node

def Row.edges (r : Row) (p : Nat) : List Edge :=
  [(.row r.name, .pivot p), (.row r.name, .exterior r.a), (.row r.name, .exterior r.b)]

def Mark.edges (r : Mark) := r.left.edges r.center ++ r.right.edges r.center
def Mark.inside (r : Mark) : List Node := [.pivot r.center, .row r.left.name, .row r.right.name]
def Mark.sites (r : Mark) := [r.left.a, r.left.b, r.right.a, r.right.b]
def Star.edges (s : Star) := s.rows.flatMap (fun r => r.edges s.center)
def Star.nodes (s : Star) : List Node :=
  .pivot s.center :: s.rows.flatMap (fun r => [.row r.name, .exterior r.a, .exterior r.b])

def child (rank : Node → Nat) (e : Edge) :=
  if rank e.1 < rank e.2 then e.2 else e.1

/-- Order a forest from roots outward. Orient each literal incidence toward its
later endpoint. The child endpoints are distinct and a minimum-rank root is unused. -/
structure ForestOrder (edges : List Edge) (nodes : List Node) where
  rank : Node → Nat
  root : Node
  root_mem : root ∈ nodes
  minimum : rank root = 0
  distinct : (edges.map (child rank)).Nodup
  oriented : ∀ e ∈ edges, rank e.1 ≠ rank e.2
  ends : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ∈ nodes

theorem forest_budget (cert : ForestOrder edges nodes) :
    edges.length + 1 ≤ nodes.length := by
  have pos (e) (h : e ∈ edges) : 0 < cert.rank (child cert.rank e) := by
    have ne := cert.oriented e h
    unfold child
    split <;> omega
  have fresh : cert.root ∉ edges.map (child cert.rank) := by
    intro h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    have hp := pos e he
    rw [eq, cert.minimum] at hp
    omega
  let childNodes := cert.root :: edges.map (child cert.rank)
  have unique : childNodes.Nodup := List.nodup_cons.mpr ⟨fresh, cert.distinct⟩
  have covered (v) (h : v ∈ childNodes) : v ∈ nodes := by
    rcases List.mem_cons.mp h with eq | hm
    · simpa [eq] using cert.root_mem
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      unfold child
      split
      · exact (cert.ends e he).2
      · exact (cert.ends e he).1
  have bound := subset_total (fun _ => 1) childNodes nodes unique covered
  simpa [total_const, childNodes] using bound

private theorem flat_length (xs : List α) (f : α → List β) (d : Nat)
    (h : ∀ x ∈ xs, (f x).length = d) : (xs.flatMap f).length = d*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp), ih (fun a ha => h a (by simp [ha]))]
    simp [Nat.mul_add, Nat.add_comm]

private theorem count_indicators (keys : List Nat) (x : Nat) :
    total (fun a => if x = a then 1 else 0) keys = keys.count x := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    by_cases eq : x = a
    · subst a; simp [total, ih, Nat.add_comm]
    · simp [total, eq, Ne.symm eq, ih]

private theorem count_unique (keys : List Nat) (h : keys.Nodup) (x : Nat) : keys.count x ≤ 1 := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    by_cases eq : a=x
    · subst x; simp [List.count_eq_zero_of_not_mem fresh]
    · simpa [eq] using ih rest

private theorem charge_visits (keys visits : List Nat) (u : keys.Nodup) :
    total (fun a => visits.count a) keys ≤ visits.length := by
  induction visits with
  | nil => simp [total_const]
  | cons v vs ih =>
    have eq : (fun a => (v :: vs).count a) =
        (fun a => vs.count a + if v = a then 1 else 0) := by
      funext a; by_cases same : v=a <;> simp [same]
    rw [eq, total_add, count_indicators]
    have := count_unique keys u v
    simp only [List.length_cons]; omega

/-- Every nonempty residual piece with enclosed odd boundary needs at least
two touched query stars per mark plus two more. A representative hit is taken
from each touched star. The outside list contains the other exterior names. -/
theorem required_touches (piece : List Mark) (queried : List Star) (outside hit : List Nat)
    (arity : ∀ s ∈ queried, s.rows.length = 30)
    (forest : ForestOrder (piece.flatMap Mark.edges ++ queried.flatMap Star.edges)
      (piece.flatMap Mark.inside ++ queried.flatMap Star.nodes ++ outside.map Node.exterior))
    (distinct : (outside ++ hit).Nodup) (onePer : hit.length = queried.length)
    (outside_used : ∀ x ∈ outside, x ∈ piece.flatMap Mark.sites)
    (outside_even : ∀ x ∈ outside, (piece.flatMap Mark.sites).count x % 2 = 0)
    (hit_used : ∀ x ∈ hit, x ∈ piece.flatMap Mark.sites) :
    2*piece.length + 2 ≤ queried.length := by
  let visits := piece.flatMap Mark.sites
  have each (x) (hx : x ∈ outside) : 2 ≤ visits.count x := by
    have hp := List.count_pos_iff.mpr (outside_used x hx)
    have he := outside_even x hx
    change 2 ≤ (piece.flatMap Mark.sites).count x
    omega
  have inside (x) (hx : x ∈ hit) : 1 ≤ visits.count x := List.count_pos_iff.mpr (hit_used x hx)
  have lo := total_le outside (fun _ => 2) (fun x => visits.count x) each
  have hi := total_le hit (fun _ => 1) (fun x => visits.count x) inside
  rw [total_const] at lo hi
  have cover := charge_visits (outside ++ hit) visits distinct
  rw [total_append] at cover
  have len := flat_length piece Mark.sites 4 (by intros; rfl)
  have e := flat_length piece Mark.edges 6 (by intros; rfl)
  have v := flat_length piece Mark.inside 3 (by intros; rfl)
  have se := flat_length queried Star.edges 90 (by
    intro s hs; unfold Star.edges
    rw [flat_length s.rows _ 3 (by intros; rfl), arity s hs])
  have sv := flat_length queried Star.nodes 91 (by
    intro s hs; unfold Star.nodes
    rw [List.length_cons, flat_length s.rows _ 3 (by intros; rfl), arity s hs])
  have eu := forest_budget forest
  simp only [List.length_append, List.length_map, e,v,se,sv] at eu
  change visits.length = 4*piece.length at len
  omega

/-- The connected order adds a mark whose center is within four incidence edges
of an earlier center, as witnessed by their common exterior site. -/
inductive Connected (dist : Nat → Nat → Nat) : List Nat → Prop
  | single (p : Nat) : Connected dist [p]
  | attach {p : Nat} {ps : List Nat} (old : Connected dist ps)
      (link : ∃ q ∈ ps, dist p q ≤ 4) : Connected dist (p::ps)

theorem connected_diameter (d : Nat → Nat → Nat) (self : ∀ x, d x x = 0)
    (symm : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (h : Connected d ps) (ha : a ∈ ps) (hb : b ∈ ps) : d a b + 4 ≤ 4*ps.length := by
  induction h generalizing a b with
  | single p => simp_all
  | @attach p ps _ link ih =>
    obtain ⟨q,hq,short⟩ := link
    have size := ih hq hq
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    rcases List.mem_cons.mp ha with firstA | oldA
    · subst a
      rcases List.mem_cons.mp hb with firstB | oldB
      · subst b; rw [self]; omega
      · have bound := ih hq oldB; have path := tri p q b; omega
    · rcases List.mem_cons.mp hb with firstB | oldB
      · subst b; have bound := ih oldA hq; have path := tri a q p
        rw [symm q p] at path; omega
      · have bound := ih oldA oldB; omega

theorem far_touches_at_most_one (d : Nat → Nat → Nat) (self : ∀ x, d x x = 0)
    (symm : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (conn : Connected d ps) (queries : List Nat) (unique : queries.Nodup)
    (near : ∀ u ∈ queries, ∃ x ∈ ps, d u x ≤ 4)
    (far : ∀ u ∈ queries, ∀ v ∈ queries, u ≠ v → 4*ps.length+4 < d u v) :
    queries.length ≤ 1 := by
  cases queries with
  | nil => simp
  | cons u rest =>
    cases rest with
    | nil => simp
    | cons v tail =>
      have hu : u ∈ u :: v :: tail := by simp
      have hv : v ∈ u :: v :: tail := by simp
      have ne : u ≠ v := by intro eq; exact (List.nodup_cons.mp unique).1 (by simp [eq])
      obtain ⟨x, hx, ex⟩ := near u hu
      obtain ⟨y, hy, ey⟩ := near v hv
      have diam := connected_diameter d self symm tri conn hx hy
      have left := tri u x y
      have right := tri u y v
      rw [symm y v] at right
      have gap := far u hu v hv ne
      omega

/-- The registered constants suffice to test the literal joint union for girth,
and two stars touched by one connected residual cannot be far queried centers. -/
theorem registered_scale (j m t : Nat) (expanded : 9*j < 5*(60*m))
    (touched : t ≤ m) :
    j < 34*m ∧ 6*j+90*t < 400*m+110 ∧ 4*j+4 < 400*m+110 := by omega

#print axioms forest_budget
#print axioms required_touches
#print axioms connected_diameter
#print axioms far_touches_at_most_one
#print axioms registered_scale
end DistantStar
