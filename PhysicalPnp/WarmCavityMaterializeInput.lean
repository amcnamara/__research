import PhysicalPnp.WarmCavityMaterializeBinary
import PhysicalPnp.WarmCavityGraphPinnedSize

/-! Consume signed bonds and prescribed spin values as sequential input
lists. Pin queries scan their public input list and take the first value
when a site is repeated. A fully pinned bond does not enter the graph of
the addressed free-spin marginal. -/

namespace PhysicalPnp.WarmCavityMaterialize

open WarmCavityGraph (Graph Term)
open WarmIsingInfluence (Free)

structure Bond (V : Type*) where
  left : V
  right : V
  negative : Bool

/-- Random indexing is used only to name the semantic network. -/
def network (L : List (Bond V)) : SignedCut.Network V (Fin L.length) :=
  ⟨fun i => (L.get i).left,fun i => (L.get i).right,fun i => (L.get i).negative⟩

def pinSet [DecidableEq V] (P : List (V×Bool)) := (P.map Prod.fst).toFinset

def readPin [DecidableEq V] (v : V) : List (V×Bool) → Work (Option Bool)
  | [] => ⟨none,1⟩
  | p::ps =>
    if p.1=v then ⟨some p.2,5⟩ else
      let rest := readPin v ps
      ⟨rest.value,rest.ticks+5⟩

def fixed [DecidableEq V] (P : List (V×Bool)) (v : V) := (readPin v P).value.getD false

theorem read_none [DecidableEq V] (P : List (V×Bool)) (v : V) :
    (readPin v P).value=none ↔ v∉pinSet P := by
  induction P with
  | nil => simp [readPin,pinSet]
  | cons a P ih =>
    by_cases hit : a.1=v
    · simp [readPin,pinSet,hit]
    · simpa [readPin,pinSet,hit,Ne.symm hit] using ih

theorem read_ticks [DecidableEq V] (P : List (V×Bool)) (v : V) :
    (readPin v P).ticks ≤ 5*P.length+1 := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp only [readPin,List.length_cons]
    split <;> dsimp <;> omega

def row [DecidableEq V] (P : List (V×Bool)) (e : Bond V) : Work (Graph (Free (pinSet P))) :=
  let left := readPin e.left P
  let right := readPin e.right P
  let records := if hl : left.value=none then
    if hr : right.value=none then [.bond ⟨e.left,(read_none P _).mp hl⟩ ⟨e.right,(read_none P _).mp hr⟩ e.negative]
    else [.field ⟨e.left,(read_none P _).mp hl⟩ (WarmCavityGraph.edgeField e.negative (right.value.getD false))]
  else if hr : right.value=none then
    [.field ⟨e.right,(read_none P _).mp hr⟩ (WarmCavityGraph.edgeField e.negative (left.value.getD false))]
  else []
  ⟨records,left.ticks+right.ticks+12⟩

def compile [DecidableEq V] (P : List (V×Bool)) : List (Bond V) → Work (Graph (Free (pinSet P)))
  | [] => ⟨[],1⟩
  | r::rs =>
    let head := row P r
    let tail := compile P rs
    ⟨head.value++tail.value,head.ticks+tail.ticks+4⟩

private def singleton (b : Bond V) : SignedCut.Network V Unit :=
  ⟨fun _ => b.left,fun _ => b.right,fun _ => b.negative⟩

theorem row_value [DecidableEq V] (P : List (V×Bool)) (e : Bond V) :
    (row P e).value = WarmCavityGraph.emitted (singleton e) (pinSet P) (fixed P) () := by
  by_cases hl : e.left∈pinSet P <;> by_cases hr : e.right∈pinSet P <;>
    simp [row,WarmCavityGraph.emitted,singleton,read_none,hl,hr,fixed]

theorem compile_value [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) :
    (compile P L).value = WarmCavityGraph.pinnedGraph (network L) (pinSet P) (fixed P) := by
  have flatten (l : List (Bond V)) : (compile P l).value = (l.map (fun e => (row P e).value)).flatten := by
    induction l with | nil => rfl | cons r rs ih => simp only [compile,ih,List.flatten_cons,List.map_cons]
  rw [flatten,WarmCavityGraph.pinnedGraph]
  congr 1
  conv_lhs => rw [← List.ofFn_get L,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact row_value P (L.get i)

theorem compile_budget [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) :
    (compile P L).ticks ≤ 1+L.length*(10*P.length+18) := by
  induction L with
  | nil => simp [compile]
  | cons e es ih =>
    have a := read_ticks P e.left
    have b := read_ticks P e.right
    simp only [compile,row,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Metered end-to-end output for the free spin in the original list. -/
def raw [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) (v : Free (pinSet P)) (K : ℕ) :
    Work (Word (width L.length (WarmCavityMessages.levels K)) × Word (width L.length (WarmCavityMessages.levels K))) :=
  let initial := compile P L
  let run := fraction (width L.length (WarmCavityMessages.levels K)) (WarmCavityMessages.levels K) (initial.value,v)
  ⟨run.value,initial.ticks+run.ticks+4⟩

theorem raw_error [Fintype V] [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) (v : Free (pinSet P))
    (degree : ∀ u,(GibbsPatterns.neighbors (network L) u).card ≤ 4) (K : ℕ) (hk : 0 < K) :
    |interpreted (raw P L v K).value - GibbsPatterns.probability
      (WarmIsingInfluence.pinnedEnergy (network L) (pinSet P) (fixed P)) (3/4:ℚ) (fun x => x v=false)| ≤ 1/K := by
  rw [← WarmCavityGraph.pinned_zero_rat]
  simp only [raw,compile_value]
  exact fraction_error _ K hk _ (WarmCavityGraph.pinned_length ..)
    (fun i => (WarmCavityGraph.pinned_degree _ _ _ i).trans (degree i.val))
    (WarmCavityGraph.pinned_small (network L) (pinSet P) (fixed P))

theorem raw_ticks [DecidableEq V] (P : List (V×Bool)) (L : List (Bond V)) (v : Free (pinSet P))
    (degree : ∀ u,(GibbsPatterns.neighbors (network L) u).card ≤ 4) (K : ℕ) (hk : 0 < K) :
    (raw P L v K).ticks ≤ 200*(L.length+5)*(8^7*K^6) + L.length*(10*P.length+18)+9 := by
  have prep := compile_budget P L
  have h := visit_budget (binary (width L.length (WarmCavityMessages.levels K))) (WarmCavityMessages.levels K) L.length
    (WarmCavityGraph.pinnedGraph (network L) (pinSet P) (fixed P),v) (WarmCavityGraph.pinned_length ..)
    (fun i => (WarmCavityGraph.pinned_degree _ _ _ i).trans (degree i.val))
  have cap := h.trans (Nat.mul_le_mul_left _ (WarmCavityMessages.levels_polynomial K hk))
  simp only [raw,fraction,compile_value]
  omega

end PhysicalPnp.WarmCavityMaterialize
