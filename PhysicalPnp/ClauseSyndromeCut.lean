import PhysicalPnp.ClauseSyndromeCutBank
import PhysicalPnp.ClauseSyndromeCutLayout

/-! Ordered syndrome search with ternary cell choices. Each layer tests the
coordinates leaving the cut before merging histories with the same live parity. -/
namespace PhysicalPnp.ClauseSyndrome.Cut

open scoped symmDiff

set_option maxRecDepth 1024

def extend (c : Cell r) (future dead wanted : Signal r) (e : Entry r) (k : Choice) :
    Option (Entry r) :=
  let v := e.key ∆ c.read k
  if v∩dead=wanted then some ⟨v∩future,k::e.history⟩ else none

def candidates (c : Cell r) (future t : Signal r) (xs : List (Entry r)) :=
  let dead := scope c \ future
  let wanted := t∩dead
  xs.flatMap fun e => options.filterMap (extend c future dead wanted e)

theorem mem_candidates (c : Cell r) (future t : Signal r) (xs : List (Entry r)) (a : Entry r) :
    a∈candidates c future t xs ↔ ∃e∈xs, ∃k : Choice,
      (e.key ∆ c.read k)∩(scope c\future)=t∩(scope c\future) ∧
      a=⟨(e.key ∆ c.read k)∩future,k::e.history⟩ := by
  simp only [candidates,List.mem_flatMap,List.mem_filterMap,in_options,true_and]
  apply exists_congr; intro e
  apply and_congr_right; intro _
  apply exists_congr; intro k
  simp only [extend]
  split <;> simp_all [eq_comm]

def charge (b : Bank r) (n : ℕ) : Bank r := ⟨b.rows,b.work+n⟩

@[simp] theorem charge_rows (b : Bank r) (n : ℕ) : (charge b n).rows=b.rows := rfl

def advance (c : Cell r) (future t : Signal r) (xs : List (Entry r)) : Bank r :=
  charge (compact (candidates c future t xs)) (100*(r+1)^2*(xs.length+1))

theorem advance_rows (c : Cell r) (future t : Signal r) (xs : List (Entry r)) :
    (advance c future t xs).rows=(compact (candidates c future t xs)).rows := by
  unfold advance
  exact charge_rows _ _

structure Correct (pre post : List (Cell r)) (t : Signal r) (xs : List (Entry r)) : Prop where
  witness : ∀e∈xs, ∃p, reading pre e.history.reverse=some p ∧
    Agrees p t (support post) ∧ e.key=p∩support post
  represents : ∀p∈outputs pre, Agrees p t (support post) →
    ∃e∈xs, e.key=p∩support post
  distinct : (xs.map Entry.key).Nodup

theorem advance_correct (pre : List (Cell r)) (c : Cell r) (post : List (Cell r))
    (t : Signal r) (xs : List (Entry r)) (ok : Correct pre (c::post) t xs) :
    Correct (pre++[c]) post t (advance c (support post) t xs).rows := by
  rw [advance_rows]
  let S := support post
  constructor
  · intro a ha
    change a∈(compact (candidates c S t xs)).rows at ha
    have premerge := radix_mem (List.finRange r) (candidates c S t xs) ha
    obtain ⟨e,mem,k,hit,rfl⟩ := (mem_candidates c S t xs a).mp premerge
    obtain ⟨p,hp,old,key⟩ := ok.witness e mem
    rw [key] at hit ⊢
    refine ⟨p ∆ c.read k,?_,(retire p t (scope c) S _ (read_subset c k)).mpr ⟨old,hit⟩,
      next_key ..⟩
    simpa using reading_append pre [c] e.history.reverse [k] p (c.read k) hp
      (by simp [reading])
  · intro p hp good
    obtain ⟨v,hv,k,rfl⟩ := (output_snoc ..).mp hp
    obtain ⟨old,hit⟩ := (retire v t (scope c) S _ (read_subset c k)).mp good
    obtain ⟨e,he,key⟩ := ok.represents v hv old
    let dest : Entry r := ⟨(e.key ∆ c.read k)∩S,k::e.history⟩
    have present : dest∈candidates c S t xs := (mem_candidates ..).mpr
      ⟨e,he,k,by rw [key]; exact hit,rfl⟩
    obtain ⟨a,ha,eq⟩ := compact_rep _ _ present
    exact ⟨a,ha,eq.trans (by change (e.key ∆ c.read k)∩S=_; rw [key]; exact next_key ..)⟩
  · exact radix_unique (List.finRange r) (candidates c S t xs)

theorem rows_bound (pre post : List (Cell r)) (t : Signal r) (xs : List (Entry r))
    (ok : Correct pre post t xs) : xs.length≤2^(bag pre post).card := by
  let keys := (xs.map Entry.key).toFinset
  have sub : keys⊆(bag pre post).powerset := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨p,hp,_,key⟩ := ok.witness _ he
    have hsub := output_subset pre p ((reachable ..).mpr ⟨_,hp⟩)
    rw [Finset.mem_powerset,key]
    exact Finset.inter_subset_inter hsub (Finset.Subset.refl _)
  have bound := Finset.card_le_card sub
  simpa [keys,List.toFinset_card_of_nodup ok.distinct] using bound

def seed (all : List (Cell r)) (t : Signal r) : List (Entry r) :=
  if t⊆support all then [⟨∅,[]⟩] else []

theorem seed_correct (all : List (Cell r)) (t : Signal r) : Correct [] all t (seed all t) := by
  have start : Agrees ∅ t (support all) ↔ t⊆support all := by
    constructor
    · intro h i hi
      by_contra no
      simpa using ((h i no).mpr hi)
    · intro h i no
      simp only [Finset.not_mem_empty,false_iff]
      exact fun hi=>no (h hi)
  constructor
  · intro e he
    unfold seed at he
    split at he
    · rename_i yes
      have eq : e=⟨∅,[]⟩ := by simpa using he
      exact eq ▸ ⟨∅,rfl,start.mpr yes,by simp⟩
    · simp at he
  · intro p hp good
    obtain rfl : p=∅ := by simpa [outputs] using hp
    exact ⟨⟨∅,[]⟩,by simp [seed,start.mp good],by simp⟩
  · by_cases h : t⊆support all <;> simp [seed,h]

/-- Process a prefix in physical order. The suffix argument describes the cells
that remain after stopping. Histories share their reversed list tails. -/
def sweep (post : List (Cell r)) (t : Signal r) :
    List (Cell r) → List (Entry r) → Bank r
  | [], xs => ⟨xs,1⟩
  | c::cs, xs =>
    let step := advance c (support (cs++post)) t xs
    let more := sweep post t cs step.rows
    charge more (step.work+12*(r+1)^2*(cs.length+post.length+1))

theorem sweep_correct (pre todo post : List (Cell r)) (t : Signal r) (xs : List (Entry r))
    (ok : Correct pre (todo++post) t xs) :
    Correct (pre++todo) post t (sweep post t todo xs).rows := by
  induction todo generalizing pre xs with
  | nil => simpa [sweep] using ok
  | cons c cs ih =>
    rw [sweep,charge_rows]
    simpa only [List.append_assoc,List.singleton_append,List.cons_append] using
      ih (pre++[c]) _ (advance_correct pre c (cs++post) t xs ok)

def atCut (pre post : List (Cell r)) (t : Signal r) :=
  sweep post t pre (seed (pre++post) t)

theorem atCut_correct (pre post : List (Cell r)) (t : Signal r) :
    Correct pre post t (atCut pre post t).rows := by
  simpa [atCut] using sweep_correct [] pre post t _ (seed_correct (pre++post) t)

theorem layer_size (pre post : List (Cell r)) (t : Signal r) :
    (atCut pre post t).rows.length≤2^(bag pre post).card :=
  rows_bound _ _ _ _ (atCut_correct ..)

def solve (cs : List (Cell r)) (t : Signal r) : Option (List Choice) :=
  ((atCut cs [] t).rows.head?).map (fun e=>e.history.reverse)

theorem sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (yes : solve cs t=some ks) : reading cs ks=some t := by
  obtain ⟨e,head,rfl⟩ := Option.map_eq_some_iff.mp yes
  have mem := List.mem_of_mem_head? head
  obtain ⟨p,hp,agree,_⟩ := (atCut_correct cs [] t).witness e mem
  have eq : p=t := Finset.ext fun i=>agree i (by simp [support])
  exact eq ▸ hp

theorem complete (cs : List (Cell r)) (t : Signal r) :
    (solve cs t).isSome=true ↔ t∈outputs cs := by
  constructor
  · intro ok
    obtain ⟨ks,hk⟩ := Option.isSome_iff_exists.mp ok
    exact (reachable ..).mpr ⟨ks,sound cs t ks hk⟩
  · intro hit
    obtain ⟨e,mem,_⟩ := (atCut_correct cs [] t).represents t hit (fun _ _=>Iff.rfl)
    unfold solve
    cases h:(atCut cs [] t).rows with
    | nil => simp [h] at mem
    | cons a as => rfl

end PhysicalPnp.ClauseSyndrome.Cut
