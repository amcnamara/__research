import SafeFindChunks

namespace SafeFind.Print
open TwoIndependentStripReadings Strip

def spacing (B m : ℕ) := 1 + 6*m * quot (18*B+9+(6*m-1)) (6*m)

theorem spacing_ok (B m : ℕ) (hm : 0<m) :
    18*B+10 ≤ spacing B m ∧ spacing B m % (6*m)=1 := by
  have low := Nat.mod_lt (18*B+9+(6*m-1)) (show 0<6*m by omega)
  unfold spacing quot
  constructor
  · have := Nat.mod_add_div (18*B+9+(6*m-1)) (6*m)
    omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

def dist (v : Word) (r : Row) (i : ℕ) := distribute r.1 (enabled r i) (bit v i)
def gate (v : Word) (r : Row) (i : ℕ) :=
  visit r.1 (enabled r i) (bit v i) (prefixFlag v r i) (prefixFlag v r (i+1))
def ret (v : Word) (i : ℕ) := returnBit (bit v i)

def bandA (k : ℕ) (v : Word) (r : Row) (f : Bool) :=
  beginRow f ++ (List.range v.length).flatMap (dist v r) ++ blankN (k-(18*v.length+5))
def bandB (k : ℕ) (v : Word) (r : Row) :=
  blankN 4 ++ openTest r.1 ++ (List.range v.length).flatMap (gate v r) ++
    shut r.1 ++ lock ++ blankN (k-(18*v.length+10))
def bandC (k : ℕ) (v : Word) :=
  blankN 5 ++ (List.range v.length).flatMap (ret v) ++ blankN (k-(18*v.length+5))
def bands (k : ℕ) (v : Word) (r : Row) (f : Bool) := bandA k v r f ++ bandB k v r ++ bandC k v

variable {k : ℕ} {v : Word} {r : Row} {f : Bool}

theorem chunk_len {α : Type} (n c : ℕ) (fn : ℕ → List α)
    (h : ∀ i, (fn i).length=c) : ((List.range n).flatMap fn).length=c*n := by
  simp only [List.length_flatMap,h,List.map_const',List.length_range,List.sum_replicate]
  exact Nat.mul_comm _ _

theorem lengths (ok : 18*v.length+10 ≤ k) (r : Row) (f : Bool) :
    (bandA k v r f).length=k ∧ (bandB k v r).length=k ∧ (bandC k v).length=k := by
  have d := chunk_len v.length 18 (dist v r) (fun _ => dist_len ..)
  have g := chunk_len v.length 18 (gate v r) (fun _ => visit_len ..)
  have b := chunk_len v.length 18 (ret v) (fun _ => return_len ..)
  simp only [bandA,bandB,bandC,List.length_append,d,g,b,begin_len,in_len,out_len,lock_len,
    blankN_len]
  omega

theorem bands_len (ok : 18*v.length+10 ≤ k) (r : Row) (f : Bool) :
    (bands k v r f).length = 3*k := by
  obtain ⟨d,g,b⟩ := lengths ok r f
  simp only [bands,List.length_append,d,g,b]
  omega

theorem horizontal (go : Runs v r (prefixFlag v r)) (k : ℕ) (f : Bool) :
    Walk A A (bands k v r f) := by
  let t := fun i => ProgrammedMatchingStrip.flag r.1 (prefixFlag v r i)
  have a := walk_range (dist v r) (fun _ => A) v.length (fun _ _ => walk_dist ..)
  have b := walk_range (gate v r) t v.length (fun _ hi => realize (live_visit go hi))
  have c := walk_range (ret v) (fun _ => A) v.length (fun _ _ => walk_return _)
  dsimp only [t] at b
  rw [go.1,go.2.1] at b
  have x : Walk A A (bandA k v r f) := ((walk_start f).join a).join (walk_N _)
  have y : Walk A A (bandB k v r) :=
    (((((walk_N 4).join (walk_in _)).join b).join (walk_out _)).join walk_lock).join (walk_N _)
  have z : Walk A A (bandC k v) := ((walk_N 5).join c).join (walk_N _)
  exact (x.join y).join z

end SafeFind.Print
