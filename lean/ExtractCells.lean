import ExtractForecast

/-! A finite-list implementation of an invocation. Fill all the ports and
run one finite-control transition for each supplied coin. Outside the
materialized box all inputs read zero, including on a dead history. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false


namespace Loop.Binary
open Source Schedule Machine

def collect {A : Type} (n : ℕ) (f : ℕ → A) : List A :=
  List.ofFn fun i : Fin n => f i.val

theorem lookup {A : Type} {n : ℕ} (f : ℕ → A) (i : ℕ) (z : A) :
    (collect n f).getD i z = if i<n then f i else z := by
  simp only [collect,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> rfl

abbrev Box := List (List (List (List Bit)))

def fill (a : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Box :=
  collect 15 fun d => collect a fun i => collect a fun j =>
    collect a fun k => (f d i j k : Bit)

def fetch (b : Box) : Bus := fun d i j k =>
  (((b.getD d.val []).getD i []).getD j []).getD k 0

theorem bounded_read (a : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    fetch (fill a f) = restrict a (fun d i j k => (f d.val i j k : Bit)) := by
  funext d i j k
  by_cases hi : i<a
  · by_cases hj : j<a
    · simp only [fetch,fill,lookup,Machine.restrict,d.isLt,hi,hj,if_true,if_false]; simp
    · simp only [fetch,fill,lookup,Machine.restrict,d.isLt,hi,hj,if_true,if_false]; simp
  · simp only [fetch,fill,lookup,Machine.restrict,d.isLt,hi,if_true,if_false]; simp

def play (C : Code) (b : Box) (tape : List Bit) (fallback : Bit) : ℕ :=
  let last := tape.foldl (C.advance (fetch b)) C.start
  ((C.halt last.state).getD fallback).val

theorem playback (C : Code) (b : Box) (s : Stream) (t : ℕ) :
    (collect t s).foldl (C.advance (fetch b)) C.start =
      C.exec (fetch b) s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold collect at ih ⊢
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
    exact congrArg (fun a => C.advance (fetch b) a (s t)) ih

def send (C : Code) (a t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (g : ℕ → ℕ) (z : ℕ) : ℕ :=
  play C (fill a f) (collect t fun i => (g i : Bit)) z

theorem send_eq (C : Code) (a t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (g : ℕ → ℕ) (z : ℕ) : send C a t f g z = invokeAt C a t f g z := by
  unfold send play invokeAt
  rw [playback,bounded_read]
  have he := C.prefix_eq (restrict a (fun d i j k => (f d.val i j k : Bit)))
    (fun i => (g i : Bit)) (Layout.extend (fun i : Fin t => (g i.val : Bit))) t
    (by intro i hi; simp [Layout.extend,hi])
  simp only [Code.out,he]

#print axioms send_eq

end Loop.Binary
end PublicExtraction
