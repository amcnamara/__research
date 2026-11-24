import PhysicalPnp.ShellMeasuredSizingStep

/-! Compile a fixed list of cursor increments. Scripts run sequentially with
disjoint private loop registers and share a single, read-only source position.
The compiled continuation retains the complete original raw/scratch view. -/
namespace PhysicalPnp.ShellCursor.Measured.Code
open ClockProgram (Script)
open private projectView body_store within from PhysicalPnp.ShellCursorSizing

structure Item (R : Type) where
  target : R
  depth : ℕ
  script : Script (Fin depth)

def Cursor : List (Item R) → Type
  | [] => Unit ⊕ R
  | i::rest => Fin i.depth ⊕ Cursor rest

def State (Q : Type) : List (Item R) → Type
  | [] => Q
  | i::rest => Sizing.Mode (Fin i.depth) i.script.Node (State Q rest)

instance cursorFinite [Fintype R] : (cs : List (Item R)) → Fintype (Cursor cs)
  | [] => inferInstanceAs (Fintype (Unit ⊕ R))
  | _::rest => @instFintypeSum _ _ inferInstance (cursorFinite rest)

instance cursorDec [DecidableEq R] : (cs : List (Item R)) → DecidableEq (Cursor cs)
  | [] => inferInstanceAs (DecidableEq (Unit ⊕ R))
  | i::rest => letI := cursorDec rest; inferInstanceAs (DecidableEq (Fin i.depth ⊕ Cursor rest))

instance stateFinite [Fintype Q] : (cs : List (Item R)) → Fintype (State Q cs)
  | [] => inferInstanceAs (Fintype Q)
  | i::rest => letI := stateFinite (Q:=Q) rest
               inferInstanceAs (Fintype (Sizing.Mode (Fin i.depth) i.script.Node (State Q rest)))

def source : (cs : List (Item R)) → Cursor cs
  | [] => .inl ()
  | _::rest => .inr (source rest)

def app : (cs : List (Item R)) → R → Cursor cs
  | [],r => .inr r
  | _::rest,r => .inr (app rest r)

def bank : (cs : List (Item R)) → ℕ → Bank R A → Bank (Cursor cs) A
  | [],m,b => Sizing.pack (fun _ : Unit=>m) b
  | _::rest,m,b => Sizing.pack (fun _=>0) (bank rest m b)

def body : (cs : List (Item R)) → Q → State Q cs
  | [],q => q
  | _::rest,q => .body (body rest q)

def resume (cs : List (Item R)) : Q⊕Bool → State Q cs ⊕ Bool := Sum.map (body cs) id

def program : (cs : List (Item R)) → Program R A Q → Program (Cursor cs) A (State Q cs)
  | [],P => ⟨P.start,P.blank,fun q=>.inr (P.select q),fun q v=>P.act q (projectView v)⟩
  | i::rest,P => oneProgram i.script.code i.script.start (source rest) (app rest i.target) (program rest P)

/-- The specification order follows Sizing.withSizes, which applies the
rightmost request first. -/
noncomputable def requests (cs : List (Item R)) : List (R × Polynomial ℕ) :=
  (cs.map (fun i=>(i.target,i.script.output))).reverse

noncomputable def cost : List (Item R) → Polynomial ℕ
  | [] => 0
  | i::rest => i.script.ticks*(Polynomial.X+2) + cost rest

@[simp] theorem source_pos (cs : List (Item R)) (m : ℕ) (b : Bank R A) :
    (bank cs m b).pos (source cs)=m := by
  induction cs with
  | nil=>rfl
  | cons i rest ih=>exact ih

@[simp] theorem app_pos (cs : List (Item R)) (m : ℕ) (b : Bank R A) (r : R) :
    (bank cs m b).pos (app cs r)=b.pos r := by
  induction cs with
  | nil=>rfl
  | cons i rest ih=>exact ih

@[simp] theorem bank_mem (cs : List (Item R)) (m : ℕ) (b : Bank R A) :
    (bank cs m b).mem=b.mem := by
  induction cs with
  | nil=>rfl
  | cons i rest ih=>exact ih

theorem separate (cs : List (Item R)) (r : R) : source cs≠app cs r := by
  induction cs with
  | nil=>intro h; cases h
  | cons i rest ih=>exact fun h=>ih (Sum.inr.inj h)

theorem app_injective (cs : List (Item R)) : Function.Injective (app cs) := by
  induction cs with
  | nil=>exact Sum.inr_injective
  | cons i rest ih=>exact fun _ _ h=>ih (Sum.inr.inj h)

theorem blank (cs : List (Item R)) (P : Program R A Q) : (program cs P).blank=P.blank := by
  induction cs with
  | nil=>rfl
  | cons i rest ih=>exact ih

private theorem pack_update [DecidableEq I] [DecidableEq R] (ls : I→ℕ) (b : Bank R A) (r : R) (v : ℕ) :
    {Sizing.pack ls b with pos:=Function.update (Sizing.pack ls b).pos (.inr r) v} =
      Sizing.pack ls {b with pos:=Function.update b.pos r v} := by
  apply congrArg (fun ps=>(⟨ps,b.mem⟩ : Bank (I⊕R) A))
  funext j; cases j <;> simp [Function.update_apply]

theorem bank_update [DecidableEq R] (cs : List (Item R)) (m : ℕ) (b : Bank R A) (r : R) (v : ℕ) :
    {bank cs m b with pos:=Function.update (bank cs m b).pos (app cs r) v} =
      bank cs m {b with pos:=Function.update b.pos r v} := by
  induction cs with
  | nil=>exact pack_update ..  
  | cons i rest ih=>
    exact (pack_update (fun _ : Fin i.depth=>0) (bank rest m b) (app rest r) v).trans
      (congrArg (Sizing.pack (fun _ : Fin i.depth=>0)) ih)

private theorem sizes_append [DecidableEq R] (xs ys : List (R × Polynomial ℕ)) (m : ℕ) (b : Bank R A) :
    Sizing.withSizes id m b (xs++ys)=Sizing.withSizes id m (Sizing.withSizes id m b ys) xs := by
  induction xs with
  | nil=>rfl
  | cons item rest ih=>cases item; simp only [List.cons_append,Sizing.withSizes,ih]

theorem body_path [DecidableEq R] (cs : List (Item R)) (P : Program R A Q) (x w : Word) (m : ℕ)
    {q z : Q⊕Bool} {t : ℕ} {a b : Bank R A} (h : Path P x w q a t z b) :
    Path (program cs P) x w (resume cs q) (bank cs m a) t (resume cs z) (bank cs m b) := by
  induction cs with
  | nil=>
    induction h with
    | nil=>exact .nil _ _
    | @step q h t z b _ ih=>
      apply Path.step
      let a:=P.act q (view x w h (P.select q))
      change Path _ _ _ a.next (store (Sizing.pack (fun _ : Unit=>m) h) (.inr (P.select q))
        ⟨a.write,a.move,a.next⟩) _ _ _
      rw [body_store (fun _ : Unit=>m) h (P.select q) a a.next]
      have eq : resume ([] : List (Item R)) a.next=a.next := by cases a.next <;> rfl
      rw [← eq]
      exact ih
  | cons i rest ih=>
    have lift:=one_body i.script.code i.script.start (source rest) (app rest i.target) (program rest P)
      x w (fun _=>0) ih
    cases q <;> cases z <;> exact lift

/-- The measured source and scratch are preserved through the entire list.
Requests may repeat a destination or leave independent application registers
(such as the horizon) untouched. -/
theorem prepare [DecidableEq R] (cs : List (Item R)) (safe : ∀i∈cs,i.script.Safe)
    (P : Program R A Q) (x w : Word) (m : ℕ) (b : Bank R A) :
    ∃u ≤ (cost cs).eval m, Path (program cs P) x w (.inl (program cs P).start)
      (bank cs m b) u (.inl (body cs P.start)) (bank cs m (Sizing.withSizes id m b (requests cs))) := by
  induction cs generalizing b with
  | nil=>exact ⟨0,by simp [cost],.nil _ _⟩
  | cons i rest ih=>
    let inner:=program rest P
    let b':Bank R A:={b with pos:=Function.update b.pos i.target (b.pos i.target+i.script.output.eval m)}
    obtain ⟨a,ha,ready⟩:=one_prepare i.script (safe i (List.mem_cons_self ..)) (source rest)
      (app rest i.target) (separate rest i.target) inner x w (bank rest m b)
    simp only [source_pos,app_pos,bank_update] at ready ha
    obtain ⟨c,hc,run⟩:=ih (fun j mem=>safe j (List.mem_cons_of_mem _ mem)) b'
    have tail:=one_body i.script.code i.script.start (source rest) (app rest i.target) inner x w (fun _=>0) run
    refine ⟨a+c,by simpa [cost] using Nat.add_le_add ha hc,?_⟩
    have both:=ready.join tail
    have finish : Sizing.withSizes id m b (requests (i::rest))=Sizing.withSizes id m b' (requests rest) := by
      change Sizing.withSizes id m b ((List.map _ (i::rest)).reverse)=_
      rw [List.map_cons,List.reverse_cons,sizes_append]; rfl
    rw [finish]; exact both

end PhysicalPnp.ShellCursor.Measured.Code
