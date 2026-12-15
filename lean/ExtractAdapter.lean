import ExtractUniform

/-! An input transformation is free of advice when its response to every
table access can itself be compiled as a fixed expression. Rewrite all reads,
including those buried in a reader's prepared array and random tape. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


abbrev Adapter := ∀ n, CNF n → CNF n

def replace (f : Adapter) (x : Env) : Env :=
  ⟨x.n,f x.n x.matrix,x.stream,x.index⟩

def Local (f : Adapter) := ∀ a b c : Expr, Has id fun x : Env =>
  (replace f x).query (a.eval x) (b.eval x) (c.eval x)

theorem transcribe {f : Adapter} (h : Local f) (t : Expr) :
    ∃ t' : Expr, ∀ v, t'.eval v = t.eval (replace f v) := by
  induction t with
  | const k => exact ⟨.const k,fun _ => rfl⟩
  | size => exact ⟨.size,fun _ => rfl⟩
  | top => exact ⟨.top,fun _ => rfl⟩
  | old _ ha =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨.old a,fun v => ha v.pop⟩
  | coin _ ha =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨.coin a,fun v => by rw [Expr.eval,Expr.eval,ha]; rfl⟩
  | op o _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨.op o a b,fun v => by rw [Expr.eval,Expr.eval,ha,hb]⟩
  | cond _ _ _ ha hb hc =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc
    exact ⟨.cond a b c,fun v => by rw [Expr.eval,Expr.eval,ha,hb,hc]⟩
  | input _ _ _ ha hb hc =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc
    obtain ⟨t,ht⟩ := h a b c
    exact ⟨t,fun v => by rw [Expr.eval,← ha,← hb,← hc]; exact ht v⟩
  | total _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨.total a b,fun v => ?_⟩
    rw [Expr.eval,Expr.eval,ha]
    exact sum_congr rfl fun i _ => hb _
  | invoke C _ _ _ _ _ ha hb hc hd he =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc
    obtain ⟨d,hd⟩ := hd
    obtain ⟨e,he⟩ := he
    refine ⟨.invoke C a b c d e,fun v => ?_⟩
    rw [Expr.eval,Expr.eval,ha,hb,he]
    simp_rw [hc,hd]
    rfl

theorem adapt {f : Adapter} (h : Local f) (S : SearchCode) :
    ∃ T : SearchCode, (∀ n, T.coins n = S.coins n) ∧
      ∀ n (M : CNF n) (r : Stream), T.read M r = S.read (f n M) r := by
  obtain ⟨b,hb⟩ := transcribe h S.live
  obtain ⟨d,hd⟩ := transcribe h S.digit
  refine ⟨⟨S.length,b,d⟩,fun _ => rfl,?_⟩
  intro n M s
  simp only [SearchCode.read,hb,hd]
  rfl

theorem cell_query {a b c : X → ℕ} (ha : Has r a) (hb : Has r b) (hc : Has r c) :
    Has r fun x => (r x).query (a x) (b x) (c x) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hc
  exact ⟨.input u v w,fun x => by rw [Expr.eval,hu,hv,hw]⟩

#print axioms adapt

namespace Circuit
abbrev Probe := ℕ → ℕ → ℕ → ℕ

def rule (q : Probe) (row i z : ℕ) : Prop :=
  let g := 2 + 4*((row-2)/4)
  let a := (row-2)/2%2
  let b := (row-2)%2
  (row=0 ∧ z=0 ∧ q 0 i 0 = 1) ∨
  (row=1 ∧ z=1 ∧ q 0 i 1 = 1) ∨
  (¬ row<2 ∧ (¬ q (g+1) 0 1 = 1 ∨
    (q g i 0 = 1 ∧ ¬ z=a) ∨ (q g i 1 = 1 ∧ ¬ z=b) ∨
    (q (g+1) i 0 = 1 ∧ z = q (g+2+a) b 0)))

def probe {n : ℕ} (M : CNF n) : Probe := (Env.init M (fun _ => 0)).query

def clauses : Adapter := fun _ M row i z => by
  classical exact decide (rule (probe M) row.val i.val z.val)

theorem rule_known {row i z : X → ℕ} (hr : Has r row) (hi : Has r i) (hz : Has r z) :
    Knows r fun x => rule (r x).query (row x) (i x) (z x) := by
  have h₀ : Has r (fun _ => 0) := Has.const _
  have h₁ : Has r (fun _ => 1) := Has.const _
  have h₂ : Has r (fun _ => 2) := Has.const _
  have h₄ : Has r (fun _ => 4) := Has.const _
  have hk := hr.minus h₂
  have g := h₂.add (h₄.mul (hk.div h₄))
  have a := (hk.div h₂).mod h₂
  have b := hk.mod h₂
  refine ((hr.eq h₀).and ((hz.eq h₀).and ((cell_query h₀ hi h₀).eq h₁))).or ?_
  refine ((hr.eq h₁).and ((hz.eq h₁).and ((cell_query h₀ hi h₁).eq h₁))).or ?_
  refine (hr.lt h₂).not.and ?_
  refine ((cell_query (g.add h₁) h₀ h₁).eq h₁).not.or ?_
  refine (((cell_query g hi h₀).eq h₁).and (hz.eq a).not).or ?_
  refine (((cell_query g hi h₁).eq h₁).and (hz.eq b).not).or ?_
  exact ((cell_query (g.add h₁) hi h₀).eq h₁).and (hz.eq (cell_query ((g.add h₂).add a) b h₀))

theorem local_clauses : Local clauses := by
  classical
  intro a b c
  have A : Has id a.eval := ⟨a,fun _ => rfl⟩
  have B : Has id b.eval := ⟨b,fun _ => rfl⟩
  have C : Has id c.eval := ⟨c,fun _ => rfl⟩
  have h := ((A.lt (Has.size id)).and (B.lt (Has.size id))).and (rule_known A B (C.mod (.const 2)))
  apply Has.congr h
  intro v
  by_cases ha : a.eval v < v.n
  · by_cases hb : b.eval v < v.n
    · rw [flag]
      simp only [id_eq,Env.query,replace,ha,hb,and_self,true_and,clauses,dif_pos]
      rw [ZMod.val_natCast]
      have hq : probe v.matrix = v.query := rfl
      rw [hq]
      split <;> simp_all only [decide_true,decide_false,Bool.toNat_true,Bool.toNat_false]
    · simp [Env.query,replace,ha,hb,flag]
  · simp [Env.query,replace,ha,flag]

#print axioms local_clauses
end Circuit

end Loop
end
end PublicExtraction
