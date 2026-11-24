import PhysicalPnp.QuantumSearchFour

/-! Classical comparison for the same public experiment. One Boolean reply
doubles the exact capacity of a retained record. A coherent equality query
can quadruple it for the word-recovery task. -/

namespace PhysicalPnp.QuantumSearchClassical

open QuantumSearchAdvice (Bits)

theorem capacity {X S : Type*} [Fintype X] [Fintype S] (code : X→S) (reply : X→Bool)
    (recover : S→Bool→X) (exactRead : ∀x,recover (code x) (reply x)=x) : Fintype.card X≤2*Fintype.card S := by
  have emb : Function.Injective (fun x=>(code x,reply x)) := by
    intro x y eq
    have same := congrArg (fun p : S×Bool=>recover p.1 p.2) eq
    simpa [exactRead] using same
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective _ emb

def leading (x : Bits (n+1)) : Bits n := x ∘ Fin.castSucc

def ask (s : Bits n) : Bits (n+1) := Fin.snoc s false

def recover (s : Bits n) (hit : Bool) : Bits (n+1) := Fin.snoc s (!hit)

theorem one_reply (x : Bits (n+1)) :
    recover (leading x) (decide (ask (leading x)=x))=x := by
  have full : Fin.snoc (leading x) (x (Fin.last n))=x := Fin.snoc_init_self x
  cases last : x (Fin.last n) with
  | false =>
    have same : ask (leading x)=x := by simpa only [ask,last] using full
    simpa only [same,decide_true,Bool.not_true,recover,last] using full
  | true =>
    have diff : ask (leading x)≠x := by
      intro eq
      have value := congrFun eq (Fin.last n)
      simp [ask,last] at value
    simpa only [decide_eq_false diff,Bool.not_false,recover,last] using full

theorem hundred {s : ℕ} (code : Bits 100→Bits s) (reply : Bits 100→Bool)
    (recover : Bits s→Bool→Bits 100) (exactRead : ∀x,recover (code x) (reply x)=x) : 99≤s := by
  have count := capacity code reply recover exactRead
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at count
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  omega

end PhysicalPnp.QuantumSearchClassical
