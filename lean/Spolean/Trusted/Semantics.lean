import Spolean.Trusted.Eval
import Spolean.Trusted.Layer

namespace Spolean

inductive Outcome where
  | normal
  | brk
  | cont
  | ret (v : Option Val)
  deriving Repr, Inhabited

/-- `Exec P L env ss l m o l' m'`: running `ss` with the local variables `l`
on the machine `m` ends with the outcome `o`, the variables `l'` and the
machine `m'`.

There is no execution if the behavior is undefined, if a loop does not end,
or if a statement has no rule. The latter are still missing: `load`, `store`,
`alloca`, `call`, `atomicrmw`, `cmpxchg` and `fence`. `unreachable` and
`unsupported` have no rule on purpose. -/
inductive Exec (P : Program) (L : Layer) (env : Env L) :
    List Stmt → Locals → Machine L → Outcome → Locals → Machine L → Prop
  | nil : Exec P L env [] l m .normal l m
  | assign :
      e.eval P.ptrBits l = some v →
      Exec P L env ss (l.set x v) m o l' m' →
      Exec P L env (.assign x e :: ss) l m o l' m'
  | assume :
      (c.eval P.ptrBits l).bind Val.toBool = some true →
      Exec P L env ss l m o l' m' →
      Exec P L env (.assume c :: ss) l m o l' m'
  | ite :
      (c.eval P.ptrBits l).bind Val.toBool = some b →
      Exec P L env ((if b then thn else els) ++ ss) l m o l' m' →
      Exec P L env (.ite c thn els :: ss) l m o l' m'
  | loopNext :
      Exec P L env body l m o₁ l₁ m₁ →
      o₁ = .normal ∨ o₁ = .cont →
      Exec P L env (.loop body :: ss) l₁ m₁ o l' m' →
      Exec P L env (.loop body :: ss) l m o l' m'
  | loopBrk :
      Exec P L env body l m .brk l₁ m₁ →
      Exec P L env ss l₁ m₁ o l' m' →
      Exec P L env (.loop body :: ss) l m o l' m'
  | loopRet :
      Exec P L env body l m (.ret v) l' m' →
      Exec P L env (.loop body :: ss) l m (.ret v) l' m'
  | brk : Exec P L env (.brk :: ss) l m .brk l m
  | cont : Exec P L env (.cont :: ss) l m .cont l m
  | retVoid : Exec P L env (.ret none :: ss) l m (.ret none) l m
  | ret :
      e.eval P.ptrBits l = some v →
      Exec P L env (.ret (some e) :: ss) l m (.ret (some v)) l m

/-- Calling `f` with `args` on the machine `m` returns `r` and leaves `m'`. -/
def Func.Returns (P : Program) (L : Layer) (env : Env L) (f : Func)
    (args : List Val) (m : Machine L) (r : Option Val) (m' : Machine L) : Prop :=
  ∃ l l', Locals.ofArgs f.params args = some l ∧ Exec P L env f.body l m (.ret r) l' m'

end Spolean
