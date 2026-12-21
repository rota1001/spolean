import Spolean.Trusted.Eval
import Spolean.Trusted.Layer

namespace Spolean

inductive Res where
  | normal
  | brk
  | cont
  | ret (v : Option Val)
  deriving Repr, Inhabited

def Program.func? (P : Program) (name : String) : Option Func :=
  P.funcs.find? (·.name == name)

/-- Stores the result of a call in `x`. -/
def Locals.setResult (l : Locals) : Option String → Option Val → Option Locals
  | none, _ => some l
  | some x, some v => some (l.set x v)
  | some _, none => none

/-- The machine after a call that started on `m` and ended on `m'`: the blocks
of its `alloca`s are gone. -/
def Machine.afterCall (m m' : Machine) : Machine :=
  { m' with mem := m'.mem.freeFrom m.mem.nextObj }

/-- `Exec P L env ss l m o l' m'`: running `ss` with the local variables `l`
on the machine `m` ends with the outcome `o`, the variables `l'` and the
machine `m'`.

There is no execution if the behavior is undefined, if a loop does not end,
or if a statement has no rule. The latter are still missing: volatile accesses,
`atomicrmw`, `cmpxchg` and `fence`. `unreachable` and `unsupported` have no
rule on purpose. -/
inductive Exec (P : Program) (L : Layer) (env : Env) :
    List Stmt → Locals → Machine → Res → Locals → Machine → Prop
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
  | load :
      p.eval P.ptrBits l = some (.ptr a) →
      t.kind = some k →
      m.mem.load k a = some v →
      Exec P L env ss (l.set x v) m o l' m' →
      Exec P L env (.load x t p false :: ss) l m o l' m'
  | store :
      p.eval P.ptrBits l = some (.ptr a) →
      e.eval P.ptrBits l = some v →
      v.kind = t.kind →
      m.mem.store v a = some mem →
      Exec P L env ss l { m with mem := mem } o l' m' →
      Exec P L env (.store t p e false :: ss) l m o l' m'
  | alloca :
      t.cells P.ptrBits size = some cells →
      (∀ ofs, m.mem.cells (.obj m.mem.nextObj) ofs = none) →
      Exec P L env ss (l.set x (.ptr (.addr (.obj m.mem.nextObj) 0)))
        { m with mem := m.mem.alloca cells } o l' m' →
      Exec P L env (.alloca x t size :: ss) l m o l' m'
  /-- A call of a function with code. -/
  | call :
      f.eval P.ptrBits l = some (.ptr (.addr (.glob name) 0)) →
      Expr.evalList P.ptrBits l args = some vs →
      P.func? name = some fn →
      Locals.ofArgs fn.params vs = some l₀ →
      Exec P L env fn.body l₀ m (.ret r) l₁ m₁ →
      l.setResult x r = some l₂ →
      Exec P L env ss l₂ (m.afterCall m₁) o l' m' →
      Exec P L env (.call x f args :: ss) l m o l' m'
  /-- A call of a function without code. -/
  | callPrim :
      f.eval P.ptrBits l = some (.ptr (.addr (.glob name) 0)) →
      Expr.evalList P.ptrBits l args = some vs →
      P.func? name = none →
      L.prim name = some p →
      p vs (m.mem, m.csr) = some (r, mem, csr) →
      l.setResult x r = some l₂ →
      Exec P L env ss l₂ { m with mem := mem, csr := csr } o l' m' →
      Exec P L env (.call x f args :: ss) l m o l' m'

/-- Calling `f` with `args` on the machine `m` returns `r` and leaves `m'`. -/
def Func.Returns (P : Program) (L : Layer) (env : Env) (f : Func)
    (args : List Val) (m : Machine) (r : Option Val) (m' : Machine) : Prop :=
  ∃ l l' m₁, Locals.ofArgs f.params args = some l ∧ Exec P L env f.body l m (.ret r) l' m₁ ∧
    m' = m.afterCall m₁

end Spolean
