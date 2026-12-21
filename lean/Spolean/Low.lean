import Spolean.Trusted.Semantics

namespace Spolean

structure Ctx where
  L : Layer
  env : Env L

/-- A computation that changes the machine, or fails. -/
abbrev M (c : Ctx) := StateT (Machine c.L) Option

/-- How one iteration of a loop ends -/
inductive LoopStep (σ β ρ : Type) where
  | next (s : σ)
  | brk (b : β)
  | ret (r : ρ)

/-- Runs `body` until it does not return `next`. A loop that does not end has
no result. -/
def loop {c : Ctx} (body : σ → M c (LoopStep σ β ρ)) (s : σ) : M c (β ⊕ ρ) := do
  match ← body s with
  | .next s => loop body s
  | .brk b => return .inl b
  | .ret r => return .inr r
partial_fixpoint

/-- Whenever the low spec `x` has a result, `ss` has an execution with the same
effect. `Q` relates the result of `x` to the way `ss` ends. -/
def Sound (P : Program) (c : Ctx) (ss : List Stmt) (l : Locals) (x : M c α)
    (Q : α → Res → Locals → Prop) : Prop :=
  ∀ m a m', x m = some (a, m') → ∃ o l', Exec P c.L c.env ss l m o l' m' ∧ Q a o l'

/-- `Q` for the body of a loop. `Γ` relates the variables of an iteration to
the local variables, `B` those after the loop. -/
def LoopPost (Γ : σ → Locals → Prop) (B : β → Locals → Prop) (toRet : ρ → Option Val) :
    LoopStep σ β ρ → Res → Locals → Prop
  | .next s, o, l => (o = .normal ∨ o = .cont) ∧ Γ s l
  | .brk b, o, l => o = .brk ∧ B b l
  | .ret r, o, _ => o = .ret (toRet r)

end Spolean
