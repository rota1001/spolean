namespace Spolean

/-- What a program runs on: everything that its code does not define. -/
structure Layer where
  /-- All state outside of the local variables, including memory. -/
  State : Type
  /-- The changes interrupts are allowed to make. -/
  rely : State → State → Prop

/-- One behavior of the interrupts: what the `n`-th opportunity does to the
state. Theorems must hold for every `env` that respects `rely`. -/
abbrev Env (L : Layer) := Nat → L.State → L.State

def Env.Respects {L : Layer} (env : Env L) : Prop :=
  ∀ n s, L.rely s (env n s)

/-- The state of a running program. `tick` counts the opportunities for
interrupts so far. -/
structure Machine (L : Layer) where
  state : L.State
  tick : Nat := 0

def Layer.empty : Layer where
  State := Unit
  rely := Eq

end Spolean
