import Spolean.Trusted.Memory
import Spolean.Trusted.Rv32

namespace Spolean

/-- The state of a running program, except for its local variables. -/
structure Machine where
  mem : Mem
  csr : Csr := {}
  /-- Counts the opportunities for interrupts so far. -/
  tick : Nat := 0
  deriving Inhabited

/-- A function that is specified in Lean instead of by code: its result and
the new state, or `none` if calling it is an error. -/
abbrev Prim := List Val → Mem × Csr → Option (Option Val × Mem × Csr)

/-- What the code assumes about everything that it does not define. There is
only one layer: callers use the theorems about a function, not a layer above
it. -/
structure Layer where
  /-- Functions without code. -/
  prim : String → Option Prim
  /-- The changes interrupts are allowed to make. -/
  rely : Mem × Csr → Mem × Csr → Prop

/-- One behavior of the interrupts: what the `n`-th opportunity does.
Theorems must hold for every `env` that respects `rely`. -/
abbrev Env := Nat → Mem × Csr → Mem × Csr

def Env.Respects (env : Env) (L : Layer) : Prop :=
  ∀ n s, L.rely s (env n s)

def Layer.empty : Layer where
  prim := fun _ => none
  rely := Eq

end Spolean
