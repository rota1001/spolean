import Spolean.Trusted.Eval

namespace Spolean

/-- What a memory cell holds. -/
inductive Kind where
  | int (bits : Nat)
  | ptr
  deriving Repr, DecidableEq, Inhabited

def Ty.kind : Ty → Option Kind
  | .int w => some (.int w)
  | .ptr => some .ptr
  | _ => none

def Val.kind : Val → Option Kind
  | @Val.int w _ => some (.int w)
  | .ptr _ => some .ptr
  | .agg _ => none

/-- One integer or pointer in memory. Its kind never changes. -/
structure Cell where
  kind : Kind
  /-- `none` until it is written. -/
  val : Option Val
  const : Bool := false
  deriving Repr, Inhabited

/-- Memory maps the first byte of a cell to the cell. Accesses that do not
match a cell exactly are undefined. -/
structure Mem where
  cells : Block → Int → Option Cell
  /-- The next block for `alloca`. Blocks are never used twice. -/
  nextObj : Nat := 0

instance : Inhabited Mem := ⟨{ cells := fun _ _ => none }⟩

namespace Mem

def load (m : Mem) (k : Kind) : Ptr → Option Val
  | .null => none
  | .addr b ofs => do
    let c ← m.cells b ofs
    if c.kind = k then c.val else none

def store (m : Mem) (v : Val) : Ptr → Option Mem
  | .null => none
  | .addr b ofs => do
    let c ← m.cells b ofs
    if v.kind = some c.kind ∧ c.const = false then
      some { m with
        cells := fun b' ofs' =>
          if b' = b ∧ ofs' = ofs then some { c with val := some v } else m.cells b' ofs' }
    else none

end Mem

/-! The layout of types, as clang does it for RV32. -/

private def roundUp (n align : Nat) : Nat := (n + align - 1) / align * align

mutual

/-- Size and alignment in bytes. -/
def Ty.sizeAlign (ptrBits : Nat) : Ty → Option (Nat × Nat)
  | .int w =>
    if w ≤ 8 then some (1, 1) else if w ≤ 16 then some (2, 2)
    else if w ≤ 32 then some (4, 4) else if w ≤ 64 then some (8, 8) else none
  | .ptr => some (ptrBits / 8, ptrBits / 8)
  | .struct ts => do
    let (size, align) ← Ty.sizeAligns ptrBits 0 1 ts
    return (roundUp size align, align)
  | .array n t => do
    let (size, align) ← t.sizeAlign ptrBits
    return (n * size, align)
  | _ => none

def Ty.sizeAligns (ptrBits ofs align : Nat) : List Ty → Option (Nat × Nat)
  | [] => some (ofs, align)
  | t :: ts => do
    let (s, a) ← t.sizeAlign ptrBits
    Ty.sizeAligns ptrBits (roundUp ofs a + s) (max align a) ts

end

mutual

/-- The offsets and kinds of the cells of a type that starts at `ofs`. -/
def Ty.layout (ptrBits ofs : Nat) : Ty → Option (List (Nat × Kind))
  | .int w => some [(ofs, .int w)]
  | .ptr => some [(ofs, .ptr)]
  | .struct ts => Ty.layouts ptrBits ofs ts
  | .array n t => do
    let (size, _) ← t.sizeAlign ptrBits
    let cells ← t.layout ptrBits 0
    return (List.range n).flatMap fun i => cells.map fun (o, k) => (ofs + i * size + o, k)
  | _ => none

def Ty.layouts (ptrBits ofs : Nat) : List Ty → Option (List (Nat × Kind))
  | [] => some []
  | t :: ts => do
    let (s, a) ← t.sizeAlign ptrBits
    let ofs := roundUp ofs a
    return (← t.layout ptrBits ofs) ++ (← Ty.layouts ptrBits (ofs + s) ts)

end

/-- The cells of a type that is `size` bytes long. `none` if the type has no
layout or another size. -/
def Ty.cells (ptrBits : Nat) (t : Ty) (size : Nat) : Option (List (Nat × Kind)) := do
  let (s, _) ← t.sizeAlign ptrBits
  if s ≠ size then none
  t.layout ptrBits 0

mutual

/-- The integers and pointers in a value, in order. -/
def Val.scalars : Val → List Val
  | .agg vs => Val.scalarsList vs
  | v => [v]

def Val.scalarsList : List Val → List Val
  | [] => []
  | v :: vs => v.scalars ++ Val.scalarsList vs

end

namespace Mem

/-- Adds a block with cells that have not been written yet. -/
def alloca (m : Mem) (cells : List (Nat × Kind)) : Mem where
  cells := fun b ofs =>
    if b = .obj m.nextObj then
      (cells.find? fun c => (c.1 : Int) = ofs).map fun c => { kind := c.2, val := none }
    else m.cells b ofs
  nextObj := m.nextObj + 1

/-- Removes the blocks that `alloca` added since `nextObj` was `first`. -/
def freeFrom (m : Mem) (first : Nat) : Mem :=
  { m with
    cells := fun b ofs =>
      match b with
      | .obj n => if first ≤ n ∧ n < m.nextObj then none else m.cells b ofs
      | _ => m.cells b ofs }

end Mem

/-- The cells of a global variable, or `none` if it is defined elsewhere or its
initial value does not fit its type. -/
def Global.cells (ptrBits : Nat) (g : Global) : Option (List (Nat × Cell)) := do
  let layout ← g.ty.cells ptrBits g.size
  let vals := (← (← g.init).eval ptrBits .empty).scalars
  if vals.map Val.kind ≠ layout.map (some ·.2) then none
  return layout.zipWith (fun (ofs, k) v => (ofs, { kind := k, val := some v, const := g.const })) vals

/-- Memory when the program starts: only its global variables. -/
def Program.initMem (P : Program) : Mem where
  cells := fun b ofs => do
    let .glob name := b | none
    let g ← P.globals.find? (·.name == name)
    let cells ← g.cells P.ptrBits
    (·.2) <$> cells.find? fun c => (c.1 : Int) = ofs

end Spolean
