import Spolean.Lemmas
import SpoleanTest.Gen.Mem.Code

/-! Memory. `tests/mem/layout.c` gives the layouts that clang uses. -/

namespace Spolean.Test
open SpoleanTest.Gen.Mem.Code

/-! ## Layout, against clang -/

-- Every global variable has the size that LLVM gives it, and cells.
#guard program.globals.all fun g =>
  (g.ty.sizeAlign 32).map (·.1) == some g.size && (g.cells 32).isSome

private def ty (name : String) : Ty :=
  ((program.globals.find? (·.name == name)).map (·.ty)).getD .void

/-- Where the first cell of each field is. -/
private def fieldOffsets : Ty → Option (List Nat)
  | t@(.struct ts) => do
    let cells ← t.layout 32 0
    let counts ← ts.mapM fun f => (f.layout 32 0).map List.length
    counts.foldl (fun acc n => acc.bind fun (done, ofs) =>
      (cells[done]?).map fun c => (done + n, ofs ++ [c.1])) (some (0, [])) |>.map (·.2)
  | _ => none

#guard fieldOffsets (ty "g_pad") == some [Layout.pad.a, Layout.pad.b, Layout.pad.c]
#guard fieldOffsets (ty "g_wide") == some [Layout.wide.a, Layout.wide.b, Layout.wide.c]
#guard fieldOffsets (ty "g_small") == some [Layout.small.a, Layout.small.b]
#guard fieldOffsets (ty "g_ptrs") == some [Layout.ptrs.a, Layout.ptrs.p, Layout.ptrs.b]
#guard fieldOffsets (ty "g_nested") == some [Layout.nested.x, Layout.nested.y, Layout.nested.z]
#guard fieldOffsets (ty "g_arrays") == some [Layout.arrays.a, Layout.arrays.b, Layout.arrays.c]

-- Types without a layout.
#guard (Ty.void.sizeAlign 32).isNone
#guard ((Ty.int 128).sizeAlign 32).isNone
#guard ((Ty.vector 4 (.int 32)).layout 32 0).isNone
#guard ((Ty.int 32).cells 32 8).isNone

/-! ## Initial memory -/

private def mem : Mem := program.initMem

private def loadInt (m : Mem) (w : Nat) (b : Block) (ofs : Int) : Option (BitVec w) :=
  (m.load (.int w) (.addr b ofs)).bind (·.toBV w)

private def loadPtr (m : Mem) (b : Block) (ofs : Int) : Option Ptr :=
  (m.load .ptr (.addr b ofs)).bind Val.toPtr

#guard loadInt mem 32 (.glob "g_pad") 4 == some (-2)
#guard loadInt mem 16 (.glob "g_pad") 8 == some 3
#guard loadInt mem 64 (.glob "g_nested") 24 == some 6
#guard loadInt mem 16 (.glob "g_arrays") 12 == some 7
#guard loadPtr mem (.glob "g_ptrs") 4 == some (.addr (.glob "g_pad") 0)
#guard loadPtr mem (.glob "g_ref") 0 == some (.addr (.glob "g_table") 8)
#guard loadInt mem 32 (.glob "g_pads") 28 == some 0
-- Not the start of a cell, padding, the wrong kind or width, past the end.
#guard loadInt mem 32 (.glob "g_pad") 5 == none
#guard loadInt mem 8 (.glob "g_pad") 1 == none
#guard loadInt mem 8 (.glob "g_pad") 4 == none
#guard loadPtr mem (.glob "g_pad") 4 == none
#guard loadInt mem 32 (.glob "g_table") 16 == none
#guard loadInt mem 32 (.glob "missing") 0 == none
#guard loadInt mem 32 (.obj 0) 0 == none
#guard (mem.load (.int 32) .null).isNone

/-! ## Store, alloca -/

private def store (m : Mem) (v : Val) (b : Block) (ofs : Int) : Option Mem := m.store v (.addr b ofs)

#guard ((store mem (.int (7 : BitVec 32)) (.glob "g_pad") 4).bind
  (loadInt · 32 (.glob "g_pad") 4)) == some 7
-- Other cells keep their value.
#guard ((store mem (.int (7 : BitVec 32)) (.glob "g_pad") 4).bind
  (loadInt · 16 (.glob "g_pad") 8)) == some 3
#guard (store mem (.int (7 : BitVec 16)) (.glob "g_pad") 4).isNone
#guard (store mem (.ptr .null) (.glob "g_pad") 4).isNone
#guard (store mem (.int (7 : BitVec 32)) (.glob "g_pad") 2).isNone
-- Constants cannot be written.
#guard (store mem (.int (7 : BitVec 32)) (.glob "g_table") 0).isNone
#guard (mem.store (.int (7 : BitVec 32)) .null).isNone

private def stack : Mem := mem.alloca [(0, .int 32), (4, .ptr)]

#guard stack.nextObj == 1
-- Not written yet.
#guard loadInt stack 32 (.obj 0) 0 == none
#guard ((store stack (.int (5 : BitVec 32)) (.obj 0) 0).bind (loadInt · 32 (.obj 0) 0)) == some 5
#guard ((store stack (.ptr .null) (.obj 0) 4).bind (loadPtr · (.obj 0) 4)) == some .null
-- Freed, and the next block is another one.
#guard (((store stack (.int (5 : BitVec 32)) (.obj 0) 0).map (·.freeFrom 0)).bind
  (loadInt · 32 (.obj 0) 0)) == none
#guard ((stack.freeFrom 0).alloca []).nextObj == 2
#guard loadInt (stack.freeFrom 0) 32 (.glob "g_pad") 4 == some (-2)

/-! ## Statements -/

private def m₀ : Machine := { mem := mem }

/-- `int x; x = 5; return x;` -/
example (L : Layer) (env : Env) :
    Exec program L env [.alloca "p" (.int 32) 4, .store (.int 32) (.var "p") (.int 32 5) false,
      .load "x" (.int 32) (.var "p") false, .ret (some (.var "x"))] .empty m₀
      (.ret (some (.int 5#32))) (((Locals.empty.set "p" (.ptr (.addr (.obj 0) 0))).set "x"
        (.int 5#32))) { mem := (((mem.alloca [(0, .int 32)]).store (.int 5#32)
          (.addr (.obj 0) 0)).getD default) } := by
  refine .alloca rfl (fun _ => rfl) ?_
  refine .store rfl rfl rfl rfl ?_
  refine .load rfl rfl rfl ?_
  exact .ret rfl

/-- Reading a cell before writing it has no execution. -/
example (L : Layer) (env : Env) (o : Res) (l' : Locals) (m' : Machine) :
    ¬ Exec program L env [.alloca "p" (.int 32) 4, .load "x" (.int 32) (.var "p") false]
      .empty m₀ o l' m' := by
  intro h
  cases h with
  | alloca hc _ h =>
    cases hc
    cases h with | load hp hk hv => cases hp; cases hk; simp [Mem.load, Mem.alloca] at hv

/-- An `alloca` of another size has no execution. -/
example (L : Layer) (env : Env) (o : Res) (l' : Locals) (m' : Machine) :
    ¬ Exec program L env [.alloca "p" (.int 32) 8] .empty m₀ o l' m' := by
  intro h
  cases h with | alloca hc => cases hc

private def callee : Func :=
  { name := "inc", params := [("a", .int 32)], ret := .int 32,
    body := [.ret (some (.bin .add {} 32 (.var "a") (.int 32 1)))] }

private def prog : Program := { program with funcs := [callee] }

/-- `y = inc(41)`. -/
example (L : Layer) (env : Env) :
    Exec prog L env [.call (some "y") (.glob "inc") [.int 32 41], .ret (some (.var "y"))]
      .empty m₀ (.ret (some (.int 42#32))) (Locals.empty.set "y" (.int 42#32)) m₀ := by
  refine .call rfl rfl rfl rfl (.ret rfl) rfl ?_
  rw [Machine.afterCall_self]
  exact .ret rfl

/-- Calling a function that has neither code nor a primitive has no execution. -/
example (env : Env) (o : Res) (l' : Locals) (m' : Machine) :
    ¬ Exec prog .empty env [.call none (.glob "missing") []] .empty m₀ o l' m' := by
  intro h
  cases h with
  | call he _ hf => cases he; simp [Program.func?, prog, callee] at hf
  | callPrim _ _ _ hp => cases hp

/-- A primitive: it returns `mhartid`. -/
private def withHart : Layer :=
  { Layer.empty with prim := fun
      | "hart" => some fun _ (mem, csr) => some (some (.int csr.mhartid), mem, csr)
      | _ => none }

example (env : Env) :
    Exec prog withHart env [.call (some "h") (.glob "hart") [], .ret (some (.var "h"))]
      .empty { m₀ with csr := { mhartid := 3 } } (.ret (some (.int 3#32)))
      (Locals.empty.set "h" (.int 3#32)) { m₀ with csr := { mhartid := 3 } } := by
  exact .callPrim rfl rfl rfl rfl rfl rfl (.ret rfl)

end Spolean.Test
