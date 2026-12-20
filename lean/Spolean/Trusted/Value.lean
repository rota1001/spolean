import Spolean.Trusted.Syntax

namespace Spolean

/-- An object in memory. Offsets never lead from one block to another. -/
inductive Block where
  | glob (name : String)
  | obj (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `ofs` is in bytes and may be negative or past the end. Only accessing
memory there is an error. -/
inductive Ptr where
  | null
  | addr (block : Block) (ofs : Int)
  deriving Repr, DecidableEq, Inhabited

/-- There is no `undef` or poison value: computing one is an error. -/
inductive Val where
  | int {w : Nat} (v : BitVec w)
  | ptr (p : Ptr)
  | agg (vs : List Val)
  deriving Repr, Inhabited

namespace Val

def bool (b : Bool) : Val := .int (BitVec.ofBool b)

def toBV (w : Nat) : Val → Option (BitVec w)
  | @int w' v => if h : w' = w then some (h ▸ v) else none
  | _ => none

def toBool (v : Val) : Option Bool := (v.toBV 1).map (· == 1#1)

def toPtr : Val → Option Ptr
  | .ptr p => some p
  | _ => none

end Val

def BinOp.eval (op : BinOp) (f : Flags) {w : Nat} (a b : BitVec w) :
    Option (BitVec w) :=
  match op with
  | .add => check (f.nuw && a.uaddOverflow b || f.nsw && a.saddOverflow b) (a + b)
  | .sub => check (f.nuw && a.usubOverflow b || f.nsw && a.ssubOverflow b) (a - b)
  | .mul => check (f.nuw && a.umulOverflow b || f.nsw && a.smulOverflow b) (a * b)
  | .udiv => check (b == 0 || f.exact && a % b != 0) (a / b)
  | .sdiv => check (b == 0 || a.sdivOverflow b || f.exact && a.srem b != 0) (a.sdiv b)
  | .urem => check (b == 0) (a % b)
  | .srem => check (b == 0 || a.sdivOverflow b) (a.srem b)
  | .shl => do
    if b.toNat ≥ w then none
    let r := a <<< b
    check (f.nuw && r >>> b != a || f.nsw && r.sshiftRight' b != a) r
  | .lshr => do
    if b.toNat ≥ w then none
    let r := a >>> b
    check (f.exact && r <<< b != a) r
  | .ashr => do
    if b.toNat ≥ w then none
    let r := a.sshiftRight' b
    check (f.exact && r <<< b != a) r
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
where
  check (undefined : Bool) (r : BitVec w) : Option (BitVec w) :=
    if undefined then none else some r


def Pred.cmpInt (p : Pred) {w : Nat} (a b : BitVec w) : Bool :=
  match p with
  | .eq => a == b
  | .ne => a != b
  | .ugt => b.ult a
  | .uge => b.ule a
  | .ult => a.ult b
  | .ule => a.ule b
  | .sgt => b.slt a
  | .sge => b.sle a
  | .slt => a.slt b
  | .sle => a.sle b

/-- Pointers are ordered only within a block. This assumes that both point
into their object, which is not checked. -/
def Pred.cmpPtr (p : Pred) (a b : Ptr) : Option Bool :=
  match p, a, b with
  | .eq, _, _ => some (a == b)
  | .ne, _, _ => some (a != b)
  | .ugt, .addr s i, .addr t j => order s t i j (j < i)
  | .uge, .addr s i, .addr t j => order s t i j (j ≤ i)
  | .ult, .addr s i, .addr t j => order s t i j (i < j)
  | .ule, .addr s i, .addr t j => order s t i j (i ≤ j)
  | _, _, _ => none
where
  order (s t : Block) (i j : Int) (r : Bool) : Option Bool :=
    if s = t ∧ 0 ≤ i ∧ 0 ≤ j then some r else none


def CastOp.eval (op : CastOp) (src dst : Ty) (v : Val) : Option Val :=
  match op, src, dst with
  | .trunc, .int w, .int w'
  | .zext, .int w, .int w' => return .int ((← v.toBV w).setWidth w')
  | .sext, .int w, .int w' => return .int ((← v.toBV w).signExtend w')
  | .bitcast, .ptr, .ptr => return .ptr (← v.toPtr)
  | _, _, _ => none


def Ptr.add (ptrBits : Nat) (p : Ptr) (n : Int) : Option Ptr :=
  match p with
  | .null => if n = 0 then some .null else none
  | .addr b ofs =>
    let ofs := ofs + n
    if -2 ^ (ptrBits - 1) ≤ ofs ∧ ofs < 2 ^ (ptrBits - 1) then some (.addr b ofs) else none

namespace Val

/-- The part of an aggregate at a path of indices. -/
def extract : Val → List Nat → Option Val
  | v, [] => some v
  | .agg vs, i :: is => do (← vs[i]?).extract is
  | _, _ => none

/-- Replaces the part of an aggregate at a path of indices. -/
def insert : Val → Val → List Nat → Option Val
  | _, x, [] => some x
  | .agg vs, x, i :: is => return .agg (vs.set i (← (← vs[i]?).insert x is))
  | _, _, _ => none

end Val

mutual

def Ty.zero : Ty → Option Val
  | .int w => some (.int 0#w)
  | .ptr => some (.ptr .null)
  | .struct ts => return .agg (← Ty.zeros ts)
  | .array n t => return .agg (List.replicate n (← t.zero))
  | _ => none

def Ty.zeros : List Ty → Option (List Val)
  | [] => some []
  | t :: ts => return (← t.zero) :: (← Ty.zeros ts)

end

end Spolean
