import Spolean.Trusted.Value

namespace Spolean

/-- The local variables of a running function. -/
abbrev Locals := String → Option Val

namespace Locals

def empty : Locals := fun _ => none

def set (l : Locals) (x : String) (v : Val) : Locals :=
  fun y => if y = x then some v else l y

/-- The parameters of a called function. -/
def ofArgs : List (String × Ty) → List Val → Option Locals
  | [], [] => some empty
  | (x, _) :: ps, v :: vs => return (← ofArgs ps vs).set x v
  | _, _ => none

end Locals

/-- The intrinsics used so far; others are undefined. -/
def evalIntrinsic (name : String) (t : Ty) (args : List Val) : Option Val :=
  match name, t, args with
  | "umin", .int w, [a, b] => do
    let a ← a.toBV w
    let b ← b.toBV w
    return .int (if a.ule b then a else b)
  | "umax", .int w, [a, b] => do
    let a ← a.toBV w
    let b ← b.toBV w
    return .int (if a.ule b then b else a)
  | "usub.sat", .int w, [a, b] => do
    let a ← a.toBV w
    let b ← b.toBV w
    return .int (if a.ult b then 0 else a - b)
  | "umul.with.overflow", .struct [.int w, .int 1], [a, b] => do
    let a ← a.toBV w
    let b ← b.toBV w
    return .agg [.int (a * b), .bool (a.umulOverflow b)]
  | "ctpop", .int w, [a] => return .int (← a.toBV w).cpop
  | _, _, _ => none

mutual

/-- The value of an expression, or `none` if it is undefined. -/
def Expr.eval (ptrBits : Nat) (l : Locals) : Expr → Option Val
  | .var x => l x
  | .int w v => some (.int (BitVec.ofInt w v))
  | .null => some (.ptr .null)
  | .undef _ => none
  | .zero t => t.zero
  | .glob name => some (.ptr (.addr (.glob name) 0))
  | .agg _ es => return .agg (← Expr.evalList ptrBits l es)
  | .bin op f w a b => do
    let a ← (← a.eval ptrBits l).toBV w
    let b ← (← b.eval ptrBits l).toBV w
    return .int (← op.eval f a b)
  | .icmp p (.int w) a b => do
    let a ← (← a.eval ptrBits l).toBV w
    let b ← (← b.eval ptrBits l).toBV w
    return .bool (p.cmpInt a b)
  | .icmp p .ptr a b => do
    let a ← (← a.eval ptrBits l).toPtr
    let b ← (← b.eval ptrBits l).toPtr
    return .bool (← p.cmpPtr a b)
  | .icmp _ _ _ _ => none
  | .cast op src dst a => do op.eval src dst (← a.eval ptrBits l)
  | .select c a b => do
    if ← (← c.eval ptrBits l).toBool then a.eval ptrBits l else b.eval ptrBits l
  | .gep base ofs idx => do
    let p ← (← base.eval ptrBits l).toPtr
    return .ptr (← p.add ptrBits (ofs + (← Expr.evalOffset ptrBits l idx)))
  | .extract a idx => do (← a.eval ptrBits l).extract idx
  | .insert a v idx => do (← a.eval ptrBits l).insert (← v.eval ptrBits l) idx
  | .intrinsic name t args => do evalIntrinsic name t (← Expr.evalList ptrBits l args)
  | .unsupported _ => none

def Expr.evalList (ptrBits : Nat) (l : Locals) : List Expr → Option (List Val)
  | [] => some []
  | e :: es => return (← e.eval ptrBits l) :: (← Expr.evalList ptrBits l es)

/-- The sum of `index * scale`; indices are signed. -/
def Expr.evalOffset (ptrBits : Nat) (l : Locals) : List (Expr × Int) → Option Int
  | [] => some 0
  | (e, scale) :: rest => do
    let .int i ← e.eval ptrBits l | none
    return i.toInt * scale + (← Expr.evalOffset ptrBits l rest)

end

end Spolean
