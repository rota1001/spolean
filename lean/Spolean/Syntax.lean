namespace Spolean

/-- Value types. Pointers are opaque, as in LLVM. -/
inductive Ty where
  | void
  | int (bits : Nat)
  | ptr
  | struct (fields : List Ty)
  | array (n : Nat) (elem : Ty)
  | vector (n : Nat) (elem : Ty)
  | unsupported (desc : String)
  deriving Repr, Inhabited

inductive BinOp where
  | add | sub | mul | udiv | sdiv | urem | srem
  | shl | lshr | ashr | and | or | xor
  deriving Repr, DecidableEq, Inhabited

inductive Pred where
  | eq | ne | ugt | uge | ult | ule | sgt | sge | slt | sle
  deriving Repr, DecidableEq, Inhabited

inductive CastOp where
  | trunc | zext | sext | ptrtoint | inttoptr | bitcast
  deriving Repr, DecidableEq, Inhabited

structure Flags where
  nuw : Bool := false
  nsw : Bool := false
  exact : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | var (x : String)
  | int (bits : Nat) (v : Int)
  | null
  /-- `undef` or `poison`. -/
  | undef (t : Ty)
  /-- The all-zero value of a type. -/
  | zero (t : Ty)
  /-- Address of a global variable or function. -/
  | glob (name : String)
  | agg (t : Ty) (es : List Expr)
  | bin (op : BinOp) (f : Flags) (bits : Nat) (a b : Expr)
  /-- `t` is the type of `a` and `b`. -/
  | icmp (p : Pred) (t : Ty) (a b : Expr)
  | cast (op : CastOp) (src dst : Ty) (a : Expr)
  | select (c a b : Expr)
  /-- `base + ofs + sum(index * scale)`, in bytes. -/
  | gep (base : Expr) (ofs : Int) (idx : List (Expr × Int))
  | extract (a : Expr) (idx : List Nat)
  | insert (a v : Expr) (idx : List Nat)
  | intrinsic (name : String) (t : Ty) (args : List Expr)
  | unsupported (desc : String)
  deriving Repr, Inhabited

inductive RmwOp where
  | xchg | add | sub | and | nand | or | xor | max | min | umax | umin
  deriving Repr, DecidableEq, Inhabited

inductive Stmt where
  | assign (x : String) (e : Expr)
  | load (x : String) (t : Ty) (p : Expr) (volatile : Bool)
  | store (t : Ty) (p v : Expr) (volatile : Bool)
  /-- Reserves `size` bytes until the function returns. -/
  | alloca (x : String) (t : Ty) (size : Nat)
  /-- `x := f(args)`; a direct call has `f = .glob name`. -/
  | call (x : Option String) (f : Expr) (args : List Expr)
  | atomicrmw (x : String) (op : RmwOp) (t : Ty) (p v : Expr)
  | cmpxchg (x : String) (t : Ty) (p expected desired : Expr)
  | fence
  | assume (c : Expr)
  | ite (c : Expr) (thn els : List Stmt)
  | loop (body : List Stmt)
  | brk
  | cont
  | ret (v : Option Expr)
  | unreachable
  | unsupported (desc : String)
  deriving Repr, Inhabited

structure Signature where
  name : String
  params : List (String × Ty)
  ret : Ty
  deriving Repr, Inhabited

structure Func extends Signature where
  body : List Stmt
  deriving Repr, Inhabited

structure Global where
  name : String
  ty : Ty
  size : Nat
  align : Nat
  const : Bool
  init : Option Expr
  deriving Repr, Inhabited


structure Program where
  ptrBits : Nat
  globals : List Global
  funcs : List Func
  primitives : List Signature
  externals : List Signature
  failed : List (String × String)
  deriving Repr, Inhabited

end Spolean
