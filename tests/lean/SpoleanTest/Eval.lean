import Spolean.Trusted.Eval

/-! Integer operations, on 8 bits so that the limits are easy to see. -/

namespace Spolean

private def bin (op : BinOp) (a b : Int) (f : Flags := {}) : Option Int :=
  (op.eval f (BitVec.ofInt 8 a) (BitVec.ofInt 8 b)).map BitVec.toInt

-- Overflow wraps around unless a flag forbids it.
#guard bin .add 127 1 == some (-128)
#guard bin .add 127 1 { nsw := true } == none
#guard bin .add 127 1 { nuw := true } == some (-128)
#guard bin .add 255 1 == some 0
#guard bin .add 255 1 { nuw := true } == none
#guard bin .add (-1) 1 { nsw := true } == some 0
#guard bin .sub 0 1 == some (-1)
#guard bin .sub 0 1 { nuw := true } == none
#guard bin .sub (-128) 1 { nsw := true } == none
#guard bin .mul 16 16 == some 0
#guard bin .mul 16 16 { nuw := true } == none
#guard bin .mul 64 2 { nsw := true } == none
#guard bin .mul (-128) (-1) == some (-128)
#guard bin .mul (-128) (-1) { nsw := true } == none
#guard bin .mul (-16) 8 { nsw := true } == some (-128)
#guard bin .mul (-16) 9 { nsw := true } == none

-- Division.
#guard bin .udiv 7 0 == none
#guard bin .sdiv 7 0 == none
#guard bin .urem 7 0 == none
#guard bin .srem 7 0 == none
#guard bin .sdiv (-128) (-1) == none
#guard bin .srem (-128) (-1) == none
#guard bin .sdiv (-7) 2 == some (-3)
#guard bin .srem (-7) 2 == some (-1)
#guard bin .udiv (-7) 2 == some 124
#guard bin .sdiv 7 2 { exact := true } == none
#guard bin .sdiv 6 2 { exact := true } == some 3
#guard bin .udiv 7 2 { exact := true } == none
#guard bin .udiv 6 2 { exact := true } == some 3

-- Shifts.
#guard bin .shl 1 7 == some (-128)
#guard bin .shl 1 8 == none
#guard bin .lshr 1 8 == none
#guard bin .ashr 1 8 == none
#guard BinOp.shl.eval {} 1#64 (BitVec.allOnes 64) == none
#guard bin .shl 1 7 { nuw := true } == some (-128)
#guard bin .shl 1 7 { nsw := true } == none
#guard bin .shl 3 7 { nuw := true } == none
#guard bin .lshr (-8) 1 == some 124
#guard bin .ashr (-8) 1 == some (-4)
#guard bin .lshr 3 1 { exact := true } == none
#guard bin .ashr (-7) 1 { exact := true } == none
#guard bin .ashr (-8) 2 { exact := true } == some (-2)

-- Bitwise operations.
#guard bin .and 0x0f 0x3c == some 0x0c
#guard bin .or 0x0f 0x3c == some 0x3f
#guard bin .xor 0x0f 0x3c == some 0x33
#guard bin .xor (-1) 0x0f == some (-16)

-- -1 is the largest unsigned number.
#guard Pred.slt.cmpInt (-1 : BitVec 8) 0
#guard !Pred.ult.cmpInt (-1 : BitVec 8) 0
#guard Pred.ugt.cmpInt (-1 : BitVec 8) 0
#guard !Pred.sgt.cmpInt (-1 : BitVec 8) 0
#guard Pred.sge.cmpInt (0 : BitVec 8) 0
#guard Pred.eq.cmpInt (5 : BitVec 8) 5
#guard !Pred.eq.cmpInt (5 : BitVec 8) 6
#guard Pred.ne.cmpInt (5 : BitVec 8) 6
#guard !Pred.ne.cmpInt (5 : BitVec 8) 5
#guard Pred.ule.cmpInt (0 : BitVec 8) (-1)
#guard !Pred.uge.cmpInt (0 : BitVec 8) (-1)
#guard Pred.sle.cmpInt (-1 : BitVec 8) 0
#guard !Pred.sle.cmpInt (0 : BitVec 8) (-1)

-- Equal sides.
#guard !Pred.ult.cmpInt (7 : BitVec 8) 7
#guard Pred.ule.cmpInt (7 : BitVec 8) 7
#guard !Pred.ugt.cmpInt (7 : BitVec 8) 7
#guard Pred.uge.cmpInt (7 : BitVec 8) 7
#guard !Pred.slt.cmpInt (-7 : BitVec 8) (-7)
#guard Pred.sle.cmpInt (-7 : BitVec 8) (-7)
#guard !Pred.sgt.cmpInt (-7 : BitVec 8) (-7)

/-! Expressions. -/

private def a : Ptr := .addr (.obj 0) 8
private def b : Ptr := .addr (.obj 1) 8

private def locals : Locals :=
  .set (.set (.set (.set .empty "i" (.int (-1 : BitVec 32))) "a" (.ptr a)) "b" (.ptr b))
    "s" (.agg [.int 1#32, .agg [.ptr a, .int 2#8]])

private def evalInt (w : Nat) (e : Expr) : Option (BitVec w) := (e.eval 32 locals).bind (·.toBV w)
private def evalPtr (e : Expr) : Option Ptr := (e.eval 32 locals).bind Val.toPtr
private def evalBool (e : Expr) : Option Bool := (e.eval 32 locals).bind Val.toBool

#guard evalInt 32 (.var "i") == some (-1)
#guard evalInt 8 (.var "i") == none
#guard evalInt 32 (.var "missing") == none
#guard evalInt 32 (.undef (.int 32)) == none
#guard evalInt 32 (.bin .add { nsw := true } 32 (.var "i") (.int 32 1)) == some 0
#guard evalInt 32 (.bin .add {} 32 (.var "i") (.undef (.int 32))) == none

#guard evalInt 64 (.cast .sext (.int 32) (.int 64) (.var "i")) == some (-1)
#guard evalInt 64 (.cast .zext (.int 32) (.int 64) (.var "i")) == some 0xffffffff
#guard evalInt 8 (.cast .trunc (.int 32) (.int 8) (.int 32 0x1234)) == some 0x34
#guard evalInt 32 (.cast .ptrtoint .ptr (.int 32) (.var "a")) == none
#guard evalPtr (.cast .inttoptr (.int 32) .ptr (.int 32 8)) == none
#guard evalPtr (.cast .bitcast .ptr .ptr (.var "a")) == some a
#guard evalInt 32 (.cast .bitcast (.int 32) (.int 32) (.var "i")) == none
#guard evalInt 64 (.cast .sext (.int 8) (.int 64) (.var "i")) == none

-- Only the selected side has to be defined.
#guard evalInt 32 (.select (.int 1 1) (.int 32 5) (.undef (.int 32))) == some 5
#guard evalInt 32 (.select (.int 1 0) (.int 32 5) (.undef (.int 32))) == none
#guard evalInt 32 (.select (.undef (.int 1)) (.int 32 5) (.int 32 6)) == none
#guard evalInt 32 (.select (.int 32 1) (.int 32 5) (.int 32 6)) == none

-- Constants.
#guard evalInt 32 (.zero (.int 32)) == some 0
#guard evalPtr (.zero .ptr) == some .null
#guard (Expr.eval 32 locals (.zero .void)).isNone
#guard evalPtr (.glob "g") == some (.addr (.glob "g") 0)

-- Pointers. Indices are signed.
#guard evalPtr (.gep (.var "a") 4 [(.int 32 3, 8)]) == some (.addr (.obj 0) 36)
#guard evalPtr (.gep (.var "a") 0 [(.var "i", 8)]) == some (.addr (.obj 0) 0)
#guard evalPtr (.gep .null 0 []) == some .null
#guard evalPtr (.gep .null 4 []) == none
#guard evalPtr (.gep (.var "a") (2 ^ 31) []) == none
#guard evalPtr (.gep (.var "a") 0 [(.int 32 2, 4), (.int 32 1, 12)]) == some (.addr (.obj 0) 28)
#guard evalPtr (.gep (.var "a") 0 [(.int 32 3, -4)]) == some (.addr (.obj 0) (-4))
#guard evalPtr (.gep (.var "a") 0 [(.var "a", 4)]) == none
#guard evalBool (.icmp .eq .ptr (.var "a") (.var "b")) == some false
#guard evalBool (.icmp .ne .ptr (.var "a") .null) == some true
#guard evalBool (.icmp .eq .ptr (.var "a") (.gep (.var "a") 4 [])) == some false
#guard evalBool (.icmp .ult .ptr (.var "a") (.gep (.var "a") 4 [])) == some true
#guard evalBool (.icmp .ult .ptr (.var "a") (.var "b")) == none
#guard evalBool (.icmp .eq (.int 32) (.var "a") (.int 32 0)) == none
#guard evalBool (.icmp .eq .ptr .null .null) == some true
#guard evalBool (.icmp .ugt .ptr (.gep (.var "a") 4 []) (.var "a")) == some true
#guard evalBool (.icmp .uge .ptr (.var "a") (.var "a")) == some true
#guard evalBool (.icmp .ule .ptr (.gep (.var "a") 4 []) (.var "a")) == some false
-- Ordered only within a block, at offsets that are not negative.
#guard evalBool (.icmp .ult .ptr .null (.var "a")) == none
#guard evalBool (.icmp .ult .ptr (.gep (.var "a") (-16) []) (.var "a")) == none
#guard evalBool (.icmp .sgt .ptr (.gep (.var "a") 4 []) (.var "a")) == none

-- Aggregates.
#guard evalInt 8 (.extract (.var "s") [1, 1]) == some 2
#guard evalInt 8 (.extract (.var "s") [2]) == none
#guard evalInt 8 (.extract (.insert (.var "s") (.int 8 9) [1, 1]) [1, 1]) == some 9
#guard evalPtr (.extract (.insert (.var "s") (.int 8 9) [1, 1]) [1, 0]) == some a
#guard evalInt 8 (.extract (.zero (.struct [.ptr, .array 3 (.int 8)])) [1, 2]) == some 0
#guard evalInt 8 (.extract (.zero (.struct [.ptr, .array 3 (.int 8)])) [1, 3]) == none
#guard evalInt 8 (.extract (.agg (.struct [.int 32, .int 8]) [.var "i", .int 8 5]) [1]) == some 5
#guard evalInt 8 (.extract (.agg (.struct [.int 32, .int 8]) [.var "i", .undef (.int 8)]) [1]) ==
  none

-- Intrinsics.
#guard evalInt 32 (.intrinsic "umin" (.int 32) [.var "i", .int 32 3]) == some 3
#guard evalInt 32 (.intrinsic "umax" (.int 32) [.var "i", .int 32 3]) == some (-1)
#guard evalInt 32 (.intrinsic "usub.sat" (.int 32) [.int 32 3, .int 32 5]) == some 0
#guard evalInt 32 (.intrinsic "usub.sat" (.int 32) [.int 32 5, .int 32 3]) == some 2
#guard evalInt 32 (.intrinsic "ctpop" (.int 32) [.var "i"]) == some 32
#guard evalBool (.extract (.intrinsic "umul.with.overflow" (.struct [.int 32, .int 1])
  [.var "i", .int 32 2]) [1]) == some true
#guard evalInt 32 (.intrinsic "unknown" (.int 32) []) == none
#guard evalInt 32 (.intrinsic "umin" (.int 32) [.var "i"]) == none
#guard evalInt 32 (.intrinsic "umin" (.int 32) [.var "i", .int 32 3, .int 32 4]) == none
#guard evalInt 32 (.intrinsic "umin" (.int 32) [.int 8 1, .int 8 2]) == none

end Spolean
