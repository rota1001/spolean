namespace Spolean

/-- The CSRs that the code can access. Inline assembly reads and writes them. -/
structure Csr where
  mstatus : BitVec 32 := 0
  mhartid : BitVec 32 := 0
  deriving Repr, DecidableEq, Inhabited

end Spolean
