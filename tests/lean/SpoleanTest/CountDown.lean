import SpoleanTest.Gen.Low

/-! The whole way from code to a specification, for `count_down` in
`tests/low/funcs.c`. `tests/run.sh` generates its code and low spec. -/

namespace Spolean.Test
open SpoleanTest.Gen.Code SpoleanTest.Gen.Low

theorem countDown_one (L : Layer) (env : Env) (m : Machine) :
    Fn.«count_down».Returns program L env [.int 1#32] m (some (.int 1#32)) m := by
  apply Exists.intro
  apply Exists.intro
  apply Exists.intro m
  refine ⟨rfl, ?_, by simp⟩
  iterate 4 apply Exec.assign rfl
  apply Exec.loopNext (o₁ := .cont)
  · apply Exec.assign rfl
    apply Exec.ite (b := true) rfl
    iterate 6 apply Exec.assign rfl
    exact .cont
  · exact .inr rfl
  · apply Exec.loopRet
    apply Exec.assign rfl
    apply Exec.ite (b := false) rfl
    exact .ret rfl

/-- Undefined behavior has no execution. -/
example (L : Layer) (env : Env) (m m' : Machine) (l l' : Locals) (o : Res) :
    ¬ Exec program L env [.assign "x" (.bin .udiv {} 32 (.int 32 1) (.int 32 0)), .ret none]
      l m o l' m' := by
  intro h
  cases h with | assign h => cases h

/-- Neither has a loop that does not end. -/
example (L : Layer) (env : Env) (m m' : Machine) (l l' : Locals) (o : Res) :
    ¬ Exec program L env [.loop [.cont]] l m o l' m' := by
  generalize hs : [Stmt.loop [.cont]] = ss
  intro h
  induction h with
  | loopNext _ _ _ _ ih => exact ih hs
  | loopBrk h => cases hs; cases h
  | loopRet h => cases hs; cases h
  | _ => cases hs

/-! ## What it computes -/

/-- The invariant is that `n + steps` is the argument, the rank is `n`. -/
theorem countDown.low_spec {c : Ctx} {m : Machine} {n₀ : BitVec 32}
    (h : n₀.toNat < 2 ^ 31) :
    «count_down».low c n₀ m = some (n₀, m) := by
  suffices hl : ∃ r m', loop («count_down».loop0 c) (n₀, 0#32) m = some (r, m') ∧
      r = .inr n₀ ∧ m' = m by
    obtain ⟨_, _, hr, rfl, rfl⟩ := hl
    simp only [«count_down».low, bind, StateT.bind, hr]; rfl
  refine loop_rule
    (Inv := fun (n, steps) m' => n.toNat + steps.toNat = n₀.toNat ∧ m' = m)
    (rank := fun (n, _) => n.toNat)
    (Post := fun r m' => r = .inr n₀ ∧ m' = m) ?_ ⟨by simp, rfl⟩
  rintro ⟨n, steps⟩ _ ⟨hs, rfl⟩
  have hlt : (0#32).slt n = decide (0 < n.toNat) := by
    simp [BitVec.slt, BitVec.toInt_eq_toNat_cond]; omega
  by_cases hn : 0 < n.toNat
  · have hsub : BinOp.sub.eval { nsw := true } n 1#32 = some (n - 1#32) := by
      simp [BinOp.eval, BinOp.eval.check, BitVec.ssubOverflow, BitVec.toInt_eq_toNat_cond]
      omega
    have hadd : BinOp.add.eval { nsw := true } steps 1#32 = some (steps + 1#32) := by
      simp [BinOp.eval, BinOp.eval.check, BitVec.saddOverflow, BitVec.toInt_eq_toNat_cond]
      omega
    refine ⟨.next (n - 1#32, steps + 1#32), _, ?_, ⟨?_, rfl⟩, ?_⟩
    · simp only [«count_down».loop0, hlt, hn, hsub, hadd]; rfl
    all_goals simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · refine ⟨.ret steps, _, ?_, ?_, rfl⟩
    · simp only [«count_down».loop0, hlt, hn]; rfl
    · congr 1; apply BitVec.eq_of_toNat_eq; omega

/-- For `n ≥ 0`, calling `count_down(n)` returns `n`. -/
theorem countDown_spec (L : Layer) (env : Env) (m : Machine) (n : BitVec 32)
    (h : n.toNat < 2 ^ 31) :
    Fn.«count_down».Returns program L env [.int n] m (some (.int n)) m :=
  by simpa using «count_down».sound (c := ⟨L, env⟩) (countDown.low_spec h)

end Spolean.Test
