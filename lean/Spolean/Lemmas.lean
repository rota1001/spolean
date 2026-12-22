import Spolean.Trusted.Semantics

/-! Facts about the definitions. Nothing here changes what a program means. -/

namespace Spolean

namespace Val

@[simp] theorem toBV_int {w : Nat} (v : BitVec w) : (int v).toBV w = some v := by
  simp [toBV]

@[simp] theorem toBool_bool (b : Bool) : (bool b).toBool = some b := by
  cases b <;> rfl

@[simp] theorem toPtr_ptr (p : Ptr) : (ptr p).toPtr = some p := rfl

end Val

namespace Locals

@[simp] theorem set_same (l : Locals) (x : String) (v : Val) : l.set x v x = some v := by
  simp [set]

@[simp] theorem set_other (l : Locals) {x y : String} (v : Val) (h : y ≠ x) :
    l.set x v y = l y := by
  simp [set, h]

end Locals

@[simp] theorem Mem.freeFrom_self (m : Mem) : m.freeFrom m.nextObj = m := by
  cases m with
  | mk cells next =>
    simp only [Mem.freeFrom, Mem.mk.injEq, and_true]
    funext b ofs
    cases b <;> simp; omega

@[simp] theorem Machine.afterCall_self (m : Machine) : m.afterCall m = m := by
  simp [Machine.afterCall]

theorem Exec.deterministic {P : Program} {L : Layer} {env : Env} {m m₁ m₂ : Machine}
    (h₁ : Exec P L env ss l m o₁ l₁ m₁) (h₂ : Exec P L env ss l m o₂ l₂ m₂) :
    o₁ = o₂ ∧ l₁ = l₂ ∧ m₁ = m₂ := by
  induction h₁ generalizing o₂ l₂ m₂ with
  | nil => cases h₂; simp
  | assign he _ ih =>
    cases h₂ with | assign he' h => cases he.symm.trans he'; exact ih h
  | assume _ _ ih => cases h₂ with | assume _ h => exact ih h
  | ite hc _ ih =>
    cases h₂ with | ite hc' h => cases hc.symm.trans hc'; exact ih h
  | loopNext _ ho _ ihb ih =>
    cases h₂ with
    | loopNext hb _ h => obtain ⟨_, rfl, rfl⟩ := ihb hb; exact ih h
    | loopBrk hb _ => have := (ihb hb).1; simp [this] at ho
    | loopRet hb => have := (ihb hb).1; simp [this] at ho
  | loopBrk _ _ ihb ih =>
    cases h₂ with
    | loopNext hb ho _ => have := (ihb hb).1; simp [← this] at ho
    | loopBrk hb h => obtain ⟨_, rfl, rfl⟩ := ihb hb; exact ih h
    | loopRet hb => cases (ihb hb).1
  | loopRet _ ihb =>
    cases h₂ with
    | loopNext hb ho _ => have := (ihb hb).1; simp [← this] at ho
    | loopBrk hb _ => cases (ihb hb).1
    | loopRet hb => exact ihb hb
  | brk => cases h₂; simp
  | cont => cases h₂; simp
  | retVoid => cases h₂; simp
  | ret he => cases h₂ with | ret he' => cases he.symm.trans he'; simp
  | load hp hk hv _ ih =>
    cases h₂ with
    | load hp' hk' hv' h =>
      cases hp.symm.trans hp'; cases hk.symm.trans hk'; cases hv.symm.trans hv'; exact ih h
  | store hp he _ hm _ ih =>
    cases h₂ with
    | store hp' he' _ hm' h =>
      cases hp.symm.trans hp'; cases he.symm.trans he'; cases hm.symm.trans hm'; exact ih h
  | alloca hc _ ih =>
    cases h₂ with | alloca hc' h => cases hc.symm.trans hc'; exact ih h
  | call hf hargs hfn hl _ hx _ ihb ih =>
    cases h₂ with
    | call hf' hargs' hfn' hl' hb' hx' h =>
      cases hf.symm.trans hf'; cases hargs.symm.trans hargs'; cases hfn.symm.trans hfn'
      cases hl.symm.trans hl'
      obtain ⟨ho, rfl, rfl⟩ := ihb hb'
      cases ho; cases hx.symm.trans hx'; exact ih h
    | callPrim hf' _ hfn' _ _ _ _ =>
      cases hf.symm.trans hf'; cases hfn.symm.trans hfn'
  | callPrim hf hargs hfn hp hr hx _ ih =>
    cases h₂ with
    | call hf' _ hfn' _ _ _ _ => cases hf.symm.trans hf'; cases hfn.symm.trans hfn'
    | callPrim hf' hargs' _ hp' hr' hx' h =>
      cases hf.symm.trans hf'; cases hargs.symm.trans hargs'; cases hp.symm.trans hp'
      cases hr.symm.trans hr'; cases hx.symm.trans hx'; exact ih h

theorem Val.toBV_some {v : Val} (h : v.toBV w = some b) : v = .int b := by
  cases v with
  | int v =>
    simp only [Val.toBV] at h
    split at h
    · subst_vars; cases h; rfl
    · cases h
  | _ => simp [Val.toBV] at h

theorem Val.toPtr_some {v : Val} (h : v.toPtr = some p) : v = .ptr p := by
  cases v <;> simp_all [Val.toPtr]

/-- A call of a function has at most one result. -/
theorem Func.Returns.deterministic {P : Program} {L : Layer} {env : Env} {f : Func}
    (h₁ : f.Returns P L env args m r₁ m₁) (h₂ : f.Returns P L env args m r₂ m₂) :
    r₁ = r₂ ∧ m₁ = m₂ := by
  obtain ⟨l, _, _, hl, hx, rfl⟩ := h₁
  obtain ⟨l', _, _, hl', hx', rfl⟩ := h₂
  cases hl.symm.trans hl'
  obtain ⟨ho, -, rfl⟩ := hx.deterministic hx'
  cases ho; exact ⟨rfl, rfl⟩

end Spolean
