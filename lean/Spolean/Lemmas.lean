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

theorem Exec.deterministic {P : Program} {L : Layer} {env : Env L} {m m₁ m₂ : Machine L}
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

end Spolean
