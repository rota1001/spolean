import Spolean.Low
import Spolean.Lemmas

namespace Spolean

/-- A loop ends and `Post` holds afterwards, if every iteration keeps `Inv` and
makes `rank` smaller. -/
theorem loop_rule {c : Ctx} {m : Machine} {body : σ → M c (LoopStep σ β ρ)}
    (Inv : σ → Machine → Prop) (rank : σ → Nat) (Post : β ⊕ ρ → Machine → Prop)
    (step : ∀ s m, Inv s m → ∃ o m', body s m = some (o, m') ∧
      match o with
      | .next s' => Inv s' m' ∧ rank s' < rank s
      | .brk b => Post (.inl b) m'
      | .ret r => Post (.inr r) m')
    (hs : Inv s m) : ∃ r m', loop body s m = some (r, m') ∧ Post r m' := by
  induction h : rank s using Nat.strongRecOn generalizing s m with
  | ind n ih =>
    obtain ⟨o, m₁, hb, ho⟩ := step s m hs
    rw [loop]
    simp only [bind, StateT.bind, hb, Option.bind_some]
    cases o with
    | next s' => exact ih _ (h ▸ ho.2) ho.1 rfl
    | brk b => exact ⟨_, _, rfl, ho⟩
    | ret r => exact ⟨_, _, rfl, ho⟩

/-- `loop` that stops with `none` after `n` iterations. Only used in proofs. -/
private def loopN {c : Ctx} (body : σ → M c (LoopStep σ β ρ)) : Nat → σ → M c (β ⊕ ρ)
  | 0, _ => failure
  | n + 1, s => do
    match ← body s with
    | .next s => loopN body n s
    | .brk b => return .inl b
    | .ret r => return .inr r

open Lean.Order in
/-- A result of `loop` is a result of `loopN` for some `n`. -/
private theorem loop_loopN {c : Ctx} (body : σ → M c (LoopStep σ β ρ)) :
    ∀ s m r, loop body s m = some r → ∃ n, loopN body n s m = some r := by
  apply loop.fixpoint_induct body
    (motive := fun f => ∀ s m r, f s m = some r → ∃ n, loopN body n s m = some r)
  · have h := fun (s : σ) (m : Machine) => @admissible_apply σ (fun _ => M c (β ⊕ ρ)) _
      (fun s x => ∀ r, x m = some r → ∃ n, loopN body n s m = some r) s
      (admissible_apply (β := fun _ => Option ((β ⊕ ρ) × Machine))
        (fun m x => ∀ r, x = some r → ∃ n, loopN body n s m = some r) m
        (admissible_flatOrder _ (by intro r h; cases h)))
    exact admissible_pi _ fun s => admissible_pi _ fun m => h s m
  · intro f ih s m r h
    simp only [bind, StateT.bind] at h
    cases hb : body s m with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨o, m₁⟩ := p
      simp only [hb, Option.bind_some] at h
      cases o with
      | next s' =>
        obtain ⟨n, hn⟩ := ih s' m₁ r h
        exact ⟨n + 1, by simpa [loopN, bind, StateT.bind, hb] using hn⟩
      | brk b => exact ⟨1, by simpa [loopN, bind, StateT.bind, hb] using h⟩
      | ret r' => exact ⟨1, by simpa [loopN, bind, StateT.bind, hb] using h⟩

theorem bind_eq {c : Ctx} {x : M c α} {f : α → M c β} {m : Machine} {r : β × Machine}
    (h : (x >>= f) m = some r) :
    ∃ a m₁, x m = some (a, m₁) ∧ f a m₁ = some r := by
  simp only [bind, StateT.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, m₁⟩, h₁, h₂⟩ := h
  exact ⟨a, m₁, h₁, h₂⟩

/-! One rule for each kind of statement. -/

namespace Sound

variable {P : Program} {c : Ctx}

/-- An assignment of a value that is always defined. -/
theorem assign {k : M c α} (he : e.eval P.ptrBits l = some v)
    (h : Sound P c ss (l.set x v) k Q) : Sound P c (.assign x e :: ss) l k Q := by
  intro m a m' hk
  obtain ⟨o, l', hx, hq⟩ := h m a m' hk
  exact ⟨o, l', .assign he hx, hq⟩

/-- An assignment of a value that may be undefined. -/
theorem assignOpt {o : Option α} {k : α → M c β} {toVal : α → Val}
    (he : ∀ a, o = some a → e.eval P.ptrBits l = some (toVal a))
    (h : ∀ a, Sound P c ss (l.set x (toVal a)) (k a) Q) :
    Sound P c (.assign x e :: ss) l (liftM o >>= k) Q := by
  cases o with
  | none => intro _ _ _ hk; cases hk
  | some a => exact assign (he a rfl) (h a)

/-- `assignOpt` when the value is returned right away: Lean writes
`do let a ← o; return a` as `o`. -/
theorem assignOptRet {o : Option α} {toVal : α → Val}
    (he : ∀ a, o = some a → e.eval P.ptrBits l = some (toVal a))
    (h : ∀ a, Sound P c ss (l.set x (toVal a)) (pure a) Q) :
    Sound P c (.assign x e :: ss) l (liftM o) Q := by
  simpa using assignOpt (k := pure) he h

theorem ite {b : BitVec 1} (he : e.eval P.ptrBits l = some (.int b))
    (ht : Sound P c (thn ++ ss) l x Q) (hf : Sound P c (els ++ ss) l y Q) :
    Sound P c (.ite e thn els :: ss) l (if b = 1#1 then x else y) Q := by
  intro m a m' hk
  have hb : (e.eval P.ptrBits l).bind Val.toBool = some (b == 1#1) := by
    simp [he, Val.toBool]
  split at hk
  · obtain ⟨o, l', hx, hq⟩ := ht m a m' hk
    exact ⟨o, l', .ite hb (by simp [*]), hq⟩
  · obtain ⟨o, l', hx, hq⟩ := hf m a m' hk
    exact ⟨o, l', .ite hb (by simp [*]), hq⟩

/-- A low spec without a result says nothing. -/
theorem fail : Sound P c ss l (failure : M c α) Q := by
  intro _ _ _ hk; cases hk

theorem nil (h : Q a .normal l) : Sound P c [] l (pure a) Q := by
  intro m _ _ hk; cases hk
  exact ⟨_, _, .nil, h⟩

/-- Undefined unless the condition is true. -/
theorem assume {b : BitVec 1} {k : M c α} (he : e.eval P.ptrBits l = some (.int b))
    (h : Sound P c ss l k Q) :
    Sound P c (.assume e :: ss) l (if b = 1#1 then k else failure) Q := by
  intro m a m' hk
  split at hk
  · obtain ⟨o, l', hx, hq⟩ := h m a m' hk
    exact ⟨o, l', .assume (by simp [*, Val.toBool]) hx, hq⟩
  · cases hk

theorem brk (h : Q a .brk l) : Sound P c (.brk :: ss) l (pure a) Q := by
  intro m _ _ hk; cases hk
  exact ⟨_, _, .brk, h⟩

theorem cont (h : Q a .cont l) : Sound P c (.cont :: ss) l (pure a) Q := by
  intro m _ _ hk; cases hk
  exact ⟨_, _, .cont, h⟩

theorem ret (he : e.eval P.ptrBits l = some v) (h : Q a (.ret (some v)) l) :
    Sound P c (.ret (some e) :: ss) l (pure a) Q := by
  intro m _ _ hk; cases hk
  exact ⟨_, _, .ret he, h⟩

theorem retVoid (h : Q a (.ret none) l) : Sound P c (.ret none :: ss) l (pure a) Q := by
  intro m _ _ hk; cases hk
  exact ⟨_, _, .retVoid, h⟩

private theorem loopN_sound {f : σ → M c (LoopStep σ β ρ)} {k : β ⊕ ρ → M c α}
    (Γ : σ → Locals → Prop) (B : β → Locals → Prop) (toRet : ρ → Option Val)
    (hs : Γ s l)
    (hbody : ∀ s l, Γ s l → Sound P c body l (f s) (LoopPost Γ B toRet))
    (hbrk : ∀ b l, B b l → Sound P c ss l (k (.inl b)) Q)
    (hret : ∀ r l m a m', k (.inr r) m = some (a, m') → m' = m ∧ Q a (.ret (toRet r)) l) :
    Sound P c (.loop body :: ss) l (loopN f n s >>= k) Q := by
  induction n generalizing s l with
  | zero => intro _ _ _ hk; cases hk
  | succ n ih =>
    intro m a m' hk
    simp only [loopN, bind_assoc] at hk
    obtain ⟨o, m₁, h₁, h₂⟩ := bind_eq hk
    obtain ⟨o', l₁, hx, hq⟩ := hbody s l hs _ _ _ h₁
    cases o with
    | next s =>
      obtain ⟨o, l', hy, hq'⟩ := ih hq.2 _ _ _ h₂
      exact ⟨o, l', .loopNext hx hq.1 hy, hq'⟩
    | brk b =>
      cases hq.1
      obtain ⟨o, l', hy, hq'⟩ := hbrk b l₁ hq.2 _ _ _ h₂
      exact ⟨o, l', .loopBrk hx hy, hq'⟩
    | ret r =>
      cases hq
      obtain ⟨rfl, hq'⟩ := hret r l₁ _ _ _ h₂
      exact ⟨_, l₁, .loopRet hx, hq'⟩

theorem loop {f : σ → M c (LoopStep σ β ρ)} {k : β ⊕ ρ → M c α}
    (Γ : σ → Locals → Prop) (B : β → Locals → Prop) (toRet : ρ → Option Val)
    (hs : Γ s l)
    (hbody : ∀ s l, Γ s l → Sound P c body l (f s) (LoopPost Γ B toRet))
    (hbrk : ∀ b l, B b l → Sound P c ss l (k (.inl b)) Q)
    (hret : ∀ r l m a m', k (.inr r) m = some (a, m') → m' = m ∧ Q a (.ret (toRet r)) l) :
    Sound P c (.loop body :: ss) l (Spolean.loop f s >>= k) Q := by
  intro m a m' hk
  obtain ⟨r, m₁, h₁, h₂⟩ := bind_eq hk
  obtain ⟨n, hn⟩ := loop_loopN f s m _ h₁
  refine loopN_sound (n := n) Γ B toRet hs hbody hbrk hret m a m' ?_
  simp only [bind, StateT.bind, hn, Option.bind_some]
  exact h₂

/-- Lean writes `do let a ← x; return a` as `x`. -/
theorem bind_pure {x : M c α} (h : Sound P c ss l (x >>= pure) Q) : Sound P c ss l x Q := by
  simpa using h

theorem loadInt {k : BitVec w → M c α} (hp : p.eval P.ptrBits l = some (.ptr a))
    (h : ∀ b, Sound P c ss (l.set x (.int b)) (k b) Q) :
    Sound P c (.load x (.int w) p false :: ss) l (Spolean.loadInt w a >>= k) Q := by
  intro m r m' hk
  obtain ⟨b, m₁, h₁, h₂⟩ := bind_eq hk
  simp only [Spolean.loadInt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨v, hv, b', hb, rfl, rfl⟩ := h₁
  cases Val.toBV_some hb
  obtain ⟨o, l', hx, hq⟩ := h b' m r m' h₂
  exact ⟨o, l', .load hp rfl hv hx, hq⟩

theorem loadPtr {k : Ptr → M c α} (hp : p.eval P.ptrBits l = some (.ptr a))
    (h : ∀ q, Sound P c ss (l.set x (.ptr q)) (k q) Q) :
    Sound P c (.load x .ptr p false :: ss) l (Spolean.loadPtr a >>= k) Q := by
  intro m r m' hk
  obtain ⟨q, m₁, h₁, h₂⟩ := bind_eq hk
  simp only [Spolean.loadPtr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨v, hv, q', hq, rfl, rfl⟩ := h₁
  cases Val.toPtr_some hq
  obtain ⟨o, l', hx, hq⟩ := h q' m r m' h₂
  exact ⟨o, l', .load hp rfl hv hx, hq⟩

theorem store {k : M c α} (hp : p.eval P.ptrBits l = some (.ptr a))
    (he : e.eval P.ptrBits l = some v) (hk : v.kind = t.kind) (h : Sound P c ss l k Q) :
    Sound P c (.store t p e false :: ss) l (Spolean.store v a >>= fun _ => k) Q := by
  intro m r m' hx
  obtain ⟨_, m₁, h₁, h₂⟩ := bind_eq hx
  simp only [Spolean.store, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨mem, hm, -, rfl⟩ := h₁
  obtain ⟨o, l', hx, hq⟩ := h _ r m' h₂
  exact ⟨o, l', .store hp he hk hm hx, hq⟩

theorem alloca {k : Ptr → M c α} (h : ∀ q, Sound P c ss (l.set x (.ptr q)) (k q) Q) :
    Sound P c (.alloca x t size :: ss) l (Spolean.alloca P.ptrBits t size >>= k) Q := by
  intro m r m' hx
  obtain ⟨q, m₁, h₁, h₂⟩ := bind_eq hx
  simp only [Spolean.alloca, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨cells, hc, rfl, rfl⟩ := h₁
  obtain ⟨o, l', hx, hq⟩ := h _ _ r m' h₂
  exact ⟨o, l', .alloca hc hx, hq⟩

/-- A call that stores the result. `hs` is the theorem `sound` of the callee. -/
theorem call {fn : Func} {x : M c α} {k : α → M c β} {toVal : α → Val} (name : String)
    (hs : ∀ m a m', x m = some (a, m') →
      fn.Returns P c.L c.env vs m (some (toVal a)) (m.afterCall m'))
    (hf : f.eval P.ptrBits l = some (.ptr (.addr (.glob name) 0)))
    (hfn : P.func? name = some fn) (ha : Expr.evalList P.ptrBits l args = some vs)
    (h : ∀ a, Sound P c ss (l.set y (toVal a)) (k a) Q) :
    Sound P c (.call (some y) f args :: ss) l (Spolean.call x >>= k) Q := by
  intro m r m' hx
  obtain ⟨a, m₁, h₁, h₂⟩ := bind_eq hx
  simp only [Spolean.call, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨⟨a', m₂⟩, hx₂, rfl, rfl⟩ := h₁
  obtain ⟨l₀, l₁, m₃, hl, hb, he⟩ := hs m a' m₂ hx₂
  obtain ⟨o, l', hx, hq⟩ := h a' _ r m' h₂
  exact ⟨o, l', .call hf ha hfn hl hb rfl (he ▸ hx), hq⟩

/-- A call that drops the result. -/
theorem callDrop {fn : Func} {x : M c α} {k : α → M c β} {toRet : α → Option Val}
    (name : String)
    (hs : ∀ m a m', x m = some (a, m') → fn.Returns P c.L c.env vs m (toRet a) (m.afterCall m'))
    (hf : f.eval P.ptrBits l = some (.ptr (.addr (.glob name) 0)))
    (hfn : P.func? name = some fn) (ha : Expr.evalList P.ptrBits l args = some vs)
    (h : ∀ a, Sound P c ss l (k a) Q) :
    Sound P c (.call none f args :: ss) l (Spolean.call x >>= k) Q := by
  intro m r m' hx
  obtain ⟨a, m₁, h₁, h₂⟩ := bind_eq hx
  simp only [Spolean.call, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨⟨a', m₂⟩, hx₂, rfl, rfl⟩ := h₁
  obtain ⟨l₀, l₁, m₃, hl, hb, he⟩ := hs m a' m₂ hx₂
  obtain ⟨o, l', hx, hq⟩ := h a' _ r m' h₂
  exact ⟨o, l', .call hf ha hfn hl hb rfl (he ▸ hx), hq⟩

/-- What the low spec of a function computes, the function returns. -/
theorem returns {f : Func} {x : M c α} {m m' : Machine} (toRet : α → Option Val)
    (hl : Locals.ofArgs f.params args = some l)
    (hs : Sound P c f.body l x fun a o _ => o = .ret (toRet a))
    (h : x m = some (a, m')) : f.Returns P c.L c.env args m (toRet a) (m.afterCall m') := by
  obtain ⟨_, l', hx, rfl⟩ := hs m a m' h
  exact ⟨l, l', m', hl, hx, rfl⟩

end Sound

/-- For `select`. -/
theorem ite_some_int {p : Prop} [Decidable p] {w : Nat} (a b : BitVec w) :
    (if p then some (Val.int a) else some (Val.int b)) = some (.int (if p then a else b)) := by
  split <;> rfl

/-- For `select` of pointers. -/
theorem ite_some_ptr {p : Prop} [Decidable p] (a b : Ptr) :
    (if p then some (Val.ptr a) else some (Val.ptr b)) = some (.ptr (if p then a else b)) := by
  split <;> rfl

/-- For an offset from a known block. -/
theorem Ptr.add_addr : Ptr.add w (.addr b o) n =
    if -2 ^ (w - 1) ≤ o + n ∧ o + n < 2 ^ (w - 1) then some (.addr b (o + n)) else none := rfl

/-- `Option.bind_some` is proved by `rfl`, so `simp` uses it by unfolding, and
the kernel then computes large constants. `simp` rewrites with this one. -/
theorem Option.bind_some' (a : α) (f : α → Option β) : (some a).bind f = f a := by
  rw [Option.bind]

/-- Proves that an expression has a value. -/
macro "low_eval" : tactic =>
  `(tactic| simp [-Option.bind_some, Option.bind_some', Expr.eval, Expr.evalList, Expr.evalOffset, Locals.set, Val.bool, Val.toBool,
    Val.toPtr, Pred.cmpInt, Pred.cmpPtr, CastOp.eval, Ptr.add_addr,
    ite_some_int, ite_some_ptr, *])

/-- `low_eval` for an expression that may be undefined; `h` says that the low
spec has the value. -/
macro "low_eval" " at " h:ident : tactic =>
  `(tactic| (simp (failIfUnchanged := false) [Ptr.add_addr] at $h:ident; low_eval))

end Spolean
