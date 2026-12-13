import HoTTLeanTest.hott0

/-!
# Fundamental Group of the Circle `π₁(S¹) ≃ ℤ` in `HoTT0`

Develops the synthetic encode–decode proof of `π₁(S¹) ≃ ℤ` inside `HoTT0` using:
* Native `Empty`, `Unit`, `Bool`, and `Nat` (M2.1 + M2.2) to define `ZInt := Bool × Nat`
  and prove `ZInt_isSet : isSet₀ ZInt` with zero extra axioms.
* Set-level univalence `setUv₀₀` on `ZInt` to construct `ua_succZ : Identity Type ZInt ZInt`.
* Axiomatized 1-truncated circle `S1 : Type 1` (`S1.base`, `S1.loop`, `S1.rec₁`, `S1.rec₁_base`,
  `S1.rec₁_loop`, `S1.ind₁`, `S1.ind₁_base`) and `funext₀₁`.
-/

noncomputable section

namespace HoTT0

/-! ## Path algebra helpers at levels 0 and 1 -/

hott0 def trans₀ {A : Type} {a b c : A} (p : Identity a b) (q : Identity b c) : Identity a c :=
  q.rec p

hott0 def symm₀ {A : Type} {a b : A} (p : Identity a b) : Identity b a :=
  p.rec .rfl₀

hott0 def ap₀ {A B : Type} (f : A → B) {a b : A} (p : Identity a b) : Identity (f a) (f b) :=
  p.rec .rfl₀

hott0 def trans₁ {A : Type 1} {a b c : A} (p : Identity a b) (q : Identity b c) : Identity a c :=
  q.rec p

hott0 def symm₁ {A : Type 1} {a b : A} (p : Identity a b) : Identity b a :=
  p.rec .rfl₁

hott0 def ap₁ {A B : Type 1} (f : A → B) {a b : A} (p : Identity a b) : Identity (f a) (f b) :=
  p.rec .rfl₁

hott0 def ap₁₀ {A : Type 1} {B : Type} (f : A → B) {a b : A} (p : Identity a b) : Identity (f a) (f b) :=
  p.rec .rfl₀

hott0 def ap₀₁ {A : Type} {B : Type 1} (f : A → B) {a b : A} (p : Identity a b) : Identity (f a) (f b) :=
  p.rec .rfl₁

hott0 def transport₁ {A : Type 1} (P : A → Type 1) {a b : A} (p : Identity a b) (x : P a) : P b :=
  p.rec x

hott0 def transport₁₀ {A : Type 1} (P : A → Type) {a b : A} (p : Identity a b) (x : P a) : P b :=
  p.rec x

hott0 def trans₁_rfl_left {A : Type 1} {a b : A} (p : Identity a b) :
    Identity (trans₁ .rfl₁ p) p :=
  p.rec .rfl₁

hott0 def trans₁_symm_left {A : Type 1} {a b : A} (p : Identity a b) :
    Identity (trans₁ (symm₁ p) p) .rfl₁ :=
  p.rec .rfl₁

hott0 def trans₁_symm_right {A : Type 1} {a b : A} (p : Identity a b) :
    Identity (trans₁ p (symm₁ p)) .rfl₁ :=
  p.rec .rfl₁

hott0 def trans₁_cancel_symm_right {A : Type 1} {a b c : A}
    (q : Identity a b) (p : Identity c b) :
    Identity (trans₁ (trans₁ q (symm₁ p)) p) q :=
  p.rec (motive := fun b' p' => ∀ (q' : Identity a b'), Identity (trans₁ (trans₁ q' (symm₁ p')) p') q')
    (fun _ => .rfl₁) q

hott0 def transport₀_trans₁ {A B C : Type} (p : Identity A B) (q : Identity B C) (x : A) :
    Identity (transport₀ (trans₁ p q) x) (transport₀ q (transport₀ p x)) :=
  q.rec .rfl₀

hott0 def transport₀_symm_left {A B : Type} (p : Identity A B) (x : A) :
    Identity (transport₀ (symm₁ p) (transport₀ p x)) x :=
  p.rec .rfl₀

hott0 def transport₀_symm_right {A B : Type} (p : Identity A B) (y : B) :
    Identity (transport₀ p (transport₀ (symm₁ p) y)) y :=
  p.rec (motive := fun B' p' => ∀ (y' : B'), Identity (transport₀ p' (transport₀ (symm₁ p') y')) y')
    (fun _ => .rfl₀) y

hott0 def transport₁₀_trans₁ {A : Type 1} (P : A → Type) {a b c : A}
    (p : Identity a b) (q : Identity b c) (x : P a) :
    Identity (transport₁₀ P (trans₁ p q) x) (transport₁₀ P q (transport₁₀ P p x)) :=
  q.rec .rfl₀

hott0 def transport₁₀_ap₁ {A : Type 1} (P : A → Type) {a b : A} (p : Identity a b) (x : P a) :
    Identity (transport₁₀ P p x) (transport₀ (ap₁ P p) x) :=
  p.rec .rfl₀

hott0 def transport₁_arrow {A : Type 1} (P : A → Type) (Q : A → Type 1) {a b : A}
    (p : Identity a b) (f : P a → Q a) (y : P b) :
    Identity (transport₁ (fun x => P x → Q x) p f y)
      (transport₁ Q p (f (transport₁₀ P (symm₁ p) y))) :=
  p.rec (motive := fun b' p' => ∀ (y' : P b'),
    Identity (transport₁ (fun x => P x → Q x) p' f y')
      (transport₁ Q p' (f (transport₁₀ P (symm₁ p') y'))))
    (fun _ => .rfl₁) y

hott0 def transport₁_id_right {A : Type 1} {a b c : A}
    (p : Identity b c) (q : Identity a b) :
    Identity (transport₁ (fun x => Identity a x) p q) (trans₁ q p) :=
  p.rec .rfl₁

/-! ## `Bool_isSet`, `Nat_isSet`, `ZInt := Bool × Nat`, and `ZInt_isSet` -/

hott0 def Unit_isProp : isProp₀ Unit :=
  fun a b =>
    PUnit.rec (motive := fun x => Identity x b)
      (PUnit.rec (motive := fun y => Identity Unit.unit y) .rfl₀ b) a

hott0 def Empty_isProp : isProp₀ Empty :=
  fun a _ => Empty.rec (fun _ => Identity a _) a

hott0 def codeBool (b₁ b₂ : Bool) : Type :=
  Bool.rec (motive := fun _ => Type)
    (Bool.rec (motive := fun _ => Type) Unit Empty b₂)
    (Bool.rec (motive := fun _ => Type) Empty Unit b₂)
    b₁

hott0 def codeBool_rfl (b : Bool) : codeBool b b :=
  Bool.rec (motive := fun x => codeBool x x) Unit.unit Unit.unit b

hott0 def codeBool_isProp (b₁ b₂ : Bool) : isProp₀ (codeBool b₁ b₂) :=
  Bool.rec (motive := fun x => isProp₀ (codeBool x b₂))
    (Bool.rec (motive := fun y => isProp₀ (codeBool false y)) Unit_isProp Empty_isProp b₂)
    (Bool.rec (motive := fun y => isProp₀ (codeBool true y)) Empty_isProp Unit_isProp b₂)
    b₁

hott0 def encodeBool {b₁ b₂ : Bool} (p : Identity b₁ b₂) : codeBool b₁ b₂ :=
  p.rec (codeBool_rfl b₁)

hott0 def decodeBool (b₁ b₂ : Bool) : codeBool b₁ b₂ → Identity b₁ b₂ :=
  Bool.rec (motive := fun x => codeBool x b₂ → Identity x b₂)
    (Bool.rec (motive := fun y => codeBool false y → Identity false y)
      (fun _ => .rfl₀) (fun e => Empty.rec (fun _ => Identity false true) e) b₂)
    (Bool.rec (motive := fun y => codeBool true y → Identity true y)
      (fun e => Empty.rec (fun _ => Identity true false) e) (fun _ => .rfl₀) b₂)
    b₁

hott0 def decodeBool_encodeBool {b₁ b₂ : Bool} (p : Identity b₁ b₂) :
    Identity (decodeBool b₁ b₂ (encodeBool p)) p :=
  p.rec (Bool.rec (motive := fun x => Identity (decodeBool x x (codeBool_rfl x)) .rfl₀)
    .rfl₀ .rfl₀ b₁)

hott0 def Bool_isSet : isSet₀ Bool :=
  fun b₁ b₂ p q =>
    trans₀ (symm₀ (decodeBool_encodeBool p))
      (trans₀ (ap₀ (decodeBool b₁ b₂) (codeBool_isProp b₁ b₂ (encodeBool p) (encodeBool q)))
        (decodeBool_encodeBool q))

hott0 def codeNat (m : Nat) : Nat → Type :=
  Nat.rec (motive := fun _ => Nat → Type)
    (fun n => Nat.rec (motive := fun _ => Type) Unit (fun _ _ => Empty) n)
    (fun _ ih n => Nat.rec (motive := fun _ => Type) Empty (fun k _ => ih k) n)
    m

hott0 def codeNat_rfl (m : Nat) : codeNat m m :=
  Nat.rec (motive := fun k => codeNat k k) Unit.unit (fun _ ih => ih) m

hott0 def codeNat_isProp (m : Nat) : ∀ (n : Nat), isProp₀ (codeNat m n) :=
  Nat.rec (motive := fun k => ∀ (n : Nat), isProp₀ (codeNat k n))
    (fun n => Nat.rec (motive := fun j => isProp₀ (codeNat 0 j))
      Unit_isProp (fun _ _ => Empty_isProp) n)
    (fun _ ih n => Nat.rec (motive := fun j => isProp₀ (codeNat (Nat.succ _) j))
      Empty_isProp (fun j _ => ih j) n)
    m

hott0 def encodeNat {m n : Nat} (p : Identity m n) : codeNat m n :=
  p.rec (codeNat_rfl m)

hott0 def decodeNat (m : Nat) : ∀ (n : Nat), codeNat m n → Identity m n :=
  Nat.rec (motive := fun k => ∀ (n : Nat), codeNat k n → Identity k n)
    (fun n => Nat.rec (motive := fun j => codeNat 0 j → Identity 0 j)
      (fun _ => .rfl₀)
      (fun j _ e => Empty.rec (fun _ => Identity 0 (Nat.succ j)) e) n)
    (fun k ih n => Nat.rec (motive := fun j => codeNat (Nat.succ k) j → Identity (Nat.succ k) j)
      (fun e => Empty.rec (fun _ => Identity (Nat.succ k) 0) e)
      (fun j _ c => ap₀ (fun x => Nat.succ x) (ih j c)) n)
    m

hott0 def decodeNat_rfl (m : Nat) : Identity (decodeNat m m (codeNat_rfl m)) .rfl₀ :=
  Nat.rec (motive := fun k => Identity (decodeNat k k (codeNat_rfl k)) .rfl₀)
    .rfl₀
    (fun _ ih => ap₀ (fun p => ap₀ (fun x => Nat.succ x) p) ih)
    m

hott0 def decodeNat_encodeNat {m n : Nat} (p : Identity m n) :
    Identity (decodeNat m n (encodeNat p)) p :=
  p.rec (decodeNat_rfl m)

hott0 def Nat_isSet : isSet₀ Nat :=
  fun m n p q =>
    trans₀ (symm₀ (decodeNat_encodeNat p))
      (trans₀ (ap₀ (decodeNat m n) (codeNat_isProp m n (encodeNat p) (encodeNat q)))
        (decodeNat_encodeNat q))

hott0 def prodEq {A B : Type} {x y : (_ : A) × B}
    (p : Identity x.1 y.1) (q : Identity x.2 y.2) : Identity x y :=
  p.rec (motive := fun a _ => ∀ (b : B), Identity x.2 b → @Identity ((_ : A) × B) ⟨x.1, x.2⟩ ⟨a, b⟩)
    (fun _b q => q.rec (motive := fun b' _ => @Identity ((_ : A) × B) ⟨x.1, x.2⟩ ⟨x.1, b'⟩) .rfl₀)
    y.2 q

hott0 def prodEq_eta {A B : Type} {x y : (_ : A) × B} (r : Identity x y) :
    Identity (prodEq (ap₀ (fun w => w.1) r) (ap₀ (fun w => w.2) r)) r :=
  r.rec .rfl₀

hott0 def isProp_of_retract {A B : Type} (e : A → B) (d : B → A)
    (sec : ∀ (a : A), Identity (d (e a)) a) (hB : isProp₀ B) : isProp₀ A :=
  fun a₁ a₂ => trans₀ (symm₀ (sec a₁)) (trans₀ (ap₀ d (hB (e a₁) (e a₂))) (sec a₂))

hott0 def prod_isProp {A B : Type} (hA : isProp₀ A) (hB : isProp₀ B) : isProp₀ ((_ : A) × B) :=
  fun x y => prodEq (hA x.1 y.1) (hB x.2 y.2)

hott0 def Prod_isSet {A B : Type} (hA : isSet₀ A) (hB : isSet₀ B) : isSet₀ ((_ : A) × B) :=
  fun x y =>
    isProp_of_retract
      (fun r => ⟨ap₀ (fun w => w.1) r, ap₀ (fun w => w.2) r⟩)
      (fun pq => prodEq pq.1 pq.2)
      prodEq_eta
      (prod_isProp (hA x.1 y.1) (hB x.2 y.2))

hott0
  /-- Synthetic integers `ZInt := Bool × Nat`: `⟨true, n⟩ = +n`, `⟨false, n⟩ = -(n + 1)`. -/
  def ZInt : Type := (_ : Bool) × Nat

hott0 def ZInt_isSet : isSet₀ ZInt :=
  Prod_isSet Bool_isSet Nat_isSet

hott0 def zZero : ZInt := ⟨true, 0⟩

hott0 def succZ (z : ZInt) : ZInt :=
  Bool.rec (motive := fun _ => Nat → ZInt)
    (fun n => Nat.casesOn (motive := fun _ => ZInt) n ⟨true, 0⟩ (fun k => ⟨false, k⟩))
    (fun n => ⟨true, Nat.succ n⟩)
    z.1 z.2

hott0 def predZ (z : ZInt) : ZInt :=
  Bool.rec (motive := fun _ => Nat → ZInt)
    (fun n => ⟨false, Nat.succ n⟩)
    (fun n => Nat.casesOn (motive := fun _ => ZInt) n ⟨false, 0⟩ (fun k => ⟨true, k⟩))
    z.1 z.2

hott0 def predZ_succZ (z : ZInt) : Identity (predZ (succZ z)) z :=
  Bool.rec (motive := fun b => ∀ (n : Nat), Identity (predZ (succZ ⟨b, n⟩)) ⟨b, n⟩)
    (fun n => Nat.casesOn (motive := fun k => Identity (predZ (succZ ⟨false, k⟩)) ⟨false, k⟩)
      n .rfl₀ (fun _ => .rfl₀))
    (fun _ => .rfl₀)
    z.1 z.2

hott0 def succZ_predZ (z : ZInt) : Identity (succZ (predZ z)) z :=
  Bool.rec (motive := fun b => ∀ (n : Nat), Identity (succZ (predZ ⟨b, n⟩)) ⟨b, n⟩)
    (fun _ => .rfl₀)
    (fun n => Nat.casesOn (motive := fun k => Identity (succZ (predZ ⟨true, k⟩)) ⟨true, k⟩)
      n .rfl₀ (fun _ => .rfl₀))
    z.1 z.2

hott0 def succZ_equiv : Σ (f : ZInt → ZInt), isEquiv₀₀ f :=
  ⟨fun z => succZ z, fun z => predZ z, fun z => predZ z,
   fun z => predZ_succZ z, fun z => succZ_predZ z⟩

section EncodeDecode
set_option maxHeartbeats 1500000

hott0 def ua_of_equiv {A B : Type} (uv : isEquiv₁₀ (@Identity.toEquiv₀₀ A B))
    (e : Σ (f : A → B), isEquiv₀₀ f) : Identity A B :=
  uv.2.1 e

hott0 def transport_ua_of_equiv {A B : Type} (uv : isEquiv₁₀ (@Identity.toEquiv₀₀ A B))
    (e : Σ (f : A → B), isEquiv₀₀ f) (a : A) :
    Identity (transport₀ (ua_of_equiv uv e) a) (e.1 a) :=
  (uv.2.2.2 e).rec
    (motive := fun e' _ => Identity (transport₀ (ua_of_equiv uv e) a) (e'.1 a))
    .rfl₀

hott0 def ua_succZ : Identity ZInt ZInt :=
  ua_of_equiv (setUv₀₀ ZInt_isSet ZInt_isSet) succZ_equiv

hott0 def transport_ua_succZ (z : ZInt) : Identity (transport₀ ua_succZ z) (succZ z) :=
  transport_ua_of_equiv (setUv₀₀ ZInt_isSet ZInt_isSet) succZ_equiv z

/-! ## Level-1 Function Extensionality and 1-Truncated Circle `S1` Axioms -/

hott0 axiom funext₀₁ {A : Type} {B : A → Type 1} (f g : (a : A) → B a) :
  (∀ (a : A), Identity (f a) (g a)) → Identity f g

hott0 axiom S1 : Type 1
hott0 axiom S1.base : S1
hott0 axiom S1.loop : Identity S1.base S1.base

hott0 axiom S1.rec₁ (A : Type 1) (b : A) (l : Identity b b) : S1 → A
hott0 axiom S1.rec₁_base (A : Type 1) (b : A) (l : Identity b b) :
  Identity (S1.rec₁ A b l S1.base) b
hott0 axiom S1.rec₁_loop (A : Type 1) (b : A) (l : Identity b b) :
  Identity
    (trans₁ (symm₁ (S1.rec₁_base A b l)) (trans₁ (ap₁ (S1.rec₁ A b l) S1.loop) (S1.rec₁_base A b l)))
    l

hott0 axiom S1.ind₁ (P : S1 → Type 1) (b : P S1.base) (l : Identity (transport₁ P S1.loop b) b)
  (x : S1) : P x
hott0 axiom S1.ind₁_base (P : S1 → Type 1) (b : P S1.base) (l : Identity (transport₁ P S1.loop b) b) :
  Identity (S1.ind₁ P b l S1.base) b

/-! ## Encode–Decode Proof of `π₁(S¹) ≃ ℤ` -/

hott0 def codeGen (u : Identity ZInt ZInt) : S1 → Type :=
  S1.rec₁ Type ZInt u

hott0 def codeGen_base (u : Identity ZInt ZInt) : Identity (codeGen u S1.base) ZInt :=
  S1.rec₁_base Type ZInt u

hott0 def codeGen_loop (u : Identity ZInt ZInt) :
    Identity (trans₁ (symm₁ (codeGen_base u)) (trans₁ (ap₁ (codeGen u) S1.loop) (codeGen_base u))) u :=
  S1.rec₁_loop Type ZInt u

hott0 def transport_conj {A B : Type} (e : Identity A B) (p : Identity A A) (q : Identity B B)
    (h : Identity (trans₁ (symm₁ e) (trans₁ p e)) q) (b : B) :
    Identity (transport₀ e (transport₀ p (transport₀ (symm₁ e) b))) (transport₀ q b) :=
  h.rec (motive := fun q' _ =>
    Identity (transport₀ e (transport₀ p (transport₀ (symm₁ e) b))) (transport₀ q' b))
    (e.rec (motive := fun B' e' => ∀ (p' : Identity A A) (b' : B'),
      Identity (transport₀ e' (transport₀ p' (transport₀ (symm₁ e') b')))
        (transport₀ (trans₁ (symm₁ e') (trans₁ p' e')) b'))
      (fun p' b' => p'.rec (motive := fun _A' p'' =>
        Identity (transport₀ p'' b') (transport₀ (trans₁ .rfl₁ (trans₁ p'' .rfl₁)) b')) .rfl₀)
      p b)

hott0 def transport_inv_cancel {X : Type 1} (F : X → Type) {x y : X} (p : Identity x y)
    {B : Type} (e : Identity (F x) B) (e' : Identity (F y) B) (b : B) :
    Identity
      (transport₀ e (transport₁₀ F (symm₁ p) (transport₀ (symm₁ e')
        (transport₀ e' (transport₁₀ F p (transport₀ (symm₁ e) b))))))
      b :=
  p.rec (motive := fun y' p' => ∀ (e'' : Identity (F y') B),
    Identity
      (transport₀ e (transport₁₀ F (symm₁ p') (transport₀ (symm₁ e'')
        (transport₀ e'' (transport₁₀ F p' (transport₀ (symm₁ e) b))))))
      b)
    (fun e'' =>
      e''.rec (motive := fun B'' e''' => ∀ (e₀ : Identity (F x) B'') (b₀ : B''),
        Identity (transport₀ e₀ (transport₀ (symm₁ e''') (transport₀ e''' (transport₀ (symm₁ e₀) b₀)))) b₀)
        (fun e₀ b₀ =>
          e₀.rec (motive := fun B₀ e₀' => ∀ (b₁ : B₀),
            Identity (transport₀ e₀' (transport₀ (symm₁ e₀') b₁)) b₁)
            (fun _ => .rfl₀) b₀)
        e b)
    e'

hott0 def transport_codeGen_loop (u : Identity ZInt ZInt)
    (hu : ∀ (z : ZInt), Identity (transport₀ u z) (succZ z)) (z : ZInt) :
    Identity (transport₀ (codeGen_base u) (transport₁₀ (codeGen u) S1.loop (transport₀ (symm₁ (codeGen_base u)) z)))
      (succZ z) :=
  trans₀
    (ap₀ (transport₀ (codeGen_base u)) (transport₁₀_ap₁ (codeGen u) S1.loop (transport₀ (symm₁ (codeGen_base u)) z)))
    (trans₀ (transport_conj (codeGen_base u) (ap₁ (codeGen u) S1.loop) u (codeGen_loop u) z) (hu z))

hott0 def transport_codeGen_symm_loop (u : Identity ZInt ZInt)
    (hu : ∀ (z : ZInt), Identity (transport₀ u z) (succZ z)) (z : ZInt) :
    Identity (transport₀ (codeGen_base u) (transport₁₀ (codeGen u) (symm₁ S1.loop) (transport₀ (symm₁ (codeGen_base u)) z)))
      (predZ z) :=
  trans₀
    (ap₀ (fun w => transport₀ (codeGen_base u) (transport₁₀ (codeGen u) (symm₁ S1.loop) (transport₀ (symm₁ (codeGen_base u)) w)))
      (symm₀ (succZ_predZ z)))
    (trans₀
      (ap₀ (fun w => transport₀ (codeGen_base u) (transport₁₀ (codeGen u) (symm₁ S1.loop) (transport₀ (symm₁ (codeGen_base u)) w)))
        (symm₀ (transport_codeGen_loop u hu (predZ z))))
      (transport_inv_cancel (codeGen u) S1.loop (codeGen_base u) (codeGen_base u) (predZ z)))

hott0 def loopPowPos (n : Nat) : Identity S1.base S1.base :=
  Nat.rec (motive := fun _ => Identity S1.base S1.base)
    .rfl₁ (fun _ ih => trans₁ ih S1.loop) n

hott0 def loopPowNeg (n : Nat) : Identity S1.base S1.base :=
  Nat.rec (motive := fun _ => Identity S1.base S1.base)
    (symm₁ S1.loop) (fun _ ih => trans₁ ih (symm₁ S1.loop)) n

hott0 def loopPow (z : ZInt) : Identity S1.base S1.base :=
  Bool.rec (motive := fun _ => Nat → Identity S1.base S1.base)
    loopPowNeg loopPowPos z.1 z.2

hott0 def loopPow_pred_comp_loop (z : ZInt) :
    Identity (trans₁ (loopPow (predZ z)) S1.loop) (loopPow z) :=
  Bool.rec (motive := fun b => ∀ (n : Nat), Identity (trans₁ (loopPow (predZ ⟨b, n⟩)) S1.loop) (loopPow ⟨b, n⟩))
    (fun n => trans₁_cancel_symm_right (loopPowNeg n) S1.loop)
    (fun n => Nat.casesOn (motive := fun k => Identity (trans₁ (loopPow (predZ ⟨true, k⟩)) S1.loop) (loopPow ⟨true, k⟩))
      n
      (trans₁_symm_left S1.loop)
      (fun _ => .rfl₁))
    z.1 z.2

hott0 def encodeOf (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (x : S1) (p : Identity S1.base x) : C x :=
  transport₁₀ C p (transport₀ (symm₁ e) zZero)

hott0 def windingOf (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (p : Identity S1.base S1.base) : ZInt :=
  transport₀ e (encodeOf C e S1.base p)

hott0 def decodeOf_base (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base)
    (c : C S1.base) : Identity S1.base S1.base :=
  lp (transport₀ e c)

hott0 def transport_arrow_id_right {X : Type 1} (F : X → Type) {x y : X} (p : Identity x y)
    (f : F x → Identity x x) (c : F y) :
    Identity (transport₁ (fun z => F z → Identity x z) p f c)
      (trans₁ (f (transport₁₀ F (symm₁ p) c)) p) :=
  p.rec (motive := fun y' p' => ∀ (c' : F y'),
    Identity (transport₁ (fun z => F z → Identity x z) p' f c')
      (trans₁ (f (transport₁₀ F (symm₁ p') c')) p'))
    (fun _ => .rfl₁)
    c

hott0 def decodeOf_loop_pt (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), Identity (trans₁ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (pr z))
    (c : C S1.base) :
    Identity (transport₁ (fun x => C x → Identity S1.base x) S1.loop (decodeOf_base C e lp) c)
      (decodeOf_base C e lp c) :=
  trans₁
    (transport_arrow_id_right C S1.loop (decodeOf_base C e lp) c)
    (trans₁
      (ap₀₁ (fun z => trans₁ (lp z) S1.loop)
        (trans₀
          (ap₀ (fun c' => transport₀ e (transport₁₀ C (symm₁ S1.loop) c'))
            (symm₀ (transport₀_symm_left e c)))
          (hinv (transport₀ e c))))
      (hlp (transport₀ e c)))

hott0 def decodeOf_loop (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), Identity (trans₁ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (pr z)) :
    Identity (transport₁ (fun x => C x → Identity S1.base x) S1.loop (decodeOf_base C e lp))
      (decodeOf_base C e lp) :=
  funext₀₁ _ _ (decodeOf_loop_pt C e lp pr hlp hinv)

hott0 def decodeOf (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), Identity (trans₁ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (pr z))
    (x : S1) : C x → Identity S1.base x :=
  S1.ind₁ (fun x => C x → Identity S1.base x) (decodeOf_base C e lp) (decodeOf_loop C e lp pr hlp hinv) x

hott0 def decodeOf_at_base (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), Identity (trans₁ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (pr z)) :
    Identity (decodeOf C e lp pr hlp hinv S1.base) (decodeOf_base C e lp) :=
  S1.ind₁_base (fun x => C x → Identity S1.base x) (decodeOf_base C e lp) (decodeOf_loop C e lp pr hlp hinv)

hott0 def transport_trans_conj {X : Type 1} (F : X → Type) {x y z : X}
    (p : Identity x y) (q : Identity y z)
    {B : Type} (e : Identity (F x) B) (e' : Identity (F y) B) (e'' : Identity (F z) B) (b₀ : B) :
    Identity
      (transport₀ e'' (transport₁₀ F (trans₁ p q) (transport₀ (symm₁ e) b₀)))
      (transport₀ e'' (transport₁₀ F q (transport₀ (symm₁ e')
        (transport₀ e' (transport₁₀ F p (transport₀ (symm₁ e) b₀)))))) :=
  q.rec (motive := fun z' q' => ∀ (e'' : Identity (F z') B),
    Identity
      (transport₀ e'' (transport₁₀ F (trans₁ p q') (transport₀ (symm₁ e) b₀)))
      (transport₀ e'' (transport₁₀ F q' (transport₀ (symm₁ e')
        (transport₀ e' (transport₁₀ F p (transport₀ (symm₁ e) b₀)))))))
    (fun e'' =>
      ap₀ (transport₀ e'')
        (symm₀ (transport₀_symm_left e' (transport₁₀ F p (transport₀ (symm₁ e) b₀)))))
    e''

hott0 def encodeOf_trans_step (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (q : Identity S1.base S1.base) (f : ZInt → ZInt)
    (hstep : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C q (transport₀ (symm₁ e) z))) (f z))
    (p : Identity S1.base S1.base) :
    Identity (windingOf C e (trans₁ p q)) (f (windingOf C e p)) :=
  trans₀
    (transport_trans_conj C p q e e e zZero)
    (hstep (windingOf C e p))

hott0 def windingOf_loopPowPos (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C S1.loop (transport₀ (symm₁ e) z))) (succZ z))
    (n : Nat) :
    Identity (windingOf C e (loopPowPos n)) ⟨true, n⟩ :=
  Nat.rec (motive := fun k => Identity (windingOf C e (loopPowPos k)) ⟨true, k⟩)
    (transport₀_symm_right e zZero)
    (fun k ih =>
      trans₀ (encodeOf_trans_step C e S1.loop succZ hloop (loopPowPos k)) (ap₀ succZ ih))
    n

hott0 def windingOf_loopPowNeg (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (predZ z))
    (n : Nat) :
    Identity (windingOf C e (loopPowNeg n)) ⟨false, n⟩ :=
  Nat.rec (motive := fun k => Identity (windingOf C e (loopPowNeg k)) ⟨false, k⟩)
    (hinv zZero)
    (fun k ih =>
      trans₀ (encodeOf_trans_step C e (symm₁ S1.loop) predZ hinv (loopPowNeg k)) (ap₀ predZ ih))
    n

hott0 def windingOf_loopPow (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C S1.loop (transport₀ (symm₁ e) z))) (succZ z))
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (predZ z))
    (z : ZInt) :
    Identity (windingOf C e (loopPow z)) z :=
  Bool.rec (motive := fun b => ∀ (n : Nat), Identity (windingOf C e (loopPow ⟨b, n⟩)) ⟨b, n⟩)
    (windingOf_loopPowNeg C e hinv) (windingOf_loopPowPos C e hloop) z.1 z.2

hott0 def decode_encode_gen (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base)
    (dec : ∀ (x : S1), C x → Identity S1.base x)
    (hdec : Identity (dec S1.base) (decodeOf_base C e lp))
    (hlp0 : Identity (lp zZero) .rfl₁)
    (x : S1) (p : Identity S1.base x) :
    Identity (dec x (encodeOf C e x p)) p :=
  p.rec
    (trans₁
      (ap₁ (fun f => f (transport₀ (symm₁ e) zZero)) hdec)
      (trans₁ (ap₀₁ lp (transport₀_symm_right e zZero)) hlp0))

hott0 def loopPow_winding_gen (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (lp : ZInt → Identity S1.base S1.base)
    (dec : ∀ (x : S1), C x → Identity S1.base x)
    (hdec : Identity (dec S1.base) (decodeOf_base C e lp))
    (hlp0 : Identity (lp zZero) .rfl₁)
    (p : Identity S1.base S1.base) :
    Identity (lp (windingOf C e p)) p :=
  trans₁
    (symm₁ (ap₁ (fun f => f (encodeOf C e S1.base p)) hdec))
    (decode_encode_gen C e lp dec hdec hlp0 S1.base p)

hott0 def pi1_S1_equiv_ZInt_of_cover (C : S1 → Type) (e : Identity (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C S1.loop (transport₀ (symm₁ e) z))) (succZ z))
    (hinv : ∀ (z : ZInt), Identity (transport₀ e (transport₁₀ C (symm₁ S1.loop) (transport₀ (symm₁ e) z))) (predZ z)) :
    isEquiv₁₀ (windingOf C e) :=
  ⟨loopPow, loopPow,
   loopPow_winding_gen C e loopPow
     (decodeOf C e loopPow predZ loopPow_pred_comp_loop hinv)
     (decodeOf_at_base C e loopPow predZ loopPow_pred_comp_loop hinv)
     .rfl₁,
   windingOf_loopPow C e hloop hinv⟩

hott0 def pi1_S1_equiv_ZInt_of_ua (u : Identity ZInt ZInt)
    (hu : ∀ (z : ZInt), Identity (transport₀ u z) (succZ z)) :
    isEquiv₁₀ (windingOf (codeGen u) (codeGen_base u)) :=
  pi1_S1_equiv_ZInt_of_cover
    (codeGen u)
    (codeGen_base u)
    (transport_codeGen_loop u hu)
    (transport_codeGen_symm_loop u hu)

hott0
  /-- Winding number map `Ω(S¹, base) → ℤ` instantiated with `ua_succZ`. -/
  def winding : Identity S1.base S1.base → ZInt :=
  windingOf (codeGen ua_succZ) (codeGen_base ua_succZ)

set_option maxHeartbeats 4000000 in
hott0
  /-- Fundamental group of the circle: `π₁(S¹) ≃ ℤ` (`isEquiv₁₀ winding`). -/
  def pi1_S1_equiv_ZInt : isEquiv₁₀ winding :=
  pi1_S1_equiv_ZInt_of_ua ua_succZ transport_ua_succZ

end EncodeDecode

end HoTT0
