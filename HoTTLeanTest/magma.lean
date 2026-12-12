import HoTTLeanTest.hott0

/-! ## Structure Identity Principle for Magmas

Ported from `sinhp/HoTTLean#172` (closing `#165`), refactored so that:
1. Transport on binary operations (`transport_op_of_path`) is proved by path
   induction rather than postulated as an axiom.
2. The `equiv_retraction` axiom is replaced by `transport₀_symm₁` (also proved
   by path induction).
3. Parameterizing by `p : Identity A B` and factoring the two `trans₀` steps
   keeps the entire proof fast under default `maxHeartbeats`. -/

noncomputable section

namespace HoTT0

hott0 def isContr₀ (A : Type) : Type := Σ (a : A), (∀ (b : A), Identity a b)

hott0 def ap {A B : Type} (f : A → B) {a a' : A} (p : Identity a a') : Identity (f a) (f a') :=
  p.rec (Identity.rfl₀)

hott0 def ap₂ {A B C : Type} (f : A → B → C) {a a' : A} {b b' : B}
    (p : Identity a a') (q : Identity b b') : Identity (f a b) (f a' b') :=
  p.rec (ap (f a) q)

hott0 def Sigma.eta {A : Type} {B : A → Type} (w : Σ (a : A), B a) :
    Identity w ⟨w.1, w.2⟩ := Identity.rfl₀

hott0 def Sigma.eq {A : Type} {B : A → Type} {w w' : Σ (a : A), B a}
    (p : Identity w.1 w'.1)
    (q : Identity (p.rec w.2) w'.2)
    : Identity w w' :=
  @Identity.rec
    A
    w.1
    (fun x p' => ∀ (b' : B x), Identity (p'.rec w.2) b' → Identity w ⟨x, b'⟩)
    (fun b' q' =>
      @Identity.rec
        (B w.1)
        w.2
        (fun b'' _ => Identity w ⟨w.1, b''⟩)
        Identity.rfl₀
        b'
        q')
    w'.1
    p
    w'.2
    q

hott0 def Sigma.eq₁ {A : Type 1} {B : A → Type} {w w' : Σ (a : A), B a}
    (p : Identity w.1 w'.1)
    (q : Identity (p.rec w.2) w'.2)
    : Identity w w' :=
  @Identity.rec
    A
    w.1
    (fun x p' => ∀ (b' : B x), Identity (p'.rec w.2) b' → Identity w ⟨x, b'⟩)
    (fun b' q' =>
      @Identity.rec
        (B w.1)
        w.2
        (fun b'' _ => Identity w ⟨w.1, b''⟩)
        Identity.rfl₁
        b'
        q')
    w'.1
    p
    w'.2
    q

hott0 def funext₀ {A : Type} {B : A → Type} {f g : (a : A) → B a}
    (h : ∀ (a : A), Identity (f a) (g a)) : Identity f g :=
  (funext₀₀ f g).1 h

-- Transporting a binary operation along a path `p : Identity A B` conjugates by `transport₀ p`.
hott0 def transport_op_of_path {A B : Type} (p : Identity A B)
    (op : A → A → A) (b₁ b₂ : B) :
    Identity
      (@Identity.rec Type A (fun X _ => X → X → X) op B p b₁ b₂)
      (transport₀ p (op (transport₀ p.symm₁ b₁) (transport₀ p.symm₁ b₂))) :=
  @Identity.rec Type A
    (fun X q => ∀ (x₁ x₂ : X),
      Identity
        (@Identity.rec Type A (fun Y _ => Y → Y → Y) op X q x₁ x₂)
        (transport₀ q (op (transport₀ q.symm₁ x₁) (transport₀ q.symm₁ x₂))))
    (fun _ _ => Identity.rfl₀)
    B p b₁ b₂

-- `transport₀ p` is a retraction of `transport₀ p.symm₁`.
hott0 def transport₀_symm₁ {A B : Type} (p : Identity A B) (b : B) :
    Identity (transport₀ p (transport₀ p.symm₁ b)) b :=
  @Identity.rec Type A
    (fun X q => ∀ (x : X), Identity (transport₀ q (transport₀ q.symm₁ x)) x)
    (fun _ => Identity.rfl₀)
    B p b

hott0 def magma := Σ (A : Type), A → (A → A)

hott0 def magma.carrier (M : magma) : Type := M.1
hott0 def magma.op (M : magma) : M.carrier → M.carrier → M.carrier := M.2

hott0 def magma_op_eq_hom_of_path
    {A B : Type} (m : A → A → A) (n : B → B → B)
    (p : Identity A B)
    (p_hom : ∀ (x y : A), Identity (transport₀ p (m x y)) (n (transport₀ p x) (transport₀ p y)))
    (x y : B)
    : Identity (transport₀ p (m (transport₀ p.symm₁ x) (transport₀ p.symm₁ y))) (n x y) :=
  (p_hom (transport₀ p.symm₁ x) (transport₀ p.symm₁ y)).trans₀
    (ap₂ n (transport₀_symm₁ p x) (transport₀_symm₁ p y))

-- Pointwise equality between a transported magma operation and `n`.
hott0 def magma_op_eq_pointwise_of_path
    {A B : Type} (m : A → A → A) (n : B → B → B)
    (p : Identity A B)
    (p_hom : ∀ (x y : A), Identity (transport₀ p (m x y)) (n (transport₀ p x) (transport₀ p y)))
    (x y : B)
    : Identity (@Identity.rec Type A (fun X _ => X → X → X) m B p x y) (n x y) :=
  (transport_op_of_path p m x y).trans₀ (magma_op_eq_hom_of_path m n p p_hom x y)

-- Functional equality between a transported magma operation and `n`.
hott0 def magma_op_eq_of_path
    {A B : Type} (m : A → A → A) (n : B → B → B)
    (p : Identity A B)
    (p_hom : ∀ (x y : A), Identity (transport₀ p (m x y)) (n (transport₀ p x) (transport₀ p y)))
    : Identity (@Identity.rec Type A (fun X _ => X → X → X) m B p) n :=
  funext₀ (fun x => funext₀ (fun y => magma_op_eq_pointwise_of_path m n p p_hom x y))

-- Structure Identity Principle for magmas along a carrier path `p : Identity M.1 N.1`
-- whose transport preserves the binary operation.
hott0 def magma_eq_of_path
    (M N : magma)
    (p : Identity M.carrier N.carrier)
    (p_hom : ∀ (x y : M.carrier),
      Identity (transport₀ p (M.op x y)) (N.op (transport₀ p x) (transport₀ p y)))
    : Identity M N :=
  Sigma.eq₁ p (magma_op_eq_of_path M.op N.op p p_hom)

end HoTT0
