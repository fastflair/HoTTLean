import HoTTLeanTest.circle

/-!
# Propositional Truncation (`Trunc`) and Set Quotients (`SetQuot`) in `HoTT0`

Axiomatizes the remaining 1-truncated HIT toolkit at level 0 (`Type`):
- **Propositional truncation** (`Trunc`, `Trunc.mk`, `Trunc.isProp`, `Trunc.rec₀`) — 4 axioms;
  `Trunc.rec₀_mk`, dependent induction `Trunc.ind₀`, functoriality `Trunc.map`, and the
  universal property `(Trunc A → B) ≃ (A → B)` are proved synthetically.
- **Set quotients** (`SetQuot`, `SetQuot.mk`, `SetQuot.sound`, `SetQuot.isSet`,
  `SetQuot.rec₀`, `SetQuot.rec₀_mk`, `SetQuot.indProp`) — 7 axioms;
  `SetQuot.rec₀_uniq`, the universal property, and the PlatonicHoTT symmetry-quotient
  descent & transport theorems are proved synthetically.
-/

noncomputable section

namespace HoTT0

/-! ## 1. Function Extensionality Helper at Level 0 -/

hott0 def funext₀₀_inv {A : Type} {B : A → Type} {f g : (a : A) → B a}
    (h : ∀ a, Identity (f a) (g a)) : Identity f g :=
  (funext₀₀ f g).1 h

/-! ## 2. Propositional Truncation (`Trunc`) — 4 Axioms -/

hott0
  /-- Propositional truncation `‖A‖` of a small type `A : Type`. -/
  axiom Trunc (A : Type) : Type

hott0
  /-- Point constructor `|a| : ‖A‖`. -/
  axiom Trunc.mk {A : Type} (a : A) : Trunc A

hott0
  /-- Path constructor: `‖A‖` is an h-proposition. -/
  axiom Trunc.isProp (A : Type) : isProp₀ (Trunc A)

hott0
  /-- Non-dependent recursion out of `‖A‖` into any h-proposition `B : Type`. -/
  axiom Trunc.rec₀ {A B : Type} (hB : isProp₀ B) (f : A → B) : Trunc A → B

/-! ### Synthetic Consequences of `Trunc` -/

hott0
  /-- Computation rule for `Trunc.rec₀` (automatic from `hB`). -/
  def Trunc.rec₀_mk {A B : Type} (hB : isProp₀ B) (f : A → B) (a : A) :
      Identity (Trunc.rec₀ hB f (Trunc.mk a)) (f a) :=
    hB (Trunc.rec₀ hB f (Trunc.mk a)) (f a)

hott0
  /-- Dependent induction for `Trunc` into a family of h-propositions `P : Trunc A → Type`. -/
  def Trunc.ind₀ {A : Type} (P : Trunc A → Type) (hP : ∀ x, isProp₀ (P x))
      (f : ∀ a, P (Trunc.mk a)) (x : Trunc A) : P x :=
    Trunc.rec₀ (hP x) (fun a => (Trunc.isProp A (Trunc.mk a) x).rec (f a)) x

hott0
  /-- Functorial action of `Trunc`. -/
  def Trunc.map {A B : Type} (f : A → B) : Trunc A → Trunc B :=
    Trunc.rec₀ (Trunc.isProp B) (fun a => Trunc.mk (f a))

hott0
  /-- Precomposition with `Trunc.mk` as a map `(Trunc A → B) → (A → B)`. -/
  def Trunc.precomp {A B : Type} (g : Trunc A → B) : A → B :=
    fun a => g (Trunc.mk a)

hott0
  /-- Universal property of propositional truncation: for any h-prop `B`,
  precomposition with `Trunc.mk` is an equivalence `(Trunc A → B) ≃ (A → B)`. -/
  def Trunc.univProp {A B : Type} (hB : isProp₀ B) :
      isEquiv₀₀ (@Trunc.precomp A B) :=
    ⟨Trunc.rec₀ hB,
     Trunc.rec₀ hB,
     fun g => funext₀₀_inv (fun x => hB (Trunc.rec₀ hB (Trunc.precomp g) x) (g x)),
     fun f => funext₀₀_inv (fun a => hB (Trunc.rec₀ hB f (Trunc.mk a)) (f a))⟩

/-! ## 3. Set Quotients (`SetQuot`) — 7 Axioms -/

hott0
  /-- Set quotient `A / R` of `A : Type` by a relation `R : A → A → Type`. -/
  axiom SetQuot (A : Type) (R : A → A → Type) : Type

hott0
  /-- Quotient projection `A → A / R`. -/
  axiom SetQuot.mk {A : Type} {R : A → A → Type} (a : A) : SetQuot A R

hott0
  /-- Path constructor: `R`-related elements are equal in `SetQuot A R`. -/
  axiom SetQuot.sound {A : Type} {R : A → A → Type} {a b : A} (r : R a b) :
    Identity (SetQuot.mk (R := R) a) (SetQuot.mk (R := R) b)

hott0
  /-- Truncation constructor: `SetQuot A R` is an h-set. -/
  axiom SetQuot.isSet (A : Type) (R : A → A → Type) : isSet₀ (SetQuot A R)

hott0
  /-- Recursion out of `SetQuot A R` into any h-set `B : Type`. -/
  axiom SetQuot.rec₀ {A : Type} {R : A → A → Type} {B : Type}
    (hB : isSet₀ B) (f : A → B) (h : ∀ a b, R a b → Identity (f a) (f b)) :
    SetQuot A R → B

hott0
  /-- Computation rule for `SetQuot.rec₀` on `SetQuot.mk`. -/
  axiom SetQuot.rec₀_mk {A : Type} {R : A → A → Type} {B : Type}
    (hB : isSet₀ B) (f : A → B) (h : ∀ a b, R a b → Identity (f a) (f b)) (a : A) :
    Identity (SetQuot.rec₀ hB f h (SetQuot.mk a)) (f a)

hott0
  /-- Dependent induction for `SetQuot` into a family of h-propositions `P : SetQuot A R → Type`. -/
  axiom SetQuot.indProp {A : Type} {R : A → A → Type}
    (P : SetQuot A R → Type) (hP : ∀ q, isProp₀ (P q))
    (f : ∀ a, P (SetQuot.mk a)) : ∀ q, P q

/-! ### Synthetic Consequences of `SetQuot` -/

hott0
  /-- Uniqueness of maps out of `SetQuot A R` into an h-set `B`. -/
  def SetQuot.rec₀_uniq {A : Type} {R : A → A → Type} {B : Type}
      (hB : isSet₀ B) (g₁ g₂ : SetQuot A R → B)
      (h : ∀ a, Identity (g₁ (SetQuot.mk a)) (g₂ (SetQuot.mk a))) :
      Identity g₁ g₂ :=
    funext₀₀_inv
      (SetQuot.indProp
        (fun q => Identity (g₁ q) (g₂ q))
        (fun q => hB (g₁ q) (g₂ q))
        h)

hott0
  /-- The type of `R`-respecting maps `A → B`. -/
  def SetQuot.RespMap (A : Type) (R : A → A → Type) (B : Type) : Type :=
    Σ (f : A → B), ∀ a b, R a b → Identity (f a) (f b)

hott0
  /-- Precomposition with `SetQuot.mk` produces an `R`-respecting map. -/
  def SetQuot.precomp {A : Type} {R : A → A → Type} {B : Type}
      (g : SetQuot A R → B) : SetQuot.RespMap A R B :=
    ⟨fun a => g (SetQuot.mk a), fun _ _ r => ap₀ g (SetQuot.sound r)⟩

hott0
  /-- Sigma equality helper when the second component lives in an h-proposition. -/
  def sigma_eq_of_fst {A : Type} {P : A → Type} (hP : ∀ a, isProp₀ (P a))
      {x y : Σ a, P a} (p : Identity x.1 y.1) : Identity x y :=
    p.rec (motive := fun b _ => ∀ (u : P x.1) (v : P b),
      Identity (⟨x.1, u⟩ : Σ a, P a) ⟨b, v⟩)
      (fun u v => (hP x.1 u v).rec (motive := fun w _ =>
        Identity (⟨x.1, u⟩ : Σ a, P a) ⟨x.1, w⟩) .rfl₀)
      x.2 y.2

hott0
  /-- For an h-set `B`, the respectfulness condition for a given `f : A → B` is an h-prop. -/
  def SetQuot.resp_isProp {A : Type} {R : A → A → Type} {B : Type} (hB : isSet₀ B)
      (f : A → B) : isProp₀ (∀ a b, R a b → Identity (f a) (f b)) :=
    fun h₁ h₂ =>
      funext₀₀_inv (fun a => funext₀₀_inv (fun b => funext₀₀_inv (fun r =>
        hB (f a) (f b) (h₁ a b r) (h₂ a b r))))

hott0
  /-- Inverse map for `SetQuot.univProp`. -/
  def SetQuot.univProp_inv {A : Type} {R : A → A → Type} {B : Type} (hB : isSet₀ B)
      (fh : SetQuot.RespMap A R B) : SetQuot A R → B :=
    SetQuot.rec₀ hB fh.1 fh.2

hott0
  /-- Left inverse proof for `SetQuot.univProp`. -/
  def SetQuot.univProp_left {A : Type} {R : A → A → Type} {B : Type} (hB : isSet₀ B)
      (g : SetQuot A R → B) :
      Identity (SetQuot.univProp_inv hB (SetQuot.precomp g)) g :=
    SetQuot.rec₀_uniq hB
      (SetQuot.univProp_inv hB (SetQuot.precomp g)) g
      (fun a => SetQuot.rec₀_mk hB (fun x => g (SetQuot.mk x))
        (fun _ _ r => ap₀ g (SetQuot.sound r)) a)

hott0
  /-- Right inverse proof for `SetQuot.univProp`. -/
  def SetQuot.univProp_right {A : Type} {R : A → A → Type} {B : Type} (hB : isSet₀ B)
      (fh : SetQuot.RespMap A R B) :
      Identity (SetQuot.precomp (SetQuot.univProp_inv hB fh)) fh :=
    sigma_eq_of_fst (SetQuot.resp_isProp hB)
      (funext₀₀_inv (fun a => SetQuot.rec₀_mk hB fh.1 fh.2 a))

hott0
  /-- Universal property of set quotients: for any h-set `B`,
  `(SetQuot A R → B) ≃ Σ (f : A → B), ∀ a b, R a b → Identity (f a) (f b)`. -/
  def SetQuot.univProp {A : Type} {R : A → A → Type} {B : Type} (hB : isSet₀ B) :
      isEquiv₀₀ (@SetQuot.precomp A R B) :=
    ⟨SetQuot.univProp_inv hB,
     SetQuot.univProp_inv hB,
     SetQuot.univProp_left hB,
     SetQuot.univProp_right hB⟩

/-! ## 4. PlatonicHoTT Symmetry-Quotient Descent & Transport -/

hott0
  /-- Moduli space of representations `X` modulo mere existence of a symmetry `Sym`. -/
  def ModSpace (X : Type) (Sym : X → X → Type) : Type :=
    SetQuot X (fun x y => Trunc (Sym x y))

hott0
  /-- Two representations related by a symmetry `s : Sym x y` become path-equal in `ModSpace`. -/
  def aligned_eq_in_quot {X : Type} {Sym : X → X → Type} {x y : X} (s : Sym x y) :
      Identity (SetQuot.mk (R := fun u v => Trunc (Sym u v)) x)
               (SetQuot.mk (R := fun u v => Trunc (Sym u v)) y) :=
    SetQuot.sound (R := fun u v => Trunc (Sym u v)) (Trunc.mk s)

hott0
  /-- Any `Sym`-invariant observable `obs : X → Y` into an h-set `Y` descends to `ModSpace X Sym`. -/
  def invariant_descends {X Y : Type} {Sym : X → X → Type}
      (hY : isSet₀ Y) (obs : X → Y)
      (hInv : ∀ x y, Sym x y → Identity (obs x) (obs y)) :
      ModSpace X Sym → Y :=
    SetQuot.rec₀ hY obs (fun x y => Trunc.rec₀ (hY (obs x) (obs y)) (hInv x y))

hott0
  /-- The descended observable agrees with `obs` on every representative `x : X`. -/
  def invariant_descends_mk {X Y : Type} {Sym : X → X → Type}
      (hY : isSet₀ Y) (obs : X → Y)
      (hInv : ∀ x y, Sym x y → Identity (obs x) (obs y)) (x : X) :
      Identity (invariant_descends hY obs hInv
        (SetQuot.mk (R := fun u v => Trunc (Sym u v)) x)) (obs x) :=
    SetQuot.rec₀_mk hY obs (fun u v => Trunc.rec₀ (hY (obs u) (obs v)) (hInv u v)) x

hott0
  /-- Transport of any property `P : ModSpace X Sym → Type` across a symmetry `s : Sym x y`. -/
  def quot_transport {X : Type} {Sym : X → X → Type}
      (P : ModSpace X Sym → Type) {x y : X} (s : Sym x y) :
      P (SetQuot.mk (R := fun u v => Trunc (Sym u v)) x) →
      P (SetQuot.mk (R := fun u v => Trunc (Sym u v)) y) :=
    fun px => (aligned_eq_in_quot s).rec px

hott0
  /-- Transport across a quotient symmetry path is an equivalence. -/
  def isEquiv₀₀_quot_transport {X : Type} {Sym : X → X → Type}
      (P : ModSpace X Sym → Type) {x y : X} (s : Sym x y) :
      isEquiv₀₀ (quot_transport P s) :=
    (aligned_eq_in_quot s).rec
      (motive := fun _ p => isEquiv₀₀ (fun (px : P (SetQuot.mk (R := fun u v => Trunc (Sym u v)) x)) =>
        p.rec (motive := fun r _ => P r) px))
      ⟨fun px => px, fun px => px, fun _ => .rfl₀, fun _ => .rfl₀⟩

end HoTT0
