import HoTTLeanTest.trunc_quot

/-!
# W-Types (`W`, `W.sup`, `W.rec₀`, `W.rec₀_sup`) in `HoTT0`

Axiomatizes small well-founded trees (W-types) at level 0 (`Type`):
- `W (A : Type) (B : A → Type) : Type` — polynomial initial algebra (`Poly.{0}`)
- `W.sup {A : Type} {B : A → Type} (a : A) (f : B a → W A B) : W A B`
- `W.rec₀` — dependent recursion/induction into any small motive `P : W A B → Type`
- `W.rec₀_sup` — propositional β-computation rule on `W.sup a f`

Derives three standard inductive encodings synthetically inside `HoTT0`:
1. **`WNat`** — natural numbers as a W-type (`wnatToNat` + β-rules `wnatToNat_zero`, `wnatToNat_succ`)
2. **`WList A`** — lists over `A` as a W-type (`wlistLength` + β-rules `wlistLength_nil`, `wlistLength_cons`)
3. **`WBinTree A`** — binary trees with `A`-labeled nodes as a W-type (`wtreeSize` + β-rules `wtreeSize_leaf`, `wtreeSize_node`)
-/

noncomputable section

namespace HoTT0

/-! ## 1. W-Type Axioms at Level 0 — 4 Axioms -/

hott0
  /-- Well-founded tree (W-type) `W A B` for a small polynomial `(A : Type, B : A → Type)`. -/
  axiom W (A : Type) (B : A → Type) : Type

hott0
  /-- Constructor `W.sup a f : W A B` attaching subtrees `f : B a → W A B` to label `a : A`. -/
  axiom W.sup {A : Type} {B : A → Type} (a : A) (f : B a → W A B) : W A B

hott0
  /-- Dependent recursion (induction) for `W A B` into any small motive `P : W A B → Type`. -/
  axiom W.rec₀ {A : Type} {B : A → Type} (P : W A B → Type)
      (s : ∀ (a : A) (f : B a → W A B), (∀ (b : B a), P (f b)) → P (W.sup a f))
      (w : W A B) : P w

hott0
  /-- Propositional β-computation rule for `W.rec₀` on `W.sup a f`. -/
  axiom W.rec₀_sup {A : Type} {B : A → Type} (P : W A B → Type)
      (s : ∀ (a : A) (f : B a → W A B), (∀ (b : B a), P (f b)) → P (W.sup a f))
      (a : A) (f : B a → W A B) :
      Identity (W.rec₀ P s (W.sup a f)) (s a f (fun b => W.rec₀ P s (f b)))

/-! ## 2. Non-Dependent Fold Helper -/

hott0
  /-- Non-dependent recursion (fold) out of `W A B` into a small type `C : Type`. -/
  def W.fold₀ {A : Type} {B : A → Type} {C : Type}
      (s : ∀ (a : A), (B a → W A B) → (B a → C) → C) : W A B → C :=
    W.rec₀ (fun _ => C) s

hott0
  /-- Propositional β-computation rule for `W.fold₀` on `W.sup a f`. -/
  def W.fold₀_sup {A : Type} {B : A → Type} {C : Type}
      (s : ∀ (a : A), (B a → W A B) → (B a → C) → C)
      (a : A) (f : B a → W A B) :
      Identity (W.fold₀ s (W.sup a f)) (s a f (fun b => W.fold₀ s (f b))) :=
    W.rec₀_sup (fun _ => C) s a f

/-! ## 3. Encoding 1: `WNat` (Natural Numbers as a W-Type) -/

hott0
  /-- Arity family for `WNat`: `false` (zero) has arity `Empty`; `true` (succ) has arity `Unit`. -/
  def WNatB (b : Bool) : Type :=
    Bool.rec Empty Unit b

hott0
  /-- Natural numbers encoded as `W Bool WNatB`. -/
  def WNat : Type :=
    W Bool WNatB

hott0
  /-- Zero constructor of `WNat`. -/
  def wnatZero : WNat :=
    W.sup false (fun e => Empty.rec (fun _ => WNat) e)

hott0
  /-- Successor constructor of `WNat`. -/
  def wnatSucc (n : WNat) : WNat :=
    W.sup true (fun _ => n)

hott0
  /-- Conversion `WNat → Nat` via `W.fold₀`. -/
  def wnatToNat : WNat → Nat :=
    W.fold₀ (fun b _ ih =>
      Bool.rec (motive := fun b => (WNatB b → Nat) → Nat)
        (fun _ => 0)
        (fun ih' => Nat.succ (ih' ()))
        b ih)

hott0
  /-- β-computation of `wnatToNat` on `wnatZero`. -/
  def wnatToNat_zero : Identity (wnatToNat wnatZero) 0 :=
    W.fold₀_sup
      (fun b _ ih =>
        Bool.rec (motive := fun b => (WNatB b → Nat) → Nat)
          (fun _ => 0)
          (fun ih' => Nat.succ (ih' ()))
          b ih)
      false (fun e => Empty.rec (fun _ => WNat) e)

hott0
  /-- β-computation of `wnatToNat` on `wnatSucc n`. -/
  def wnatToNat_succ (n : WNat) :
      Identity (wnatToNat (wnatSucc n)) (Nat.succ (wnatToNat n)) :=
    W.fold₀_sup
      (fun b _ ih =>
        Bool.rec (motive := fun b => (WNatB b → Nat) → Nat)
          (fun _ => 0)
          (fun ih' => Nat.succ (ih' ()))
          b ih)
      true (fun _ => n)

hott0
  /-- Conversion `Nat → WNat` via native `Nat.rec`. -/
  def natToWNat : Nat → WNat :=
    Nat.rec wnatZero (fun _ ih => wnatSucc ih)

hott0
  /-- Right inverse: `wnatToNat (natToWNat k) = k`. -/
  def wnatToNat_natToWNat (k : Nat) : Identity (wnatToNat (natToWNat k)) k :=
    Nat.rec wnatToNat_zero
      (fun _ ih => trans₀ (wnatToNat_succ _) (ap₀ (fun m => Nat.succ m) ih))
      k

hott0
  /-- Step algebra for `wnatToNat` (factored for compact dependent induction). -/
  def wnatToNatStep (b : Bool) (_ : WNatB b → WNat) (ih : WNatB b → Nat) : Nat :=
    Bool.rec (motive := fun b => (WNatB b → Nat) → Nat)
      (fun _ => 0)
      (fun ih' => Nat.succ (ih' ()))
      b ih

set_option maxHeartbeats 800000 in
hott0
  /-- Left inverse via genuinely dependent `W.rec₀` induction: `natToWNat (wnatToNat n) = n`. -/
  def natToWNat_wnatToNat (n : WNat) : Identity (natToWNat (wnatToNat n)) n :=
    W.rec₀
      (fun w => Identity (natToWNat (wnatToNat w)) w)
      (fun b f ih =>
        Bool.rec
          (motive := fun b => ∀ (f : WNatB b → WNat),
            (∀ x : WNatB b, Identity (natToWNat (wnatToNat (f x))) (f x)) →
            Identity (natToWNat (wnatToNat (W.sup b f))) (W.sup b f))
          (fun f _ =>
            trans₀
              (ap₀ natToWNat (W.fold₀_sup wnatToNatStep false f))
              (ap₀ (fun g => W.sup (B := WNatB) false g)
                (funext₀₀_inv (fun e => Empty.rec (fun e' => Identity (Empty.rec (fun _ => WNat) e') (f e')) e))))
          (fun f ih' =>
            trans₀
              (ap₀ natToWNat (W.fold₀_sup wnatToNatStep true f))
              (trans₀
                (ap₀ wnatSucc (ih' Unit.unit))
                (ap₀ (fun g => W.sup (B := WNatB) true g)
                  (funext₀₀_inv (fun u =>
                    PUnit.casesOn (motive := fun x => Identity (f Unit.unit) (f x)) u .rfl₀)))))
          b f ih)
      n

hott0
  /-- Full synthetic equivalence `WNat ≃ Nat` combining dependent `W.rec₀`, `W.rec₀_sup`, and `funext₀₀`. -/
  def wnatToNat_isEquiv : isEquiv₀₀ wnatToNat :=
    ⟨natToWNat, natToWNat, natToWNat_wnatToNat, wnatToNat_natToWNat⟩

/-! ## 4. Encoding 2: `WList A` (Lists over `A` as a W-Type) -/

hott0
  /-- Shape type for `WList A`: `⟨false, ()⟩` is `nil`; `⟨true, a⟩` is `cons a`. -/
  def WListShape (A : Type) : Type :=
    Σ (b : Bool), Bool.rec Unit A b

hott0
  /-- Arity family for `WList A`: `nil` has arity `Empty`; `cons a` has arity `Unit`. -/
  def WListB {A : Type} (sh : WListShape A) : Type :=
    Bool.rec Empty Unit sh.1

hott0
  /-- Lists over `A` encoded as `W (WListShape A) (WListB (A := A))`. -/
  def WList (A : Type) : Type :=
    W (WListShape A) (WListB (A := A))

hott0
  /-- Empty list `nil : WList A`. -/
  def wlistNil {A : Type} : WList A :=
    W.sup (⟨false, ()⟩ : WListShape A) (fun e => Empty.rec (fun _ => WList A) e)

hott0
  /-- Cons constructor `cons a xs : WList A`. -/
  def wlistCons {A : Type} (a : A) (xs : WList A) : WList A :=
    W.sup (⟨true, a⟩ : WListShape A) (fun _ => xs)

hott0
  /-- Step algebra for `wlistLength`. -/
  def wlistLengthStep {A : Type} (sh : WListShape A)
      (_ : WListB sh → WList A) (ih : WListB sh → Nat) : Nat :=
    Bool.rec (motive := fun b => (Bool.rec Empty Unit b → Nat) → Nat)
      (fun _ => 0)
      (fun ih' => Nat.succ (ih' ()))
      sh.1 ih

hott0
  /-- Length of a `WList A` via `W.fold₀`. -/
  def wlistLength {A : Type} : WList A → Nat :=
    W.fold₀ (B := WListB (A := A)) (wlistLengthStep (A := A))

hott0
  /-- β-computation of `wlistLength` on `wlistNil`. -/
  def wlistLength_nil {A : Type} :
      Identity (wlistLength (A := A) wlistNil) 0 :=
    W.fold₀_sup (B := WListB (A := A)) (wlistLengthStep (A := A))
      (⟨false, ()⟩ : WListShape A) (fun e => Empty.rec (fun _ => WList A) e)

hott0
  /-- β-computation of `wlistLength` on `wlistCons a xs`. -/
  def wlistLength_cons {A : Type} (a : A) (xs : WList A) :
      Identity (wlistLength (wlistCons a xs)) (Nat.succ (wlistLength xs)) :=
    W.fold₀_sup (B := WListB (A := A)) (wlistLengthStep (A := A))
      (⟨true, a⟩ : WListShape A) (fun _ => xs)

/-! ## 5. Encoding 3: `WBinTree A` (Binary Trees with `A`-Labeled Nodes as a W-Type) -/

hott0
  /-- Addition on native `Nat` (for binary tree node counting). -/
  def wAddNat (m n : Nat) : Nat :=
    Nat.rec m (fun _ ih => Nat.succ ih) n

hott0
  /-- Shape type for `WBinTree A`: `⟨false, ()⟩` is `leaf`; `⟨true, a⟩` is `node a`. -/
  def WBinTreeShape (A : Type) : Type :=
    Σ (b : Bool), Bool.rec Unit A b

hott0
  /-- Arity family for `WBinTree A`: `leaf` has arity `Empty`; `node a` has arity `Bool` (left/right). -/
  def WBinTreeB {A : Type} (sh : WBinTreeShape A) : Type :=
    Bool.rec Empty Bool sh.1

hott0
  /-- Binary trees with `A`-labeled internal nodes encoded as `W (WBinTreeShape A) WBinTreeB`. -/
  def WBinTree (A : Type) : Type :=
    W (WBinTreeShape A) (WBinTreeB (A := A))

hott0
  /-- Leaf constructor `leaf : WBinTree A`. -/
  def wtreeLeaf {A : Type} : WBinTree A :=
    W.sup (⟨false, ()⟩ : WBinTreeShape A) (fun e => Empty.rec (fun _ => WBinTree A) e)

hott0
  /-- Internal node constructor `node a l r : WBinTree A` (`false ↦ l`, `true ↦ r`). -/
  def wtreeNode {A : Type} (a : A) (l r : WBinTree A) : WBinTree A :=
    W.sup (⟨true, a⟩ : WBinTreeShape A) (fun b => Bool.rec (motive := fun _ => WBinTree A) l r b)

hott0
  /-- Step algebra for `wtreeSize`. -/
  def wtreeSizeStep {A : Type} (sh : WBinTreeShape A)
      (_ : WBinTreeB sh → WBinTree A) (ih : WBinTreeB sh → Nat) : Nat :=
    Bool.rec (motive := fun b => (Bool.rec Empty Bool b → Nat) → Nat)
      (fun _ => 0)
      (fun ih' => Nat.succ (wAddNat (ih' false) (ih' true)))
      sh.1 ih

hott0
  /-- Number of internal nodes in a `WBinTree A` via `W.fold₀`. -/
  def wtreeSize {A : Type} : WBinTree A → Nat :=
    W.fold₀ (B := WBinTreeB (A := A)) (wtreeSizeStep (A := A))

hott0
  /-- β-computation of `wtreeSize` on `wtreeLeaf`. -/
  def wtreeSize_leaf {A : Type} :
      Identity (wtreeSize (A := A) wtreeLeaf) 0 :=
    W.fold₀_sup (B := WBinTreeB (A := A)) (wtreeSizeStep (A := A))
      (⟨false, ()⟩ : WBinTreeShape A) (fun e => Empty.rec (fun _ => WBinTree A) e)

hott0
  /-- β-computation of `wtreeSize` on `wtreeNode a l r`. -/
  def wtreeSize_node {A : Type} (a : A) (l r : WBinTree A) :
      Identity (wtreeSize (wtreeNode a l r)) (Nat.succ (wAddNat (wtreeSize l) (wtreeSize r))) :=
    W.fold₀_sup (B := WBinTreeB (A := A)) (wtreeSizeStep (A := A))
      (⟨true, a⟩ : WBinTreeShape A) (fun b => Bool.rec (motive := fun _ => WBinTree A) l r b)

end HoTT0
