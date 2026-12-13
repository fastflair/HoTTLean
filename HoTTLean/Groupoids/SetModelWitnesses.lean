module

public import HoTTLean.Groupoids.SetModel
public import HoTTLean.Groupoids.SetModelFiniteTypes
public import HoTTLean.Groupoids.SetModelNatType
public import HoTTLean.Groupoids.Truncated
public import HoTTLean.Groupoids.FunextEquivBridge

/-!
# Semantic Witnesses for `HoTT0` in the Set-Univalent Groupoid Model (`SetModel`)

Constructs closed, `sorry`-free semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for
all three axioms of `HoTT0`:
1. **`HoTT0.isGrpd₀_all`** (`SetModelIsGrpdAll`): every type in `DiscreteU` is a discrete
   groupoid (0-truncated), so iterated identity types at level 0 are subsingletons.
2. **`HoTT0.funext₀₀`** (`SetModelFunextEquiv`): in `DiscreteU`, both `Id f g` and
   `∀ a, Id (f a) (g a)` are subsingletons, so `funext` is strict and both round-trip
   identities hold automatically by subsingleton elimination (for *any* `happly₄`).
3. **`HoTT0.setUv₀₀`** (`SetModelSetUv`): level 0 classifies `Core (AsSmall (Type 0))`,
   so `Id (Type₀) A B` at level 1 is literally `A ≅ B` in `Type 0`, strictly equivalent to
   `Σ (f : A → B), isEquiv₀₀ f`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation

namespace GroupoidModel.SetModel

/-! ## Section 1: Subsingleton Elimination for `DiscreteU` Identity Types -/

section DiscreteIdSubsingleton

private lemma discrete_hom_subsingleton {α : Type 0} {x y : Discrete α} :
    Subsingleton (x ⟶ y) :=
  inferInstance

/-- In `DiscreteU`, any two semantic terms inhabiting `discreteId a0 a1` are strictly equal
because every fiber of `discreteId a0 a1` is `Discrete.Hom _ _`, a subsingleton. -/
theorem eq_of_tp_eq_discreteId {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    {a0 a1 : Γ ⟶ DiscreteU.Tm}
    (a0_tp : a0 ≫ DiscreteU.tp = A) (a1_tp : a1 ≫ DiscreteU.tp = A)
    {p0 p1 : Γ ⟶ DiscreteU.Tm}
    (p0_tp : p0 ≫ DiscreteU.tp = discreteId a0 a1 a0_tp a1_tp)
    (p1_tp : p1 ≫ DiscreteU.tp = discreteId a0 a1 a0_tp a1_tp) :
    p0 = p1 := by
  rw [← tmOfSec_secOfTm p0 p0_tp, ← tmOfSec_secOfTm p1 p1_tp]
  apply tmOfSec_eq_of_sec_eq
  intro x
  have hsub : Subsingleton ((toCoreAsSmallEquiv (discreteId a0 a1 a0_tp a1_tp)).obj x) := by
    have heq : (toCoreAsSmallEquiv (discreteId a0 a1 a0_tp a1_tp)).obj x =
        (PGrpd.objFiber' (tm_forget_eq a0_tp) x ⟶ PGrpd.objFiber' (tm_forget_eq a1_tp) x) := by
      rw [discreteId, Equiv.apply_symm_apply]; rfl
    rw [heq]
    exact discrete_hom_subsingleton
  exact Subsingleton.elim (secOfTm p0 p0_tp x) (secOfTm p1 p1_tp x)

/-- Pack a pointwise equality `∀ x, secOfTm a0 a0_tp x = secOfTm a1 a1_tp x` into a semantic
term of `discreteId a0 a1`. Naturality is automatic by subsingleton elimination. -/
def discreteIdInh {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    {a0 a1 : Γ ⟶ DiscreteU.Tm}
    (a0_tp : a0 ≫ DiscreteU.tp = A) (a1_tp : a1 ≫ DiscreteU.tp = A)
    (h : ∀ x : Γ, secOfTm a0 a0_tp x = secOfTm a1 a1_tp x) : Γ ⟶ DiscreteU.Tm :=
  tmOfSec (discreteId a0 a1 a0_tp a1_tp)
    (fun x =>
      (eqToHom (by rw [discreteId, Equiv.apply_symm_apply]; rfl) :
        (PGrpd.objFiber' (tm_forget_eq a0_tp) x ⟶ PGrpd.objFiber' (tm_forget_eq a1_tp) x) ⟶
          (toCoreAsSmallEquiv (discreteId a0 a1 a0_tp a1_tp)).obj x)
        (Discrete.eqToHom (h x)))
    (fun {x y} _ => by
      have hsub : Subsingleton ((toCoreAsSmallEquiv (discreteId a0 a1 a0_tp a1_tp)).obj y) := by
        have heq : (toCoreAsSmallEquiv (discreteId a0 a1 a0_tp a1_tp)).obj y =
            (PGrpd.objFiber' (tm_forget_eq a0_tp) y ⟶ PGrpd.objFiber' (tm_forget_eq a1_tp) y) := by
          rw [discreteId, Equiv.apply_symm_apply]; rfl
        rw [heq]
        exact discrete_hom_subsingleton
      exact Subsingleton.elim _ _)

theorem discreteIdInh_tp {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty}
    {a0 a1 : Γ ⟶ DiscreteU.Tm}
    (a0_tp : a0 ≫ DiscreteU.tp = A) (a1_tp : a1 ≫ DiscreteU.tp = A)
    (h : ∀ x : Γ, secOfTm a0 a0_tp x = secOfTm a1 a1_tp x) :
    discreteIdInh a0_tp a1_tp h ≫ DiscreteU.tp = discreteId a0 a1 a0_tp a1_tp :=
  tmOfSec_tp ..

/-- Semantic `refl` witness of `Id (Id (Id A a b) p q) r0 r1` at level `0` in `SetModel.uHomSeq`. -/
theorem uHomSeq_refl_id_id_tp_zero
    {Γ : Ctx.{4}}
    {A : Γ ⟶ uHomSeq[0].Ty}
    {a0 a1 : Γ ⟶ uHomSeq[0].Tm}
    (a0_tp : a0 ≫ uHomSeq[0].tp = A) (a1_tp : a1 ≫ uHomSeq[0].tp = A)
    {p0 p1 : Γ ⟶ uHomSeq[0].Tm}
    (p0_tp : p0 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id a0 a1 a0_tp a1_tp)
    (p1_tp : p1 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id a0 a1 a0_tp a1_tp)
    {r0 r1 : Γ ⟶ uHomSeq[0].Tm}
    (r0_tp : r0 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id p0 p1 p0_tp p1_tp)
    (r1_tp : r1 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id p0 p1 p0_tp p1_tp) :
    (uHomSeq.idIntro 0).refl r0 r0_tp ≫ uHomSeq[0].tp =
      (uHomSeq.idIntro 0).Id r0 r1 r0_tp r1_tp := by
  have h : r0 = r1 := eq_of_tp_eq_discreteId p0_tp p1_tp r0_tp r1_tp
  subst h
  exact (uHomSeq.idIntro 0).refl_tp r0 r0_tp

end DiscreteIdSubsingleton

/-! ## Section 2: Closed Semantic Witness for `HoTT0.isGrpd₀_all` in `SetModel.uHomSeq` -/

namespace IsGrpdAllCtx

abbrev Γ₀ : uHomSeq.CObj := uHomSeq.nilCObj
abbrev A₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₀.1
abbrev Γ₁ : uHomSeq.CObj := Γ₀.snoc (by decide) A₀

abbrev vA₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var A₀
lemma vA₁_tp : vA₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1 :=
  (uHomSeq[1].var_tp A₀).trans ((uHomSeq.homSucc 0).comp_wkU _)

abbrev A₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by decide) vA₁ vA₁_tp
abbrev Γ₂ : uHomSeq.CObj := Γ₁.snoc (by decide) A₁

abbrev A₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp A₁ ≫ A₁
abbrev Γ₃ : uHomSeq.CObj := Γ₂.snoc (by decide) A₂

abbrev a₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].disp A₂ ≫ uHomSeq[0].var A₁
lemma a₃_tp : a₃ ≫ uHomSeq[0].tp = uHomSeq[0].disp A₂ ≫ A₂ :=
  (Category.assoc ..).trans (congrArg (uHomSeq[0].disp A₂ ≫ ·) (uHomSeq[0].var_tp A₁))

abbrev b₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var A₂
lemma b₃_tp : b₃ ≫ uHomSeq[0].tp = uHomSeq[0].disp A₂ ≫ A₂ := uHomSeq[0].var_tp A₂

abbrev Idab₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id a₃ b₃ a₃_tp b₃_tp
abbrev Γ₄ : uHomSeq.CObj := Γ₃.snoc (by decide) Idab₃

abbrev Idab₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp Idab₃ ≫ Idab₃
abbrev Γ₅ : uHomSeq.CObj := Γ₄.snoc (by decide) Idab₄

abbrev p₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].disp Idab₄ ≫ uHomSeq[0].var Idab₃
lemma p₅_tp : p₅ ≫ uHomSeq[0].tp = uHomSeq[0].disp Idab₄ ≫ Idab₄ :=
  (Category.assoc ..).trans (congrArg (uHomSeq[0].disp Idab₄ ≫ ·) (uHomSeq[0].var_tp Idab₃))

abbrev q₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idab₄
lemma q₅_tp : q₅ ≫ uHomSeq[0].tp = uHomSeq[0].disp Idab₄ ≫ Idab₄ := uHomSeq[0].var_tp Idab₄

abbrev Idpq₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id p₅ q₅ p₅_tp q₅_tp
abbrev Γ₆ : uHomSeq.CObj := Γ₅.snoc (by decide) Idpq₅

abbrev Idpq₆ : Γ₆.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp Idpq₅ ≫ Idpq₅
abbrev Γ₇ : uHomSeq.CObj := Γ₆.snoc (by decide) Idpq₆

abbrev σ₇₃ : Γ₇.1 ⟶ Γ₃.1 :=
  uHomSeq[0].disp Idpq₆ ≫ uHomSeq[0].disp Idpq₅ ≫ uHomSeq[0].disp Idab₄ ≫ uHomSeq[0].disp Idab₃

abbrev σ₇₅ : Γ₇.1 ⟶ Γ₅.1 := uHomSeq[0].disp Idpq₆ ≫ uHomSeq[0].disp Idpq₅

lemma a₇_tp : (σ₇₃ ≫ a₃) ≫ uHomSeq[0].tp = σ₇₃ ≫ uHomSeq[0].disp A₂ ≫ A₂ :=
  (Category.assoc ..).trans (congrArg (σ₇₃ ≫ ·) a₃_tp)

lemma b₇_tp : (σ₇₃ ≫ b₃) ≫ uHomSeq[0].tp = σ₇₃ ≫ uHomSeq[0].disp A₂ ≫ A₂ :=
  (Category.assoc ..).trans (congrArg (σ₇₃ ≫ ·) b₃_tp)

private lemma assoc5 {C : Type*} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆) :
    (f₁ ≫ f₂) ≫ f₃ ≫ f₄ ≫ f₅ = (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ := by
  simp only [Category.assoc]

lemma p₇_tp : (σ₇₅ ≫ p₅) ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (σ₇₃ ≫ a₃) (σ₇₃ ≫ b₃) a₇_tp b₇_tp :=
  (Category.assoc ..).trans <|
    (congrArg (σ₇₅ ≫ ·) p₅_tp).trans <|
      (assoc5 (uHomSeq[0].disp Idpq₆) (uHomSeq[0].disp Idpq₅) (uHomSeq[0].disp Idab₄)
        (uHomSeq[0].disp Idab₃) Idab₃).trans
        ((uHomSeq.idIntro 0).Id_comp σ₇₃ a₃ b₃ a₃_tp b₃_tp).symm

lemma q₇_tp : (σ₇₅ ≫ q₅) ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (σ₇₃ ≫ a₃) (σ₇₃ ≫ b₃) a₇_tp b₇_tp :=
  (Category.assoc ..).trans <|
    (congrArg (σ₇₅ ≫ ·) q₅_tp).trans <|
      (assoc5 (uHomSeq[0].disp Idpq₆) (uHomSeq[0].disp Idpq₅) (uHomSeq[0].disp Idab₄)
        (uHomSeq[0].disp Idab₃) Idab₃).trans
        ((uHomSeq.idIntro 0).Id_comp σ₇₃ a₃ b₃ a₃_tp b₃_tp).symm

abbrev r₇ : Γ₇.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].disp Idpq₆ ≫ uHomSeq[0].var Idpq₅
lemma r₇_tp : r₇ ≫ uHomSeq[0].tp = uHomSeq[0].disp Idpq₆ ≫ Idpq₆ :=
  (Category.assoc ..).trans (congrArg (uHomSeq[0].disp Idpq₆ ≫ ·) (uHomSeq[0].var_tp Idpq₅))

lemma r₇_tp' : r₇ ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (σ₇₅ ≫ p₅) (σ₇₅ ≫ q₅) p₇_tp q₇_tp :=
  r₇_tp.trans <|
    (show uHomSeq[0].disp Idpq₆ ≫ Idpq₆ = σ₇₅ ≫ Idpq₅ from (Category.assoc ..).symm).trans
      ((uHomSeq.idIntro 0).Id_comp σ₇₅ p₅ q₅ p₅_tp q₅_tp).symm

abbrev s₇ : Γ₇.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idpq₆
lemma s₇_tp : s₇ ≫ uHomSeq[0].tp = uHomSeq[0].disp Idpq₆ ≫ Idpq₆ := uHomSeq[0].var_tp Idpq₆

lemma s₇_tp' : s₇ ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (σ₇₅ ≫ p₅) (σ₇₅ ≫ q₅) p₇_tp q₇_tp :=
  s₇_tp.trans <|
    (show uHomSeq[0].disp Idpq₆ ≫ Idpq₆ = σ₇₅ ≫ Idpq₅ from (Category.assoc ..).symm).trans
      ((uHomSeq.idIntro 0).Id_comp σ₇₅ p₅ q₅ p₅_tp q₅_tp).symm

abbrev T₇ : Γ₇.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id r₇ s₇ r₇_tp s₇_tp
abbrev T₆ : Γ₆.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0 (by decide) (by decide)).Pi T₇
abbrev T₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0 (by decide) (by decide)).Pi T₆
abbrev T₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0 (by decide) (by decide)).Pi T₅
abbrev T₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0 (by decide) (by decide)).Pi T₄
abbrev T₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0 (by decide) (by decide)).Pi T₃
abbrev T₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0 (by decide) (by decide)).Pi T₂
abbrev T₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi T₁

def w₇ : Γ₇.1 ⟶ uHomSeq[0].Tm := (uHomSeq.idIntro 0).refl r₇ r₇_tp

lemma w₇_tp : w₇ ≫ uHomSeq[0].tp = T₇ := by
  have h : r₇ = s₇ := eq_of_tp_eq_discreteId p₇_tp q₇_tp r₇_tp' s₇_tp'
  have aux : ∀ (t : Γ₇.1 ⟶ uHomSeq[0].Tm) (ht : r₇ = t) (htp : t ≫ uHomSeq[0].tp = uHomSeq[0].disp Idpq₆ ≫ Idpq₆),
      w₇ ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id r₇ t r₇_tp htp := by
    rintro _ rfl _; exact (uHomSeq.idIntro 0).refl_tp r₇ r₇_tp
  exact aux s₇ h s₇_tp

def w₆ : Γ₆.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam T₇ w₇ w₇_tp
lemma w₆_tp : w₆ ≫ uHomSeq[0].tp = T₆ := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp ..

def w₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam T₆ w₆ w₆_tp
lemma w₅_tp : w₅ ≫ uHomSeq[0].tp = T₅ := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp ..

def w₄ : Γ₄.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam T₅ w₅ w₅_tp
lemma w₄_tp : w₄ ≫ uHomSeq[0].tp = T₄ := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp ..

def w₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam T₄ w₄ w₄_tp
lemma w₃_tp : w₃ ≫ uHomSeq[0].tp = T₃ := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp ..

def w₂ : Γ₂.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam T₃ w₃ w₃_tp
lemma w₂_tp : w₂ ≫ uHomSeq[0].tp = T₂ := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp ..

def w₁ : Γ₁.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam T₂ w₂ w₂_tp
lemma w₁_tp : w₁ ≫ uHomSeq[0].tp = T₁ := (uHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp ..

/-- Closed semantic witness for `HoTT0.isGrpd₀_all` in `SetModel.uHomSeq`. -/
def isGrpd₀AllWitness : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm :=
  (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam T₁ w₁ w₁_tp

theorem isGrpd₀AllWitness_tp : isGrpd₀AllWitness ≫ uHomSeq[1].tp = T₀ :=
  (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam_tp ..

/-! ### `ofType` membership for `isGrpd₀AllExpr` in `SetModel.uHomSeq` -/

private lemma bvar_zero_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {l : Nat} (llen : l < uHomSeq.length + 1) {Γ : uHomSeq.CObj}
    (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
  exact ⟨⟨rfl, trivial⟩, rfl⟩

private lemma bvar_succ_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l'].Ty) {n : Nat} {t : Γ.1 ⟶ uHomSeq[l].Tm}
    (ht : t ∈ I.ofTerm Γ l (.bvar n) llen) :
    uHomSeq[l'].disp A ≫ t ∈ I.ofTerm (Γ.snoc l'len A) l (.bvar (n + 1)) llen := by
  have hwk := I.mem_ofTerm_wk l'len (X := A) ht
  simpa only [SynthLean.Expr.subst, SynthLean.Expr.wk, SynthLean.Expr.ofRen] using hwk

private lemma comp_vA₁_tp {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₁.1) :
    (σ ≫ vA₁) ≫ uHomSeq[0 + 1].tp = (uHomSeq.homSucc 0).wkU Δ := by
  change (σ ≫ vA₁) ≫ uHomSeq[1].tp = _
  rw [Category.assoc, vA₁_tp, UHom.comp_wkU]

private lemma comp_A₁ {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₁.1) :
    σ ≫ A₁ = uHomSeq.el (by get_elem_tactic) (σ ≫ vA₁) (comp_vA₁_tp σ) :=
  uHomSeq.comp_el (by get_elem_tactic) σ vA₁ vA₁_tp

private lemma mem_ofType_el_bvar {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {n : Nat} {σ : Γ.1 ⟶ Γ₁.1}
    (hv : σ ≫ vA₁ ∈ I.ofTerm Γ 1 (.bvar n)) :
    σ ≫ A₁ ∈ I.ofType Γ 0 (.el (.bvar n)) :=
  I.mem_ofType_el.2 ⟨by get_elem_tactic, σ ≫ vA₁, hv, comp_vA₁_tp σ, comp_A₁ σ⟩

private lemma mem_ofType_Id_step {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[0].Ty} {eA : SynthLean.Expr χ}
    {t u : Γ.1 ⟶ uHomSeq[0].Tm} {et eu : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA)
    (ht : t ∈ I.ofTerm Γ 0 et) (hu : u ∈ I.ofTerm Γ 0 eu)
    (t_tp : t ≫ uHomSeq[0].tp = A) (u_tp : u ≫ uHomSeq[0].tp = A) :
    (uHomSeq.idIntro 0).Id t u t_tp u_tp ∈ I.ofType Γ 0 (.Id eA et eu) :=
  I.mem_ofType_Id.2 ⟨A, hA, t, ht, u, hu, t_tp, u_tp, rfl⟩

theorem T₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    T₀ ∈ I.ofType Γ₀ 1 (GroupoidModel.isGrpd₀AllExpr χ) := by
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) :=
    I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hv1 : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) :=
    bvar_zero_mem I (by decide) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by decide, vA₁, hv1, vA₁_tp, rfl⟩
  have hv2 : uHomSeq[0].disp A₁ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) :=
    bvar_succ_mem I (by decide) (by decide) A₁ hv1
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) :=
    mem_ofType_el_bvar I hv2
  have hv3 : (uHomSeq[0].disp A₂ ≫ uHomSeq[0].disp A₁) ≫ vA₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) :=
    (Category.assoc (uHomSeq[0].disp A₂) (uHomSeq[0].disp A₁) vA₁).symm ▸
      bvar_succ_mem I (by decide) (by decide) A₂ hv2
  have hA₃ : uHomSeq[0].disp A₂ ≫ A₂ ∈ I.ofType Γ₃ 0 (.el (.bvar 2)) :=
    (Category.assoc (uHomSeq[0].disp A₂) (uHomSeq[0].disp A₁) A₁) ▸ mem_ofType_el_bvar I hv3
  have ha₃ : a₃ ∈ I.ofTerm Γ₃ 0 (.bvar 1) :=
    bvar_succ_mem I (by decide) (by decide) A₂ (bvar_zero_mem I (by decide) A₁)
  have hb₃ : b₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) :=
    bvar_zero_mem I (by decide) A₂
  have hIdab₃ : Idab₃ ∈ I.ofType Γ₃ 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) :=
    mem_ofType_Id_step I hA₃ ha₃ hb₃ a₃_tp b₃_tp
  have hIdab₄ : Idab₄ ∈ I.ofType Γ₄ 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_wk (by decide) (X := Idab₃) hIdab₃
  have hIdab₅ : uHomSeq[0].disp Idab₄ ≫ Idab₄ ∈ I.ofType Γ₅ 0 (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 2)) :=
    I.mem_ofType_wk (by decide) (X := Idab₄) hIdab₄
  have hp₅ : p₅ ∈ I.ofTerm Γ₅ 0 (.bvar 1) :=
    bvar_succ_mem I (by decide) (by decide) Idab₄ (bvar_zero_mem I (by decide) Idab₃)
  have hq₅ : q₅ ∈ I.ofTerm Γ₅ 0 (.bvar 0) :=
    bvar_zero_mem I (by decide) Idab₄
  have hIdpq₅ : Idpq₅ ∈ I.ofType Γ₅ 0 (.Id (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) :=
    mem_ofType_Id_step I hIdab₅ hp₅ hq₅ p₅_tp q₅_tp
  have hIdpq₆ : Idpq₆ ∈ I.ofType Γ₆ 0 (.Id (.Id (.el (.bvar 5)) (.bvar 4) (.bvar 3)) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_wk (by decide) (X := Idpq₅) hIdpq₅
  have hIdpq₇ : uHomSeq[0].disp Idpq₆ ≫ Idpq₆ ∈ I.ofType Γ₇ 0
      (.Id (.Id (.el (.bvar 6)) (.bvar 5) (.bvar 4)) (.bvar 3) (.bvar 2)) :=
    I.mem_ofType_wk (by decide) (X := Idpq₆) hIdpq₆
  have hr₇ : r₇ ∈ I.ofTerm Γ₇ 0 (.bvar 1) :=
    bvar_succ_mem I (by decide) (by decide) Idpq₆ (bvar_zero_mem I (by decide) Idpq₅)
  have hs₇ : s₇ ∈ I.ofTerm Γ₇ 0 (.bvar 0) :=
    bvar_zero_mem I (by decide) Idpq₆
  have hT₇ : T₇ ∈ I.ofType Γ₇ 0
      (.Id (.Id (.Id (.el (.bvar 6)) (.bvar 5) (.bvar 4)) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) :=
    mem_ofType_Id_step I hIdpq₇ hr₇ hs₇ r₇_tp s₇_tp
  refine I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, T₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, T₂, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, T₃, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, Idab₃, hIdab₃, T₄, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, Idab₄, hIdab₄, T₅, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, Idpq₅, hIdpq₅, T₆, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Idpq₆, hIdpq₆, T₇, hT₇, rfl⟩

end IsGrpdAllCtx

/-! ## Section 3: Closed Semantic Witness for `HoTT0.funext₀₀` in `SetModel.uHomSeq` -/

namespace FunextEquivCtx

abbrev Γ₀ : uHomSeq.CObj := uHomSeq.nilCObj
abbrev A₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₀.1
abbrev Γ₁ : uHomSeq.CObj := Γ₀.snoc (by decide) A₀

abbrev vA₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var A₀
lemma vA₁_tp : vA₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1 :=
  (uHomSeq[1].var_tp A₀).trans ((uHomSeq.homSucc 0).comp_wkU _)

abbrev A₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by decide) vA₁ vA₁_tp
abbrev Γ₁A : uHomSeq.CObj := Γ₁.snoc (by decide) A₁

abbrev Bty₁ : Γ₁.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi ((uHomSeq.homSucc 0).wkU Γ₁A.1)

abbrev Γ₂ : uHomSeq.CObj := Γ₁.snoc (by decide) Bty₁
abbrev A₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq[1].disp Bty₁ ≫ A₁
abbrev Γ₂A : uHomSeq.CObj := Γ₂.snoc (by decide) A₂

def B₂_code : Γ₂A.1 ⟶ uHomSeq[1].Tm :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam
    (uHomSeq[0].substWk (uHomSeq[1].disp Bty₁) A₁ A₂ rfl ≫ (uHomSeq.homSucc 0).wkU Γ₁A.1)
    (uHomSeq[1].var Bty₁)
    ((uHomSeq[1].var_tp Bty₁).trans
      ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp (uHomSeq[1].disp Bty₁) A₁ rfl _).symm)

lemma B₂_code_tp : B₂_code ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₂A.1 :=
  ((uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_tp ..).trans ((uHomSeq.homSucc 0).comp_wkU _)

def B₂ : Γ₂A.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by decide) B₂_code B₂_code_tp
def PiB₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi B₂

abbrev Γ₃ : uHomSeq.CObj := Γ₂.snoc (by decide) PiB₂
abbrev PiB₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp PiB₂ ≫ PiB₂
abbrev Γ₄ : uHomSeq.CObj := Γ₃.snoc (by decide) PiB₃

abbrev σ₄₂ : Γ₄.1 ⟶ Γ₂.1 := DiscreteU.disp PiB₃ ≫ DiscreteU.disp PiB₂
abbrev A₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := σ₄₂ ≫ A₂
abbrev PiB₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := σ₄₂ ≫ PiB₂

abbrev f₄ : Γ₄.1 ⟶ DiscreteU.Tm := DiscreteU.disp PiB₃ ≫ DiscreteU.var PiB₂
lemma f₄_tp : f₄ ≫ DiscreteU.tp = PiB₄ :=
  (Category.assoc ..).trans (congrArg (DiscreteU.disp PiB₃ ≫ ·) (DiscreteU.var_tp PiB₂))

abbrev g₄ : Γ₄.1 ⟶ DiscreteU.Tm := DiscreteU.var PiB₃
lemma g₄_tp : g₄ ≫ DiscreteU.tp = PiB₄ := DiscreteU.var_tp PiB₃

def Idfg₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := discreteId f₄ g₄ f₄_tp g₄_tp

abbrev Γ₄A : uHomSeq.CObj := Γ₄.snoc (by decide) A₄
abbrev wk₄₂ : Γ₄A.1 ⟶ Γ₂A.1 := DiscreteU.substWk σ₄₂ A₂ A₄ rfl
def B₄A : Γ₄A.1 ⟶ uHomSeq[0].Ty := wk₄₂ ≫ B₂

lemma PiB₄_eq : PiB₄ = discreteMonomorphicPi.Pi B₄A :=
  (discreteMonomorphicPi.Pi_comp σ₄₂ A₂ rfl B₂).symm

def f₄_app : Γ₄A.1 ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.unLam B₄A f₄ (f₄_tp.trans PiB₄_eq)
lemma f₄_app_tp : f₄_app ≫ DiscreteU.tp = B₄A :=
  discreteMonomorphicPi.unLam_tp ..

def g₄_app : Γ₄A.1 ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.unLam B₄A g₄ (g₄_tp.trans PiB₄_eq)
lemma g₄_app_tp : g₄_app ≫ DiscreteU.tp = B₄A :=
  discreteMonomorphicPi.unLam_tp ..

def IdApp₄A : Γ₄A.1 ⟶ uHomSeq[0].Ty := discreteId f₄_app g₄_app f₄_app_tp g₄_app_tp
def H₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi IdApp₄A

def HapplyTy₄ : Γ₄.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi (DiscreteU.disp Idfg₄ ≫ H₄)

def happlyT₀ : Γ₀.1 ⟶ uHomSeq[1].Ty :=
  let t3 : Γ₃.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₃) HapplyTy₄
  let t2 : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₂) t3
  let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := Bty₁) t2
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := A₀) t1

def InvTy₄ : Γ₄.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi (DiscreteU.disp H₄ ≫ Idfg₄)

private lemma secOfTm_unLam {Γ : Ctx.{4}} {A : Γ ⟶ DiscreteU.Ty} {B : DiscreteU.ext A ⟶ DiscreteU.Ty}
    (f : Γ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi B)
    (x : Γ.1) (a : (toCoreAsSmallEquiv A).obj x) :
    secOfTm (discreteMonomorphicPi.unLam B f hf) (discreteMonomorphicPi.unLam_tp B f hf) ⟨x, Discrete.mk a⟩ =
    piSecOfTm f hf x a := by
  dsimp only [discreteMonomorphicPi]
  exact secOfTm_tmOfSec B _ _ ⟨x, Discrete.mk a⟩

/-- Pointwise `funext` inverse `H₄ → Idfg₄` in `DiscreteU`. -/
def funextInv₄ : Γ₄.1 ⟶ DiscreteU.Tm :=
  let d : DiscreteU.ext H₄ ⟶ Γ₄.1 := DiscreteU.disp H₄
  have hf_tp : (d ≫ f₄) ≫ DiscreteU.tp = d ≫ PiB₄ := (Category.assoc ..).trans (congrArg (d ≫ ·) f₄_tp)
  have hg_tp : (d ≫ g₄) ≫ DiscreteU.tp = d ≫ PiB₄ := (Category.assoc ..).trans (congrArg (d ≫ ·) g₄_tp)
  have hId_eq : d ≫ Idfg₄ = discreteId (d ≫ f₄) (d ≫ g₄) hf_tp hg_tp :=
    (discreteIdIntro.Id_comp d f₄ g₄ f₄_tp g₄_tp).symm
  let body : DiscreteU.ext H₄ ⟶ DiscreteU.Tm :=
    discreteIdInh hf_tp hg_tp fun x => by
      refine (secOfTm_comp d f₄ f₄_tp x).trans (Eq.trans ?_ (secOfTm_comp d g₄ g₄_tp x).symm)
      have hq := secOfTm (DiscreteU.var H₄) (DiscreteU.var_tp H₄) x
      have hq_pi : ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x),
          secOfTm f₄_app f₄_app_tp ⟨d.obj x, Discrete.mk a⟩ =
          secOfTm g₄_app g₄_app_tp ⟨d.obj x, Discrete.mk a⟩ := by
        intro a
        have heq1 : (toCoreAsSmallEquiv (d ≫ H₄)).obj x =
            ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x),
              (toCoreAsSmallEquiv IdApp₄A).obj ⟨d.obj x, Discrete.mk a⟩ := by
          change (toCoreAsSmallEquiv (discretePi IdApp₄A)).obj (d.obj x) = _
          dsimp only [discretePi]
          rw [Equiv.apply_symm_apply]; rfl
        have qa := (eqToHom heq1 : _ ⟶ _) hq a
        have heq2 : (toCoreAsSmallEquiv IdApp₄A).obj ⟨d.obj x, Discrete.mk a⟩ =
            (PGrpd.objFiber' (tm_forget_eq f₄_app_tp) ⟨d.obj x, Discrete.mk a⟩ ⟶
             PGrpd.objFiber' (tm_forget_eq g₄_app_tp) ⟨d.obj x, Discrete.mk a⟩) := by
          change (toCoreAsSmallEquiv (discreteId f₄_app g₄_app f₄_app_tp g₄_app_tp)).obj _ = _
          dsimp only [discreteId]
          rw [Equiv.apply_symm_apply]; rfl
        exact ((eqToHom heq2 : _ ⟶ _) qa).eq
      have hPi_obj : (toCoreAsSmallEquiv PiB₄).obj (d.obj x) =
          ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x),
            (toCoreAsSmallEquiv B₄A).obj ⟨d.obj x, Discrete.mk a⟩ := by
        rw [PiB₄_eq]
        change (toCoreAsSmallEquiv (discretePi B₄A)).obj (d.obj x) = _
        dsimp only [discretePi]
        rw [Equiv.apply_symm_apply]; rfl
      have hcast_inj : Function.Injective (eqToHom hPi_obj : (toCoreAsSmallEquiv PiB₄).obj (d.obj x) ⟶ _) := by
        have hgen : ∀ {X Y : Type 0} (h : X = Y), Function.Injective (eqToHom h : X ⟶ Y) := by
          rintro _ _ rfl _ _ huv; exact huv
        exact hgen hPi_obj
      apply hcast_inj
      funext a
      have hf_a : (eqToHom hPi_obj : _ ⟶ _) (secOfTm f₄ f₄_tp (d.obj x)) a =
          secOfTm f₄_app f₄_app_tp ⟨d.obj x, Discrete.mk a⟩ := by
        have h1 : secOfTm f₄_app f₄_app_tp ⟨d.obj x, Discrete.mk a⟩ =
            piSecOfTm f₄ (f₄_tp.trans PiB₄_eq) (d.obj x) a :=
          secOfTm_unLam f₄ (f₄_tp.trans PiB₄_eq) (d.obj x) a
        rw [h1]
        dsimp only [piSecOfTm]
        have aux : ∀ (P1 P2 : Γ₄.1 ⟶ DiscreteU.Ty) (hP : P1 = P2) (hf1 : f₄ ≫ DiscreteU.tp = P1)
            (hf2 : f₄ ≫ DiscreteU.tp = P2)
            (he1 : (toCoreAsSmallEquiv P1).obj (d.obj x) =
              ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x), (toCoreAsSmallEquiv B₄A).obj ⟨d.obj x, Discrete.mk a⟩)
            (he2 : (toCoreAsSmallEquiv P2).obj (d.obj x) =
              ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x), (toCoreAsSmallEquiv B₄A).obj ⟨d.obj x, Discrete.mk a⟩),
            (eqToHom he1 : _ ⟶ _) (secOfTm f₄ hf1 (d.obj x)) a =
            (eqToHom he2 : _ ⟶ _) (secOfTm f₄ hf2 (d.obj x)) a := by
          rintro _ _ rfl _ _ _ _; rfl
        exact aux _ _ PiB₄_eq f₄_tp (f₄_tp.trans PiB₄_eq) hPi_obj _
      have hg_a : (eqToHom hPi_obj : _ ⟶ _) (secOfTm g₄ g₄_tp (d.obj x)) a =
          secOfTm g₄_app g₄_app_tp ⟨d.obj x, Discrete.mk a⟩ := by
        have h1 : secOfTm g₄_app g₄_app_tp ⟨d.obj x, Discrete.mk a⟩ =
            piSecOfTm g₄ (g₄_tp.trans PiB₄_eq) (d.obj x) a :=
          secOfTm_unLam g₄ (g₄_tp.trans PiB₄_eq) (d.obj x) a
        rw [h1]
        dsimp only [piSecOfTm]
        have aux : ∀ (P1 P2 : Γ₄.1 ⟶ DiscreteU.Ty) (hP : P1 = P2) (hg1 : g₄ ≫ DiscreteU.tp = P1)
            (hg2 : g₄ ≫ DiscreteU.tp = P2)
            (he1 : (toCoreAsSmallEquiv P1).obj (d.obj x) =
              ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x), (toCoreAsSmallEquiv B₄A).obj ⟨d.obj x, Discrete.mk a⟩)
            (he2 : (toCoreAsSmallEquiv P2).obj (d.obj x) =
              ∀ a : (toCoreAsSmallEquiv A₄).obj (d.obj x), (toCoreAsSmallEquiv B₄A).obj ⟨d.obj x, Discrete.mk a⟩),
            (eqToHom he1 : _ ⟶ _) (secOfTm g₄ hg1 (d.obj x)) a =
            (eqToHom he2 : _ ⟶ _) (secOfTm g₄ hg2 (d.obj x)) a := by
          rintro _ _ rfl _ _ _ _; rfl
        exact aux _ _ PiB₄_eq g₄_tp (g₄_tp.trans PiB₄_eq) hPi_obj _
      rw [hf_a, hg_a]
      exact hq_pi a
  discreteMonomorphicPi.lam (d ≫ Idfg₄) body ((discreteIdInh_tp ..).trans hId_eq.symm)

lemma funextInv₄_tp : funextInv₄ ≫ DiscreteU.tp = InvTy₄ :=
  discreteMonomorphicPi.lam_tp (DiscreteU.disp H₄ ≫ Idfg₄) _ _

/-- Any two semantic terms of `H₄` (pulled back to any context `Δ`) are strictly equal,
because every fiber of `H₄ = ∀ a, Id (f a) (g a)` is a Pi of subsingletons. -/
theorem eq_of_tp_eq_H₄ {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₄.1)
    {k₁ k₂ : Δ ⟶ DiscreteU.Tm}
    (hk₁ : k₁ ≫ DiscreteU.tp = σ ≫ H₄) (hk₂ : k₂ ≫ DiscreteU.tp = σ ≫ H₄) :
    k₁ = k₂ := by
  rw [← tmOfSec_secOfTm k₁ hk₁, ← tmOfSec_secOfTm k₂ hk₂]
  apply tmOfSec_eq_of_sec_eq
  intro x
  have hsub : Subsingleton ((toCoreAsSmallEquiv (σ ≫ H₄)).obj x) := by
    have heq : (toCoreAsSmallEquiv (σ ≫ H₄)).obj x =
        ∀ a : (toCoreAsSmallEquiv A₄).obj (σ.obj x),
          (PGrpd.objFiber' (tm_forget_eq f₄_app_tp) ⟨σ.obj x, Discrete.mk a⟩ ⟶
           PGrpd.objFiber' (tm_forget_eq g₄_app_tp) ⟨σ.obj x, Discrete.mk a⟩) := by
      change (toCoreAsSmallEquiv (discretePi IdApp₄A)).obj (σ.obj x) = _
      dsimp only [discretePi]
      rw [Equiv.apply_symm_apply]
      change (∀ a, (toCoreAsSmallEquiv (discreteId f₄_app g₄_app f₄_app_tp g₄_app_tp)).obj _) = _
      refine congrArg (fun F : (toCoreAsSmallEquiv A₄).obj (σ.obj x) → Type 0 => ∀ a, F a) ?_
      funext a
      dsimp only [discreteId]
      rw [Equiv.apply_symm_apply]
      rfl
    rw [heq]
    exact ⟨fun u v => funext fun a => @Subsingleton.elim _ discrete_hom_subsingleton (u a) (v a)⟩
  exact @Subsingleton.elim _ hsub (secOfTm k₁ hk₁ x) (secOfTm k₂ hk₂ x)

/-- Build `isEquiv₀₀ happly₄` type over `Γ₄` in `SetModel.uHomSeq`. -/
abbrev Γ₅_inv1 : uHomSeq.CObj := Γ₄.snoc (by decide) InvTy₄
abbrev InvTy₅ : Γ₅_inv1.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp InvTy₄ ≫ InvTy₄
abbrev Γ₆_inv2 : uHomSeq.CObj := Γ₅_inv1.snoc (by decide) InvTy₅

abbrev σ₆₄ : Γ₆_inv2.1 ⟶ Γ₄.1 := uHomSeq[0].disp InvTy₅ ≫ uHomSeq[0].disp InvTy₄
abbrev Idfg₆ : Γ₆_inv2.1 ⟶ uHomSeq[0].Ty := σ₆₄ ≫ Idfg₄
abbrev H₆ : Γ₆_inv2.1 ⟶ uHomSeq[0].Ty := σ₆₄ ≫ H₄

abbrev Γ₆P : uHomSeq.CObj := Γ₆_inv2.snoc (by decide) Idfg₆
abbrev Γ₆H : uHomSeq.CObj := Γ₆_inv2.snoc (by decide) H₆

abbrev p₆P : Γ₆P.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idfg₆
lemma p₆P_tp : p₆P ≫ uHomSeq[0].tp = uHomSeq[0].disp Idfg₆ ≫ Idfg₆ := uHomSeq[0].var_tp Idfg₆

abbrev k₆H : Γ₆H.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var H₆
lemma k₆H_tp : k₆H ≫ uHomSeq[0].tp = uHomSeq[0].disp H₆ ≫ H₆ := uHomSeq[0].var_tp H₆

def inv2_k₆H : Γ₆H.1 ⟶ uHomSeq[0].Tm :=
  discreteMonomorphicPi.app
    (DiscreteU.substWk (DiscreteU.disp H₆ ≫ σ₆₄) H₄ (DiscreteU.disp H₆ ≫ H₆)
      (Category.assoc ..) ≫ DiscreteU.disp H₄ ≫ Idfg₄)
    (DiscreteU.disp H₆ ≫ DiscreteU.var InvTy₅)
    ((Category.assoc ..).trans <|
      (congrArg (DiscreteU.disp H₆ ≫ ·) (DiscreteU.var_tp InvTy₅)).trans <|
        ((Category.assoc (DiscreteU.disp H₆) σ₆₄ InvTy₄).symm.trans
          (discreteMonomorphicPi.Pi_comp
            (DiscreteU.disp H₆ ≫ σ₆₄) H₄ (Category.assoc ..) (DiscreteU.disp H₄ ≫ Idfg₄)).symm))
    k₆H k₆H_tp

lemma app_const_tp_aux {Γ Δ : Ctx.{4}} {A B : Γ ⟶ DiscreteU.Ty} (σ : Δ ⟶ Γ)
    {σA : Δ ⟶ DiscreteU.Ty} (hσA : σ ≫ A = σA) (a : Δ ⟶ DiscreteU.Tm) (ha : a ≫ DiscreteU.tp = σA) :
    DiscreteU.sec σA a ha ≫ DiscreteU.substWk σ A σA hσA ≫ DiscreteU.disp A ≫ B = σ ≫ B := by
  rw [← Category.assoc, ← Category.assoc, Category.assoc (DiscreteU.sec ..), substWk_disp,
    ← Category.assoc, sec_disp, Category.id_comp]

lemma inv2_k₆H_tp : inv2_k₆H ≫ DiscreteU.tp = DiscreteU.disp H₆ ≫ Idfg₆ :=
  (discreteMonomorphicPi.app_tp ..).trans <|
    (app_const_tp_aux (DiscreteU.disp H₆ ≫ σ₆₄) (Category.assoc ..) k₆H k₆H_tp).trans (Category.assoc ..)

section WithHapply

def hap_p₆P (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₆P.1 ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.app
    (DiscreteU.substWk (DiscreteU.disp Idfg₆ ≫ σ₆₄) Idfg₄ (DiscreteU.disp Idfg₆ ≫ Idfg₆)
      (Category.assoc ..) ≫ DiscreteU.disp Idfg₄ ≫ H₄)
    ((DiscreteU.disp Idfg₆ ≫ σ₆₄) ≫ happly₄)
    ((Category.assoc ..).trans <|
      (congrArg ((DiscreteU.disp Idfg₆ ≫ σ₆₄) ≫ ·) happly₄_tp).trans
        (discreteMonomorphicPi.Pi_comp (DiscreteU.disp Idfg₆ ≫ σ₆₄) Idfg₄ (Category.assoc ..) (DiscreteU.disp Idfg₄ ≫ H₄)).symm)
    p₆P p₆P_tp

lemma hap_p₆P_tp (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    hap_p₆P happly₄ happly₄_tp ≫ DiscreteU.tp = DiscreteU.disp Idfg₆ ≫ H₆ :=
  (discreteMonomorphicPi.app_tp ..).trans <|
    (app_const_tp_aux (DiscreteU.disp Idfg₆ ≫ σ₆₄) (Category.assoc ..) p₆P p₆P_tp).trans (Category.assoc ..)

def inv1_hap_p₆P (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₆P.1 ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.app
    (DiscreteU.substWk (DiscreteU.disp Idfg₆ ≫ σ₆₄) H₄ (DiscreteU.disp Idfg₆ ≫ H₆)
      (Category.assoc ..) ≫ DiscreteU.disp H₄ ≫ Idfg₄)
    (DiscreteU.disp Idfg₆ ≫ DiscreteU.disp InvTy₅ ≫ DiscreteU.var InvTy₄)
    (by
      refine (Category.assoc ..).trans <|
        (congrArg (DiscreteU.disp Idfg₆ ≫ ·)
          ((Category.assoc ..).trans (congrArg (DiscreteU.disp InvTy₅ ≫ ·) (DiscreteU.var_tp InvTy₄)))).trans ?_
      refine ((Category.assoc (DiscreteU.disp Idfg₆) (DiscreteU.disp InvTy₅) _).symm.trans ?_).trans
        (discreteMonomorphicPi.Pi_comp
          (DiscreteU.disp Idfg₆ ≫ σ₆₄) H₄ (Category.assoc ..) (DiscreteU.disp H₄ ≫ Idfg₄)).symm
      exact (Category.assoc (DiscreteU.disp Idfg₆) (DiscreteU.disp InvTy₅) _).trans
        (congrArg (DiscreteU.disp Idfg₆ ≫ ·)
          (Category.assoc (DiscreteU.disp InvTy₅) (DiscreteU.disp InvTy₄) InvTy₄).symm))
    (hap_p₆P happly₄ happly₄_tp) (hap_p₆P_tp happly₄ happly₄_tp)

lemma inv1_hap_p₆P_tp (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    inv1_hap_p₆P happly₄ happly₄_tp ≫ DiscreteU.tp = DiscreteU.disp Idfg₆ ≫ Idfg₆ :=
  (discreteMonomorphicPi.app_tp ..).trans <|
    (app_const_tp_aux (DiscreteU.disp Idfg₆ ≫ σ₆₄) (Category.assoc ..) _ _).trans (Category.assoc ..)

def S1_ty (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₆_inv2.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi
    (discreteId (inv1_hap_p₆P happly₄ happly₄_tp) p₆P (inv1_hap_p₆P_tp happly₄ happly₄_tp) p₆P_tp)

def hap_inv2_k₆H (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₆H.1 ⟶ DiscreteU.Tm :=
  discreteMonomorphicPi.app
    (DiscreteU.substWk (DiscreteU.disp H₆ ≫ σ₆₄) Idfg₄ (DiscreteU.disp H₆ ≫ Idfg₆)
      (Category.assoc ..) ≫ DiscreteU.disp Idfg₄ ≫ H₄)
    ((DiscreteU.disp H₆ ≫ σ₆₄) ≫ happly₄)
    ((Category.assoc ..).trans <|
      (congrArg ((DiscreteU.disp H₆ ≫ σ₆₄) ≫ ·) happly₄_tp).trans
        (discreteMonomorphicPi.Pi_comp (DiscreteU.disp H₆ ≫ σ₆₄) Idfg₄ (Category.assoc ..) (DiscreteU.disp Idfg₄ ≫ H₄)).symm)
    inv2_k₆H inv2_k₆H_tp

lemma hap_inv2_k₆H_tp (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    hap_inv2_k₆H happly₄ happly₄_tp ≫ DiscreteU.tp = DiscreteU.disp H₆ ≫ H₆ :=
  (discreteMonomorphicPi.app_tp ..).trans <|
    (app_const_tp_aux (DiscreteU.disp H₆ ≫ σ₆₄) (Category.assoc ..) _ _).trans (Category.assoc ..)

def S2_ty (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₆_inv2.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi
    (discreteId (hap_inv2_k₆H happly₄ happly₄_tp) k₆H (hap_inv2_k₆H_tp happly₄ happly₄_tp) k₆H_tp)

def IsEquivInner₆ (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₆_inv2.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig
    (DiscreteU.disp (S1_ty happly₄ happly₄_tp) ≫ S2_ty happly₄ happly₄_tp)

def IsEquivMid₅ (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₅_inv1.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig (IsEquivInner₆ happly₄ happly₄_tp)

def IsEquiv₄ (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₄.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig (IsEquivMid₅ happly₄ happly₄_tp)

def funext₀₀T₀ (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₀.1 ⟶ uHomSeq[1].Ty :=
  let t3 : Γ₃.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₃) (IsEquiv₄ happly₄ happly₄_tp)
  let t2 : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₂) t3
  let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := Bty₁) t2
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := A₀) t1

def s1_inv : Γ₄.1 ⟶ Γ₅_inv1.1 := DiscreteU.sec InvTy₄ funextInv₄ funextInv₄_tp

lemma hs1_inv : funextInv₄ ≫ DiscreteU.tp = s1_inv ≫ InvTy₅ :=
  funextInv₄_tp.trans <|
    (Category.id_comp InvTy₄).symm.trans <|
      (congrArg (· ≫ InvTy₄) (sec_disp DiscreteU InvTy₄ funextInv₄ funextInv₄_tp).symm).trans
        (Category.assoc ..)

def s2_inv : Γ₄.1 ⟶ DiscreteU.ext (s1_inv ≫ InvTy₅) :=
  DiscreteU.sec (s1_inv ≫ InvTy₅) funextInv₄ hs1_inv

def σ4_inv : Γ₄.1 ⟶ Γ₆_inv2.1 :=
  s2_inv ≫ DiscreteU.substWk s1_inv InvTy₅ (s1_inv ≫ InvTy₅) rfl

lemma hσ4_inv : σ4_inv ≫ σ₆₄ = 𝟙 Γ₄.1 :=
  (Category.assoc ..).trans <|
    (congrArg (s2_inv ≫ ·) (substWk_disp_assoc DiscreteU s1_inv InvTy₅ (s1_inv ≫ InvTy₅) rfl (DiscreteU.disp InvTy₄))).trans <|
      ((Category.assoc ..).symm.trans <|
        (congrArg (· ≫ s1_inv ≫ DiscreteU.disp InvTy₄) (sec_disp DiscreteU ..)).trans <|
          (Category.id_comp _).trans (sec_disp DiscreteU ..))

lemma hσ4_Id : σ4_inv ≫ Idfg₆ = Idfg₄ :=
  (Category.assoc ..).symm.trans ((congrArg (· ≫ Idfg₄) hσ4_inv).trans (Category.id_comp Idfg₄))

lemma hσ4_H : σ4_inv ≫ H₆ = H₄ :=
  (Category.assoc ..).symm.trans ((congrArg (· ≫ H₄) hσ4_inv).trans (Category.id_comp H₄))

lemma discreteId_congr_all {Γ : Ctx.{4}} {A A' : Γ ⟶ DiscreteU.Ty}
    (hA : A = A') {a₀ a₁ a₁' : Γ ⟶ DiscreteU.Tm}
    (ha₀ : a₀ ≫ DiscreteU.tp = A) (ha₁ : a₁ ≫ DiscreteU.tp = A)
    (ha₀' : a₀ ≫ DiscreteU.tp = A') (ha₁' : a₁' ≫ DiscreteU.tp = A')
    (h : a₁ = a₁') :
    discreteIdIntro.Id a₀ a₁ ha₀ ha₁ = discreteId a₀ a₁' ha₀' ha₁' := by
  subst hA; subst h; rfl

/-- Closed semantic witness for `HoTT0.funext₀₀` in `SetModel.uHomSeq` — works for ANY
`happly₄` without needing `happly_refl` because both `Idfg₄` and `H₄` are subsingletons! -/
def funext₀₀Witness (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm) (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    Γ₀.1 ⟶ uHomSeq[1].Tm :=
  -- Witness for `σ4_inv ≫ S1_ty` via subsingleton of `Idfg₄`
  have hIdfg_ty_eq : DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id ≫ DiscreteU.disp Idfg₆ ≫ Idfg₆ =
      DiscreteU.disp Idfg₄ ≫ Idfg₄ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ Idfg₆) (substWk_disp DiscreteU ..)).trans
      ((Category.assoc ..).trans (congrArg (DiscreteU.disp Idfg₄ ≫ ·) hσ4_Id)))
  have hS1_tp_lhs : (DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id ≫ inv1_hap_p₆P happly₄ happly₄_tp) ≫ DiscreteU.tp =
      DiscreteU.disp Idfg₄ ≫ Idfg₄ :=
    (Category.assoc ..).trans <|
      (congrArg (DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id ≫ ·) (inv1_hap_p₆P_tp happly₄ happly₄_tp)).trans
        hIdfg_ty_eq
  have hS1_eq : σ4_inv ≫ S1_ty happly₄ happly₄_tp =
      discreteMonomorphicPi.Pi (A := Idfg₄)
        (discreteId (DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id ≫ inv1_hap_p₆P happly₄ happly₄_tp)
          (DiscreteU.var Idfg₄) hS1_tp_lhs (DiscreteU.var_tp Idfg₄)) :=
    (discreteMonomorphicPi.Pi_comp σ4_inv Idfg₆ hσ4_Id _).symm.trans <|
      congrArg (discreteMonomorphicPi.Pi (A := Idfg₄)) <|
        (discreteIdIntro.Id_comp (DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id) _ _ _ _).symm.trans <|
          discreteId_congr_all hIdfg_ty_eq _ _ hS1_tp_lhs (DiscreteU.var_tp Idfg₄)
            (substWk_var DiscreteU σ4_inv Idfg₆ Idfg₄ hσ4_Id)
  let wS1_body : DiscreteU.ext Idfg₄ ⟶ DiscreteU.Tm :=
    discreteIdIntro.refl (DiscreteU.var Idfg₄) (DiscreteU.var_tp Idfg₄)
  have hwS1_body_tp : wS1_body ≫ DiscreteU.tp =
      discreteId (DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id ≫ inv1_hap_p₆P happly₄ happly₄_tp)
        (DiscreteU.var Idfg₄) hS1_tp_lhs (DiscreteU.var_tp Idfg₄) := by
    have hf_d : (DiscreteU.disp Idfg₄ ≫ f₄) ≫ DiscreteU.tp = DiscreteU.disp Idfg₄ ≫ PiB₄ :=
      (Category.assoc ..).trans (congrArg (DiscreteU.disp Idfg₄ ≫ ·) f₄_tp)
    have hg_d : (DiscreteU.disp Idfg₄ ≫ g₄) ≫ DiscreteU.tp = DiscreteU.disp Idfg₄ ≫ PiB₄ :=
      (Category.assoc ..).trans (congrArg (DiscreteU.disp Idfg₄ ≫ ·) g₄_tp)
    have hId_d : DiscreteU.disp Idfg₄ ≫ Idfg₄ = discreteId (DiscreteU.disp Idfg₄ ≫ f₄) (DiscreteU.disp Idfg₄ ≫ g₄) hf_d hg_d :=
      (discreteIdIntro.Id_comp (DiscreteU.disp Idfg₄) f₄ g₄ f₄_tp g₄_tp).symm
    have heq : DiscreteU.substWk σ4_inv Idfg₆ Idfg₄ hσ4_Id ≫ inv1_hap_p₆P happly₄ happly₄_tp =
        DiscreteU.var Idfg₄ :=
      eq_of_tp_eq_discreteId hf_d hg_d (hS1_tp_lhs.trans hId_d) ((DiscreteU.var_tp Idfg₄).trans hId_d)
    have aux : ∀ (t : DiscreteU.ext Idfg₄ ⟶ DiscreteU.Tm) (ht : t = DiscreteU.var Idfg₄)
        (htp : t ≫ DiscreteU.tp = DiscreteU.disp Idfg₄ ≫ Idfg₄),
        wS1_body ≫ DiscreteU.tp = discreteId t (DiscreteU.var Idfg₄) htp (DiscreteU.var_tp Idfg₄) := by
      rintro _ rfl _; exact discreteIdIntro.refl_tp ..
    exact aux _ heq _
  let wS1 : Γ₄.1 ⟶ DiscreteU.Tm := discreteMonomorphicPi.lam _ wS1_body hwS1_body_tp
  have hwS1_tp : wS1 ≫ DiscreteU.tp = σ4_inv ≫ S1_ty happly₄ happly₄_tp :=
    (discreteMonomorphicPi.lam_tp ..).trans hS1_eq.symm
  -- Witness for `σ4_inv ≫ S2_ty` via subsingleton of `H₄`
  have hH_ty_eq : DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H ≫ DiscreteU.disp H₆ ≫ H₆ =
      DiscreteU.disp H₄ ≫ H₄ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ H₆) (substWk_disp DiscreteU ..)).trans
      ((Category.assoc ..).trans (congrArg (DiscreteU.disp H₄ ≫ ·) hσ4_H)))
  have hS2_tp_lhs : (DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H ≫ hap_inv2_k₆H happly₄ happly₄_tp) ≫ DiscreteU.tp =
      DiscreteU.disp H₄ ≫ H₄ :=
    (Category.assoc ..).trans <|
      (congrArg (DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H ≫ ·) (hap_inv2_k₆H_tp happly₄ happly₄_tp)).trans
        hH_ty_eq
  have hS2_eq : σ4_inv ≫ S2_ty happly₄ happly₄_tp =
      discreteMonomorphicPi.Pi (A := H₄)
        (discreteId (DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H ≫ hap_inv2_k₆H happly₄ happly₄_tp)
          (DiscreteU.var H₄) hS2_tp_lhs (DiscreteU.var_tp H₄)) :=
    (discreteMonomorphicPi.Pi_comp σ4_inv H₆ hσ4_H _).symm.trans <|
      congrArg (discreteMonomorphicPi.Pi (A := H₄)) <|
        (discreteIdIntro.Id_comp (DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H) _ _ _ _).symm.trans <|
          discreteId_congr_all hH_ty_eq _ _ hS2_tp_lhs (DiscreteU.var_tp H₄)
            (substWk_var DiscreteU σ4_inv H₆ H₄ hσ4_H)
  let wS2_body : DiscreteU.ext H₄ ⟶ DiscreteU.Tm :=
    discreteIdIntro.refl (DiscreteU.var H₄) (DiscreteU.var_tp H₄)
  have hwS2_body_tp : wS2_body ≫ DiscreteU.tp =
      discreteId (DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H ≫ hap_inv2_k₆H happly₄ happly₄_tp)
        (DiscreteU.var H₄) hS2_tp_lhs (DiscreteU.var_tp H₄) := by
    have heq : DiscreteU.substWk σ4_inv H₆ H₄ hσ4_H ≫ hap_inv2_k₆H happly₄ happly₄_tp =
        DiscreteU.var H₄ :=
      eq_of_tp_eq_H₄ (DiscreteU.disp H₄) hS2_tp_lhs (DiscreteU.var_tp H₄)
    have aux : ∀ (t : DiscreteU.ext H₄ ⟶ DiscreteU.Tm) (ht : t = DiscreteU.var H₄)
        (htp : t ≫ DiscreteU.tp = DiscreteU.disp H₄ ≫ H₄),
        wS2_body ≫ DiscreteU.tp = discreteId t (DiscreteU.var H₄) htp (DiscreteU.var_tp H₄) := by
      rintro _ rfl _; exact discreteIdIntro.refl_tp ..
    exact aux _ heq _
  let wS2 : Γ₄.1 ⟶ DiscreteU.Tm := discreteMonomorphicPi.lam _ wS2_body hwS2_body_tp
  have hwS2_tp : wS2 ≫ DiscreteU.tp =
      DiscreteU.sec (σ4_inv ≫ S1_ty happly₄ happly₄_tp) wS1 hwS1_tp ≫
        (DiscreteU.substWk σ4_inv (S1_ty happly₄ happly₄_tp) (σ4_inv ≫ S1_ty happly₄ happly₄_tp) rfl ≫
          DiscreteU.disp (S1_ty happly₄ happly₄_tp) ≫ S2_ty happly₄ happly₄_tp) :=
    (discreteMonomorphicPi.lam_tp ..).trans <|
      hS2_eq.symm.trans (app_const_tp_aux σ4_inv rfl wS1 hwS1_tp).symm
  let wInner : Γ₄.1 ⟶ DiscreteU.Tm :=
    discreteMonomorphicSig.pair
      (DiscreteU.substWk σ4_inv (S1_ty happly₄ happly₄_tp) (σ4_inv ≫ S1_ty happly₄ happly₄_tp) rfl ≫
        DiscreteU.disp (S1_ty happly₄ happly₄_tp) ≫ S2_ty happly₄ happly₄_tp)
      wS1 hwS1_tp wS2 hwS2_tp
  have hwInner_tp : wInner ≫ DiscreteU.tp =
      s2_inv ≫ (DiscreteU.substWk s1_inv InvTy₅ (s1_inv ≫ InvTy₅) rfl ≫ IsEquivInner₆ happly₄ happly₄_tp) :=
    (discreteMonomorphicSig.pair_tp ..).trans <|
      (discreteMonomorphicSig.Sig_comp σ4_inv (S1_ty happly₄ happly₄_tp) rfl _).trans (Category.assoc ..)
  let wMid : Γ₄.1 ⟶ DiscreteU.Tm :=
    discreteMonomorphicSig.pair (DiscreteU.substWk s1_inv InvTy₅ (s1_inv ≫ InvTy₅) rfl ≫ IsEquivInner₆ happly₄ happly₄_tp)
      funextInv₄ hs1_inv wInner hwInner_tp
  have hwMid_tp : wMid ≫ DiscreteU.tp = s1_inv ≫ IsEquivMid₅ happly₄ happly₄_tp :=
    (discreteMonomorphicSig.pair_tp ..).trans (discreteMonomorphicSig.Sig_comp s1_inv InvTy₅ rfl _)
  let w₄ : Γ₄.1 ⟶ DiscreteU.Tm :=
    discreteMonomorphicSig.pair (IsEquivMid₅ happly₄ happly₄_tp) funextInv₄ funextInv₄_tp wMid hwMid_tp
  have hw₄_tp : w₄ ≫ DiscreteU.tp = IsEquiv₄ happly₄ happly₄_tp := discreteMonomorphicSig.pair_tp ..
  let t3 : Γ₃.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₃) (IsEquiv₄ happly₄ happly₄_tp)
  let t2 : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₂) t3
  let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := Bty₁) t2
  let w₃ : Γ₃.1 ⟶ uHomSeq[0].Tm :=
    discreteMonomorphicPi.lam (A := PiB₃) (IsEquiv₄ happly₄ happly₄_tp) w₄ hw₄_tp
  let w₂ : Γ₂.1 ⟶ uHomSeq[0].Tm :=
    discreteMonomorphicPi.lam (A := PiB₂) t3 w₃ (discreteMonomorphicPi.lam_tp ..)
  let w₁ : Γ₁.1 ⟶ uHomSeq[1].Tm :=
    (uHomSeq.polyPi 1 0 (by decide) (by decide)).lam (A := Bty₁) t2 w₂ (discreteMonomorphicPi.lam_tp ..)
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).lam (A := A₀) t1 w₁
    ((uHomSeq.polyPi 1 0 (by decide) (by decide)).lam_tp ..)

theorem funext₀₀Witness_tp (happly₄ : Γ₄.1 ⟶ DiscreteU.Tm)
    (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄) :
    funext₀₀Witness happly₄ happly₄_tp ≫ uHomSeq[1].tp = funext₀₀T₀ happly₄ happly₄_tp := by
  dsimp only [funext₀₀Witness, funext₀₀T₀]
  exact (uHomSeq.polyPi 1 1 (by decide) (by decide)).lam_tp ..

end WithHapply

/-! ### `ofType` / `ofTerm` Bridge for `HoTT0.funext₀₀` in `SetModel.uHomSeq` -/

section Bridge

open GroupoidModel.FunextEquivBridge

private lemma bvar_zero_mem' {χ : Type*} (I : Interpretation χ uHomSeq)
    {l : Nat} (llen : l < uHomSeq.length + 1) {Γ : uHomSeq.CObj}
    (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
  exact ⟨⟨rfl, trivial⟩, rfl⟩

private lemma bvar_succ_mem' {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l'].Ty) {n : Nat} {t : Γ.1 ⟶ uHomSeq[l].Tm}
    (ht : t ∈ I.ofTerm Γ l (.bvar n) llen) :
    uHomSeq[l'].disp A ≫ t ∈ I.ofTerm (Γ.snoc l'len A) l (.bvar (n + 1)) llen := by
  have hwk := I.mem_ofTerm_wk l'len (X := A) ht
  simpa only [SynthLean.Expr.subst, SynthLean.Expr.wk, SynthLean.Expr.ofRen] using hwk

private lemma comp_vA₁_tp' {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₁.1) :
    (σ ≫ vA₁) ≫ uHomSeq[0 + 1].tp = (uHomSeq.homSucc 0).wkU Δ :=
  (Category.assoc σ vA₁ uHomSeq[1].tp).trans <|
    (congrArg (σ ≫ ·) vA₁_tp).trans ((uHomSeq.homSucc 0).comp_wkU σ)

private lemma comp_A₁' {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₁.1) :
    σ ≫ A₁ = uHomSeq.el (by get_elem_tactic) (σ ≫ vA₁) (comp_vA₁_tp' σ) :=
  uHomSeq.comp_el (by get_elem_tactic) σ vA₁ vA₁_tp

private lemma mem_ofType_el_bvar' {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {n : Nat} {σ : Γ.1 ⟶ Γ₁.1}
    (hv : σ ≫ vA₁ ∈ I.ofTerm Γ 1 (.bvar n)) :
    σ ≫ A₁ ∈ I.ofType Γ 0 (.el (.bvar n)) :=
  I.mem_ofType_el.2 ⟨by get_elem_tactic, σ ≫ vA₁, hv, comp_vA₁_tp' σ, comp_A₁' σ⟩

private lemma app_disp_var_eq_unLam' {U V W : Model.UnstructuredUniverse Ctx.{4}}
    (P : PolymorphicPi U V W) {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (f : Γ ⟶ W.Tm) (hf : f ≫ W.tp = P.Pi B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)
      (U.disp A ≫ f)
      ((Category.assoc (U.disp A) f W.tp).trans <|
        (congrArg (U.disp A ≫ ·) hf).trans (P.Pi_comp (U.disp A) A rfl B).symm)
      (U.var A) (U.var_tp A) = P.unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [P.unLam_comp, ← Category.assoc]
  have hid : U.sec (U.disp A ≫ A) (U.var A) (U.var_tp A) ≫
      U.substWk (U.disp A) A (U.disp A ≫ A) rfl = 𝟙 (U.ext A) := by
    apply (U.disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  rw [hid, Category.id_comp]

private lemma CSb_substWk_disp {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) (X : Γ.1 ⟶ uHomSeq[l'].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc l'len X).snoc llen (uHomSeq[l'].disp X ≫ A)) (Γ.snoc llen A)
      (uHomSeq[l].substWk (uHomSeq[l'].disp X) A (uHomSeq[l'].disp X ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) l'len X false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk llen (uHomSeq[l'].disp X ≫ A) false) hwk
  have hv0 : uHomSeq[l].var (uHomSeq[l'].disp X ≫ A) ∈
      I.ofTerm ((Γ.snoc l'len X).snoc llen (uHomSeq[l'].disp X ≫ A)) l (.bvar 0) llen :=
    bvar_zero_mem' I (Γ := Γ.snoc l'len X) llen (uHomSeq[l'].disp X ≫ A)
  let hsn := Interpretation.CSb.snoc' hwk2 llen A (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((uHomSeq[l].var_tp (uHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  have heq : uHomSeq[l].substCons (uHomSeq[l].disp (uHomSeq[l'].disp X ≫ A) ≫ uHomSeq[l'].disp X) A
      (uHomSeq[l].var (uHomSeq[l'].disp X ≫ A))
      ((uHomSeq[l].var_tp (uHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) =
      uHomSeq[l].substWk (uHomSeq[l'].disp X) A (uHomSeq[l'].disp X ≫ A) rfl := by
    apply (uHomSeq[l].disp_pullback A).hom_ext
    · rw [substCons_var, substWk_var]
    · rw [substCons_disp, substWk_disp]
  cases heq
  refine ⟨hsn, ?_⟩
  funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)

private lemma mem_ofType_substWk_disp {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' lB : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    (lBlen : lB < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) (X : Γ.1 ⟶ uHomSeq[l'].Ty)
    {B : (Γ.snoc llen A).1 ⟶ uHomSeq[lB].Ty} {eB : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc llen A) lB eB lBlen) :
    uHomSeq[l].substWk (uHomSeq[l'].disp X) A (uHomSeq[l'].disp X ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc l'len X).snoc llen (uHomSeq[l'].disp X ≫ A)) lB
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) lBlen := by
  obtain ⟨hsb, hto⟩ := CSb_substWk_disp I llen l'len A X
  exact (I.mem_ofType_ofTerm_subst lBlen hsb hto).1 hB

private lemma B₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    B₂ ∈ I.ofType Γ₂A 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) := by
  have hB_var : uHomSeq[1].var Bty₁ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := bvar_zero_mem' I (by decide) Bty₁
  have hB_var2A : uHomSeq[0].disp A₂ ≫ uHomSeq[1].var Bty₁ ∈ I.ofTerm Γ₂A 1 (.bvar 1) :=
    bvar_succ_mem' I (by decide) (by decide) A₂ hB_var
  have ha_var2A : uHomSeq[0].var A₂ ∈ I.ofTerm Γ₂A 0 (.bvar 0) := bvar_zero_mem' I (by decide) A₂
  have hU_eq : uHomSeq[0].substWk (uHomSeq[0].disp A₂) A₂ (uHomSeq[0].disp A₂ ≫ A₂) rfl ≫
      (uHomSeq[0].substWk (uHomSeq[1].disp Bty₁) A₁ A₂ rfl ≫ (uHomSeq.homSucc 0).wkU Γ₁A.1) =
      (uHomSeq.homSucc 0).wkU (Γ₂A.snoc (by decide) (uHomSeq[0].disp A₂ ≫ A₂)).1 :=
    (Category.assoc ..).symm.trans ((uHomSeq.homSucc 0).comp_wkU _)
  have hU2AA : uHomSeq[0].substWk (uHomSeq[0].disp A₂) A₂ (uHomSeq[0].disp A₂ ≫ A₂) rfl ≫
      (uHomSeq[0].substWk (uHomSeq[1].disp Bty₁) A₁ A₂ rfl ≫ (uHomSeq.homSucc 0).wkU Γ₁A.1) ∈
      I.ofType (Γ₂A.snoc (by decide) (uHomSeq[0].disp A₂ ≫ A₂)) 1 (.univ 0) :=
    hU_eq.symm ▸ I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hB₂_code_app_tp : (uHomSeq[0].disp A₂ ≫ uHomSeq[1].var Bty₁) ≫ uHomSeq[1].tp =
      (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi
        (uHomSeq[0].substWk (uHomSeq[0].disp A₂) A₂ (uHomSeq[0].disp A₂ ≫ A₂) rfl ≫
          (uHomSeq[0].substWk (uHomSeq[1].disp Bty₁) A₁ A₂ rfl ≫ (uHomSeq.homSucc 0).wkU Γ₁A.1)) :=
    (Category.assoc (uHomSeq[0].disp A₂) (uHomSeq[1].var Bty₁) uHomSeq[1].tp).trans <|
      (congrArg (uHomSeq[0].disp A₂ ≫ ·)
        ((uHomSeq[1].var_tp Bty₁).trans
          ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp (uHomSeq[1].disp Bty₁) A₁ rfl _).symm)).trans <|
        ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp (uHomSeq[0].disp A₂) A₂ rfl _).symm
  have hB₂_code : B₂_code ∈ I.ofTerm Γ₂A 1 (.app 0 (.univ 0) (.bvar 1) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, uHomSeq[0].disp A₂ ≫ uHomSeq[1].var Bty₁, hB_var2A,
      uHomSeq[0].var A₂, ha_var2A, uHomSeq[0].disp A₂ ≫ A₂, uHomSeq[0].var_tp A₂, _, hU2AA,
      hB₂_code_app_tp,
      (app_disp_var_eq_unLam' (uHomSeq.polyPi 0 1 (by decide) (by decide))
        (uHomSeq[0].substWk (uHomSeq[1].disp Bty₁) A₁ A₂ rfl ≫ (uHomSeq.homSucc 0).wkU Γ₁A.1)
        (uHomSeq[1].var Bty₁)
        ((uHomSeq[1].var_tp Bty₁).trans
          ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp (uHomSeq[1].disp Bty₁) A₁ rfl _).symm)).symm⟩
  exact I.mem_ofType_el.2 ⟨by decide, B₂_code, hB₂_code, B₂_code_tp, rfl⟩

private lemma PiB₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    PiB₂ ∈ I.ofType Γ₂ 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) := by
  have hv₂ : uHomSeq[1].disp Bty₁ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) :=
    bvar_succ_mem' I (by decide) (by decide) Bty₁ (bvar_zero_mem' I (by decide) A₀)
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := mem_ofType_el_bvar' I hv₂
  exact I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, B₂, B₂_mem_ofType I, rfl⟩

private lemma PiB₃_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    PiB₃ ∈ I.ofType Γ₃ 0 (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
  have h := I.mem_ofType_wk (l' := 0) (by decide) (X := PiB₂) (PiB₂_mem_ofType I)
  have he : SynthLean.Expr.subst SynthLean.Expr.wk
      (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
    simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
      SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
  rwa [he] at h

private lemma PiB₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    PiB₄ ∈ I.ofType Γ₄ 0 (PiBExpr4 χ) := by
  have h := I.mem_ofType_wk (l' := 0) (by decide) (X := PiB₃) (PiB₃_mem_ofType I)
  have he : SynthLean.Expr.subst SynthLean.Expr.wk
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) =
      PiBExpr4 χ := by
    simp only [PiBExpr4, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
      SynthLean.Expr.ofRen, SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
  rwa [he] at h

private lemma wrapPi4_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {body : SynthLean.Expr χ} {T₄ : Γ₄.1 ⟶ uHomSeq[0].Ty}
    (hT₄ : T₄ ∈ I.ofType Γ₄ 0 body) :
    let t3 : Γ₃.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₃) T₄
    let t2 : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₂) t3
    let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := Bty₁) t2
    (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := A₀) t1 ∈
      I.ofType Γ₀ 1 (wrapPi4 body) := by
  intro t3 t2 t1
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := bvar_zero_mem' I (by decide) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by decide, vA₁, hv₁, vA₁_tp, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, (uHomSeq.homSucc 0).wkU Γ₁A.1, I.mem_ofType_univ.2 ⟨by decide, rfl⟩, rfl⟩
  have hPiB₂ := PiB₂_mem_ofType I
  have hPiB₃ := PiB₃_mem_ofType I
  have h3 : t3 ∈ I.ofType Γ₃ 0 _ := I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, T₄, hT₄, rfl⟩
  have h2 : t2 ∈ I.ofType Γ₂ 0 _ := I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, t3, h3, rfl⟩
  have h1 : t1 ∈ I.ofType Γ₁ 1 _ := I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, t2, h2, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, t1, h1, rfl⟩

private lemma Idfg₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := by
  have hPiB₄ := PiB₄_mem_ofType I
  have hf₃ : DiscreteU.var PiB₂ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := bvar_zero_mem' I (by decide) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := bvar_succ_mem' I (by decide) (by decide) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := bvar_zero_mem' I (by decide) PiB₃
  exact I.mem_ofType_Id.2 ⟨PiB₄, hPiB₄, f₄, hf₄, g₄, hg₄, f₄_tp, g₄_tp, rfl⟩

private lemma B₄A_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    B₄A ∈ I.ofType Γ₄A 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) := by
  let hwk1 := Interpretation.CSb.wk (I := I) (Γ := Γ₂) (by decide) PiB₂ false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk (I := I) (Γ := Γ₃) (by decide) PiB₃ false) hwk1
  let hwk3 := Interpretation.CSb.comp (Interpretation.CSb.wk (I := I) (Γ := Γ₄) (by decide) A₄ false) hwk2
  have hv0 : uHomSeq[0].var A₄ ∈ I.ofTerm Γ₄A 0 (.bvar 0) (by decide) := bvar_zero_mem' I (by decide) A₄
  let hsn := Interpretation.CSb.snoc' hwk3 (by decide) A₂ (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((uHomSeq[0].var_tp A₄).trans (Category.assoc _ _ _).symm) hv0
  have heq : uHomSeq[0].substCons (uHomSeq[0].disp A₄ ≫ σ₄₂) A₂ (uHomSeq[0].var A₄)
      ((uHomSeq[0].var_tp A₄).trans (Category.assoc _ _ _).symm) = wk₄₂ := by
    apply (uHomSeq[0].disp_pullback A₂).hom_ext
    · exact (substCons_var uHomSeq[0] ..).trans (substWk_var uHomSeq[0] σ₄₂ A₂ A₄ rfl).symm
    · exact (substCons_disp uHomSeq[0] ..).trans (substWk_disp uHomSeq[0] σ₄₂ A₂ A₄ rfl).symm
  cases heq
  have hto : hsn.toSb = SynthLean.Expr.snoc (fun n => SynthLean.Expr.bvar (n + 3)) (SynthLean.Expr.bvar 0) := by
    funext n; cases n <;> rfl
  have hsub := (I.mem_ofType_ofTerm_subst (l := 0) (by decide) hsn hto).1 (B₂_mem_ofType I)
  have he : SynthLean.Expr.subst (SynthLean.Expr.snoc (fun n => SynthLean.Expr.bvar (n + 3)) (SynthLean.Expr.bvar 0))
      (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) =
      (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)) : SynthLean.Expr χ) := by
    simp only [SynthLean.Expr.subst, SynthLean.Expr.snoc]
  rwa [he] at hsub

private lemma H₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    H₄ ∈ I.ofType Γ₄ 0 (HExpr4 χ) := by
  have hA₄ : A₄ ∈ I.ofType Γ₄ 0 (.el (.bvar 3)) := by
    have hv₁ := bvar_zero_mem' I (by decide) A₀
    have hv₂ := bvar_succ_mem' I (by decide) (by decide) Bty₁ hv₁
    have hv₃ := bvar_succ_mem' I (by decide) (by decide) PiB₂ hv₂
    have hv₄ := bvar_succ_mem' I (by decide) (by decide) PiB₃ hv₃
    have hv4_eq : uHomSeq[0].disp PiB₃ ≫ uHomSeq[0].disp PiB₂ ≫ uHomSeq[1].disp Bty₁ ≫ vA₁ =
        (σ₄₂ ≫ uHomSeq[1].disp Bty₁) ≫ vA₁ :=
      ((Category.assoc (uHomSeq[0].disp PiB₃) (uHomSeq[0].disp PiB₂) _).symm.trans
        (Category.assoc σ₄₂ (uHomSeq[1].disp Bty₁) vA₁).symm)
    have h4 : (σ₄₂ ≫ uHomSeq[1].disp Bty₁) ≫ vA₁ ∈ I.ofTerm Γ₄ 1 (.bvar 3) := hv4_eq ▸ hv₄
    have h := mem_ofType_el_bvar' I h4
    have hA4_eq : (σ₄₂ ≫ uHomSeq[1].disp Bty₁) ≫ A₁ = A₄ := Category.assoc σ₄₂ (uHomSeq[1].disp Bty₁) A₁
    exact hA4_eq ▸ h
  have hB₄A := B₄A_mem_ofType I
  have hB₄A_wk : uHomSeq[0].substWk (uHomSeq[0].disp A₄) A₄ (uHomSeq[0].disp A₄ ≫ A₄) rfl ≫ B₄A ∈
      I.ofType (Γ₄A.snoc (by decide) (uHomSeq[0].disp A₄ ≫ A₄)) 0
        (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) := by
    have h := mem_ofType_substWk_disp I (by decide) (by decide) (by decide) A₄ A₄ hB₄A
    have he : SynthLean.Expr.subst (SynthLean.Expr.up SynthLean.Expr.wk)
        (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) =
        (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0)) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hf₃ : DiscreteU.var PiB₂ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := bvar_zero_mem' I (by decide) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := bvar_succ_mem' I (by decide) (by decide) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := bvar_zero_mem' I (by decide) PiB₃
  have hf₄A : uHomSeq[0].disp A₄ ≫ f₄ ∈ I.ofTerm Γ₄A 0 (.bvar 2) :=
    bvar_succ_mem' I (by decide) (by decide) A₄ hf₄
  have hg₄A : uHomSeq[0].disp A₄ ≫ g₄ ∈ I.ofTerm Γ₄A 0 (.bvar 1) :=
    bvar_succ_mem' I (by decide) (by decide) A₄ hg₄
  have ha₄A : uHomSeq[0].var A₄ ∈ I.ofTerm Γ₄A 0 (.bvar 0) := bvar_zero_mem' I (by decide) A₄
  have hf_app_mem : f₄_app ∈ I.ofTerm Γ₄A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hf₄A, _, ha₄A, _, uHomSeq[0].var_tp A₄, _, hB₄A_wk,
      (Category.assoc (uHomSeq[0].disp A₄) f₄ DiscreteU.tp).trans <|
        (congrArg (uHomSeq[0].disp A₄ ≫ ·) (f₄_tp.trans PiB₄_eq)).trans
          (discreteMonomorphicPi.Pi_comp (uHomSeq[0].disp A₄) A₄ rfl B₄A).symm,
      (app_disp_var_eq_unLam' discreteMonomorphicPi B₄A f₄ (f₄_tp.trans PiB₄_eq)).symm⟩
  have hg_app_mem : g₄_app ∈ I.ofTerm Γ₄A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hg₄A, _, ha₄A, _, uHomSeq[0].var_tp A₄, _, hB₄A_wk,
      (Category.assoc (uHomSeq[0].disp A₄) g₄ DiscreteU.tp).trans <|
        (congrArg (uHomSeq[0].disp A₄ ≫ ·) (g₄_tp.trans PiB₄_eq)).trans
          (discreteMonomorphicPi.Pi_comp (uHomSeq[0].disp A₄) A₄ rfl B₄A).symm,
      (app_disp_var_eq_unLam' discreteMonomorphicPi B₄A g₄ (g₄_tp.trans PiB₄_eq)).symm⟩
  have hIdApp : IdApp₄A ∈ I.ofType Γ₄A 0
      (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_Id.2 ⟨B₄A, hB₄A, f₄_app, hf_app_mem, g₄_app, hg_app_mem, f₄_app_tp, g₄_app_tp, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₄, hA₄, IdApp₄A, hIdApp, rfl⟩

private lemma InvTy₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    InvTy₄ ∈ I.ofType Γ₄ 0 (InvTyExpr4 χ) := by
  have hH₄ := H₄_mem_ofType I
  have hIdfg₄ := Idfg₄_mem_ofType I
  have hK : DiscreteU.disp H₄ ≫ Idfg₄ ∈ I.ofType (Γ₄.snoc (by decide) H₄) 0 ((IdfgExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by decide) (X := H₄) hIdfg₄
  exact I.mem_ofType_pi.2 ⟨rfl, H₄, hH₄, DiscreteU.disp H₄ ≫ Idfg₄, hK, rfl⟩

theorem happlyT₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    happlyT₀ ∈ I.ofType Γ₀ 1 (happlyT₀Expr χ) := by
  have hIdfg₄ := Idfg₄_mem_ofType I
  have hH₄ := H₄_mem_ofType I
  have hHId : DiscreteU.disp Idfg₄ ≫ H₄ ∈ I.ofType (Γ₄.snoc (by decide) Idfg₄) 0 ((HExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by decide) (X := Idfg₄) hH₄
  have hHap : HapplyTy₄ ∈ I.ofType Γ₄ 0 (HapplyTyExpr4 χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Idfg₄, hIdfg₄, DiscreteU.disp Idfg₄ ≫ H₄, hHId, rfl⟩
  exact wrapPi4_mem_ofType I hHap

/-- Un-lambda a closed `hSem : Γ₀ ⟶ uHomSeq[1].Tm` of type `happlyT₀` four times to `Γ₄`. -/
def happly₄OfClosed (hSem : Γ₀.1 ⟶ uHomSeq[1].Tm)
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀) : Γ₄.1 ⟶ uHomSeq[0].Tm :=
  let t3 : Γ₃.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₃) HapplyTy₄
  let t2 : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₂) t3
  let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := Bty₁) t2
  let h₁ := (uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam t1 hSem hSem_tp
  let h₂ := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam t2 h₁ ((uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam_tp ..)
  let h₃ := discreteMonomorphicPi.unLam t3 h₂ ((uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..)
  discreteMonomorphicPi.unLam HapplyTy₄ h₃ (discreteMonomorphicPi.unLam_tp ..)

lemma happly₄OfClosed_tp (hSem : Γ₀.1 ⟶ uHomSeq[1].Tm)
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀) :
    happly₄OfClosed hSem hSem_tp ≫ DiscreteU.tp = HapplyTy₄ :=
  discreteMonomorphicPi.unLam_tp ..

private lemma unLam_mem_ofTerm_app {χ : Type*} (I : Interpretation χ uHomSeq)
    {l₁ l₂ : Nat} (hl₁ : l₁ < uHomSeq.length + 1) (hl₂ : l₂ < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[l₁].Ty} {B : (Γ.snoc hl₁ A).1 ⟶ uHomSeq[l₂].Ty}
    {eB eF : SynthLean.Expr χ}
    {f : Γ.1 ⟶ uHomSeq[max l₁ l₂].Tm}
    (hf_tp : f ≫ uHomSeq[max l₁ l₂].tp = (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B)
    (hf_mem : f ∈ I.ofTerm Γ (max l₁ l₂) eF (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    (hB_mem : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂) :
    (uHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf_tp ∈
      I.ofTerm (Γ.snoc hl₁ A) l₂
        (.app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eF.subst SynthLean.Expr.wk) (.bvar 0)) hl₂ := by
  have hf_wk : uHomSeq[l₁].disp A ≫ f ∈ I.ofTerm (Γ.snoc hl₁ A) (max l₁ l₂) (eF.subst SynthLean.Expr.wk)
      (Nat.max_lt.mpr ⟨hl₁, hl₂⟩) := I.mem_ofTerm_wk hl₁ (X := A) hf_mem
  have hv : uHomSeq[l₁].var A ∈ I.ofTerm (Γ.snoc hl₁ A) l₁ (.bvar 0) hl₁ := bvar_zero_mem' I hl₁ A
  have hB_wk : uHomSeq[l₁].substWk (uHomSeq[l₁].disp A) A (uHomSeq[l₁].disp A ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₁ A).snoc hl₁ (uHomSeq[l₁].disp A ≫ A)) l₂
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₂ :=
    mem_ofType_substWk_disp I hl₁ hl₁ hl₂ A A hB_mem
  refine I.mem_ofTerm_app.2 ⟨hl₁, uHomSeq[l₁].disp A ≫ f, hf_wk,
    uHomSeq[l₁].var A, hv, uHomSeq[l₁].disp A ≫ A, uHomSeq[l₁].var_tp A,
    _, hB_wk,
    (Category.assoc (uHomSeq[l₁].disp A) f _).trans <|
      (congrArg (uHomSeq[l₁].disp A ≫ ·) hf_tp).trans
        ((uHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (uHomSeq[l₁].disp A) A rfl B).symm,
    (app_disp_var_eq_unLam' (uHomSeq.polyPi l₁ l₂ hl₁ hl₂) B f hf_tp).symm⟩

theorem happly₄OfClosed_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {hVal : SynthLean.Expr χ} {hSem : Γ₀.1 ⟶ uHomSeq[1].Tm}
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀)
    (hSem_mem : hSem ∈ I.ofTerm Γ₀ 1 hVal) :
    happly₄OfClosed hSem hSem_tp ∈ I.ofTerm Γ₄ 0 (happlyApp4Expr hVal) := by
  have hIdfg₄ := Idfg₄_mem_ofType I
  have hH₄ := H₄_mem_ofType I
  have hHId : DiscreteU.disp Idfg₄ ≫ H₄ ∈ I.ofType (Γ₄.snoc (by decide) Idfg₄) 0 ((HExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by decide) (X := Idfg₄) hH₄
  have hHap : HapplyTy₄ ∈ I.ofType Γ₄ 0 (HapplyTyExpr4 χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Idfg₄, hIdfg₄, DiscreteU.disp Idfg₄ ≫ H₄, hHId, rfl⟩
  have hPiB₂ := PiB₂_mem_ofType I
  have hPiB₃ := PiB₃_mem_ofType I
  let t3 : Γ₃.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₃) HapplyTy₄
  let t2 : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (A := PiB₂) t3
  let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := Bty₁) t2
  have ht3 : t3 ∈ I.ofType Γ₃ 0 (happlyT₃Expr χ) := I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, HapplyTy₄, hHap, rfl⟩
  have ht2 : t2 ∈ I.ofType Γ₂ 0 (happlyT₂Expr χ) := I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, t3, ht3, rfl⟩
  have hv₁ := bvar_zero_mem' I (by decide) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) := I.mem_ofType_el.2 ⟨by decide, vA₁, hv₁, vA₁_tp, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, (uHomSeq.homSucc 0).wkU Γ₁A.1, I.mem_ofType_univ.2 ⟨by decide, rfl⟩, rfl⟩
  have ht1 : t1 ∈ I.ofType Γ₁ 1 (happlyT₁Expr χ) := I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, t2, ht2, rfl⟩
  have hm1 := unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by decide) (by decide) hSem_tp hSem_mem ht1
  have hm2 := unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 0) (by decide) (by decide)
    ((uHomSeq.polyPi 1 1 (by decide) (by decide)).unLam_tp ..) hm1 ht2
  have hm3 := unLam_mem_ofTerm_app I (l₁ := 0) (l₂ := 0) (by decide) (by decide)
    ((uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..) hm2 ht3
  exact unLam_mem_ofTerm_app I (l₁ := 0) (l₂ := 0) (by decide) (by decide)
    (discreteMonomorphicPi.unLam_tp ..) hm3 hHap

private lemma disp_disp_comp_eq_substWk_disp {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    {A B : Γ ⟶ DiscreteU.Ty} {σA : Δ ⟶ DiscreteU.Ty} (hσA : σ ≫ A = σA) :
    DiscreteU.disp σA ≫ σ ≫ B = DiscreteU.substWk σ A σA hσA ≫ DiscreteU.disp A ≫ B := by
  rw [← Category.assoc, ← substWk_disp DiscreteU σ A σA hσA, Category.assoc]

theorem funext₀₀T₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {happlyE : SynthLean.Expr χ}
    {happly₄ : Γ₄.1 ⟶ DiscreteU.Tm}
    (happly₄_tp : happly₄ ≫ DiscreteU.tp = HapplyTy₄)
    (hhap : happly₄ ∈ I.ofTerm Γ₄ 0 happlyE) :
    funext₀₀T₀ happly₄ happly₄_tp ∈ I.ofType Γ₀ 1 (funext₀₀Expr happlyE) := by
  have hH₄ := H₄_mem_ofType I
  have hIdfg₄ := Idfg₄_mem_ofType I
  have hInv₄ := InvTy₄_mem_ofType I
  have hInv₅ : InvTy₅ ∈ I.ofType Γ₅_inv1 0 ((InvTyExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by decide) (X := InvTy₄) hInv₄
  have hIdfg₅ := I.mem_ofType_wk (l' := 0) (by decide) (X := InvTy₄) hIdfg₄
  have hIdfg₆ : Idfg₆ ∈ I.ofType Γ₆_inv2 0 (((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := InvTy₅) hIdfg₅
    have heq : uHomSeq[0].disp InvTy₅ ≫ uHomSeq[0].disp InvTy₄ ≫ Idfg₄ = Idfg₆ :=
      (Category.assoc (uHomSeq[0].disp InvTy₅) (uHomSeq[0].disp InvTy₄) Idfg₄).symm
    exact heq ▸ h
  have hH₅ := I.mem_ofType_wk (l' := 0) (by decide) (X := InvTy₄) hH₄
  have hH₆ : H₆ ∈ I.ofType Γ₆_inv2 0 (((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := InvTy₅) hH₅
    have heq : uHomSeq[0].disp InvTy₅ ≫ uHomSeq[0].disp InvTy₄ ≫ H₄ = H₆ :=
      (Category.assoc (uHomSeq[0].disp InvTy₅) (uHomSeq[0].disp InvTy₄) H₄).symm
    exact heq ▸ h
  have hhap₅ := I.mem_ofTerm_wk (l' := 0) (by decide) (X := InvTy₄) hhap
  have hhap₆ : σ₆₄ ≫ happly₄ ∈ I.ofTerm Γ₆_inv2 0 ((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofTerm_wk (l' := 0) (by decide) (X := InvTy₅) hhap₅
    have heq : uHomSeq[0].disp InvTy₅ ≫ uHomSeq[0].disp InvTy₄ ≫ happly₄ = σ₆₄ ≫ happly₄ :=
      (Category.assoc (uHomSeq[0].disp InvTy₅) (uHomSeq[0].disp InvTy₄) happly₄).symm
    exact heq ▸ h
  have hinv1₅ := bvar_zero_mem' I (by decide) InvTy₄
  have hinv1₆ := bvar_succ_mem' I (by decide) (by decide) InvTy₅ hinv1₅
  have hinv2₆ := bvar_zero_mem' I (by decide) InvTy₅
  -- S1_ty membership
  let wk := SynthLean.Expr.wk (χ := χ)
  let Idfg42 := ((IdfgExpr4 χ).subst wk).subst wk
  let H42 := ((HExpr4 χ).subst wk).subst wk
  let hap42 := (happlyE.subst wk).subst wk
  have hIdfg₆P := I.mem_ofType_wk (l' := 0) (by decide) (X := Idfg₆) hIdfg₆
  have hH₆P := I.mem_ofType_wk (l' := 0) (by decide) (X := Idfg₆) hH₆
  have hhap₆P : (DiscreteU.disp Idfg₆ ≫ σ₆₄) ≫ happly₄ ∈ I.ofTerm Γ₆P 0 (hap42.subst wk) :=
    (Category.assoc (DiscreteU.disp Idfg₆) σ₆₄ happly₄).symm ▸
      I.mem_ofTerm_wk (l' := 0) (by decide) (X := Idfg₆) hhap₆
  have hp₆P_mem : p₆P ∈ I.ofTerm Γ₆P 0 (.bvar 0) := bvar_zero_mem' I (by decide) Idfg₆
  have hinv1₆P := bvar_succ_mem' I (by decide) (by decide) Idfg₆ hinv1₆
  have hH₆P_wk : DiscreteU.substWk (DiscreteU.disp Idfg₆ ≫ σ₆₄) Idfg₄ (DiscreteU.disp Idfg₆ ≫ Idfg₆)
      (Category.assoc ..) ≫ DiscreteU.disp Idfg₄ ≫ H₄ ∈
      I.ofType (Γ₆P.snoc (by decide) (DiscreteU.disp Idfg₆ ≫ Idfg₆)) 0 ((H42.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := DiscreteU.disp Idfg₆ ≫ Idfg₆) hH₆P
    have heq : DiscreteU.disp (DiscreteU.disp Idfg₆ ≫ Idfg₆) ≫ DiscreteU.disp Idfg₆ ≫ H₆ =
        DiscreteU.substWk (DiscreteU.disp Idfg₆ ≫ σ₆₄) Idfg₄ (DiscreteU.disp Idfg₆ ≫ Idfg₆)
          (Category.assoc ..) ≫ DiscreteU.disp Idfg₄ ≫ H₄ :=
      (congrArg (DiscreteU.disp (DiscreteU.disp Idfg₆ ≫ Idfg₆) ≫ ·)
          (Category.assoc (DiscreteU.disp Idfg₆) σ₆₄ H₄).symm).trans
        (disp_disp_comp_eq_substWk_disp (DiscreteU.disp Idfg₆ ≫ σ₆₄) (Category.assoc ..))
    exact heq ▸ h
  have hhap_p₆P_mem : hap_p₆P happly₄ happly₄_tp ∈
      I.ofTerm Γ₆P 0 (.app 0 ((H42.subst wk).subst wk) (hap42.subst wk) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hhap₆P, p₆P, hp₆P_mem, _, p₆P_tp, _, hH₆P_wk, _, rfl⟩
  have hIdfg₆P_wk : DiscreteU.substWk (DiscreteU.disp Idfg₆ ≫ σ₆₄) H₄ (DiscreteU.disp Idfg₆ ≫ H₆)
      (Category.assoc ..) ≫ DiscreteU.disp H₄ ≫ Idfg₄ ∈
      I.ofType (Γ₆P.snoc (by decide) (DiscreteU.disp Idfg₆ ≫ H₆)) 0 ((Idfg42.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := DiscreteU.disp Idfg₆ ≫ H₆) hIdfg₆P
    have heq : DiscreteU.disp (DiscreteU.disp Idfg₆ ≫ H₆) ≫ DiscreteU.disp Idfg₆ ≫ Idfg₆ =
        DiscreteU.substWk (DiscreteU.disp Idfg₆ ≫ σ₆₄) H₄ (DiscreteU.disp Idfg₆ ≫ H₆)
          (Category.assoc ..) ≫ DiscreteU.disp H₄ ≫ Idfg₄ :=
      (congrArg (DiscreteU.disp (DiscreteU.disp Idfg₆ ≫ H₆) ≫ ·)
          (Category.assoc (DiscreteU.disp Idfg₆) σ₆₄ Idfg₄).symm).trans
        (disp_disp_comp_eq_substWk_disp (DiscreteU.disp Idfg₆ ≫ σ₆₄) (Category.assoc ..))
    exact heq ▸ h
  have hinv1_hap_p₆P_mem : inv1_hap_p₆P happly₄ happly₄_tp ∈
      I.ofTerm Γ₆P 0 (.app 0 ((Idfg42.subst wk).subst wk) (.bvar 2)
        (.app 0 ((H42.subst wk).subst wk) (hap42.subst wk) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hinv1₆P, _, hhap_p₆P_mem, _, hap_p₆P_tp happly₄ happly₄_tp, _, hIdfg₆P_wk, _, rfl⟩
  have hS1 : S1_ty happly₄ happly₄_tp ∈
      I.ofType Γ₆_inv2 0 (.pi 0 0 Idfg42 (.Id (Idfg42.subst wk)
        (.app 0 ((Idfg42.subst wk).subst wk) (.bvar 2)
          (.app 0 ((H42.subst wk).subst wk) (hap42.subst wk) (.bvar 0))) (.bvar 0))) :=
    I.mem_ofType_pi.2 ⟨rfl, Idfg₆, hIdfg₆, _,
      I.mem_ofType_Id.2 ⟨_, hIdfg₆P, _, hinv1_hap_p₆P_mem, p₆P, hp₆P_mem, inv1_hap_p₆P_tp happly₄ happly₄_tp, p₆P_tp, rfl⟩, rfl⟩
  -- S2_ty membership
  have hIdfg₆H := I.mem_ofType_wk (l' := 0) (by decide) (X := H₆) hIdfg₆
  have hH₆H := I.mem_ofType_wk (l' := 0) (by decide) (X := H₆) hH₆
  have hhap₆H : (DiscreteU.disp H₆ ≫ σ₆₄) ≫ happly₄ ∈ I.ofTerm Γ₆H 0 (hap42.subst wk) :=
    (Category.assoc (DiscreteU.disp H₆) σ₆₄ happly₄).symm ▸
      I.mem_ofTerm_wk (l' := 0) (by decide) (X := H₆) hhap₆
  have hk₆H_mem : k₆H ∈ I.ofTerm Γ₆H 0 (.bvar 0) := bvar_zero_mem' I (by decide) H₆
  have hinv2₆H := bvar_succ_mem' I (by decide) (by decide) H₆ hinv2₆
  have hIdfg₆H_wk : DiscreteU.substWk (DiscreteU.disp H₆ ≫ σ₆₄) H₄ (DiscreteU.disp H₆ ≫ H₆)
      (Category.assoc ..) ≫ DiscreteU.disp H₄ ≫ Idfg₄ ∈
      I.ofType (Γ₆H.snoc (by decide) (DiscreteU.disp H₆ ≫ H₆)) 0 ((Idfg42.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := DiscreteU.disp H₆ ≫ H₆) hIdfg₆H
    have heq : DiscreteU.disp (DiscreteU.disp H₆ ≫ H₆) ≫ DiscreteU.disp H₆ ≫ Idfg₆ =
        DiscreteU.substWk (DiscreteU.disp H₆ ≫ σ₆₄) H₄ (DiscreteU.disp H₆ ≫ H₆)
          (Category.assoc ..) ≫ DiscreteU.disp H₄ ≫ Idfg₄ :=
      (congrArg (DiscreteU.disp (DiscreteU.disp H₆ ≫ H₆) ≫ ·)
          (Category.assoc (DiscreteU.disp H₆) σ₆₄ Idfg₄).symm).trans
        (disp_disp_comp_eq_substWk_disp (DiscreteU.disp H₆ ≫ σ₆₄) (Category.assoc ..))
    exact heq ▸ h
  have hinv2_k₆H_mem : inv2_k₆H ∈
      I.ofTerm Γ₆H 0 (.app 0 ((Idfg42.subst wk).subst wk) (.bvar 1) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hinv2₆H, k₆H, hk₆H_mem, _, k₆H_tp, _, hIdfg₆H_wk, _, rfl⟩
  have hH₆H_wk : DiscreteU.substWk (DiscreteU.disp H₆ ≫ σ₆₄) Idfg₄ (DiscreteU.disp H₆ ≫ Idfg₆)
      (Category.assoc ..) ≫ DiscreteU.disp Idfg₄ ≫ H₄ ∈
      I.ofType (Γ₆H.snoc (by decide) (DiscreteU.disp H₆ ≫ Idfg₆)) 0 ((H42.subst wk).subst wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by decide) (X := DiscreteU.disp H₆ ≫ Idfg₆) hH₆H
    have heq : DiscreteU.disp (DiscreteU.disp H₆ ≫ Idfg₆) ≫ DiscreteU.disp H₆ ≫ H₆ =
        DiscreteU.substWk (DiscreteU.disp H₆ ≫ σ₆₄) Idfg₄ (DiscreteU.disp H₆ ≫ Idfg₆)
          (Category.assoc ..) ≫ DiscreteU.disp Idfg₄ ≫ H₄ :=
      (congrArg (DiscreteU.disp (DiscreteU.disp H₆ ≫ Idfg₆) ≫ ·)
          (Category.assoc (DiscreteU.disp H₆) σ₆₄ H₄).symm).trans
        (disp_disp_comp_eq_substWk_disp (DiscreteU.disp H₆ ≫ σ₆₄) (Category.assoc ..))
    exact heq ▸ h
  have hhap_inv2_k₆H_mem : hap_inv2_k₆H happly₄ happly₄_tp ∈
      I.ofTerm Γ₆H 0 (.app 0 ((H42.subst wk).subst wk) (hap42.subst wk)
        (.app 0 ((Idfg42.subst wk).subst wk) (.bvar 1) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by decide, _, hhap₆H, _, hinv2_k₆H_mem, _, inv2_k₆H_tp, _, hH₆H_wk, _, rfl⟩
  have hS2 : S2_ty happly₄ happly₄_tp ∈
      I.ofType Γ₆_inv2 0 (.pi 0 0 H42 (.Id (H42.subst wk)
        (.app 0 ((H42.subst wk).subst wk) (hap42.subst wk)
          (.app 0 ((Idfg42.subst wk).subst wk) (.bvar 1) (.bvar 0))) (.bvar 0))) :=
    I.mem_ofType_pi.2 ⟨rfl, H₆, hH₆, _,
      I.mem_ofType_Id.2 ⟨_, hH₆H, _, hhap_inv2_k₆H_mem, k₆H, hk₆H_mem, hap_inv2_k₆H_tp happly₄ happly₄_tp, k₆H_tp, rfl⟩, rfl⟩
  have hS2_wk := I.mem_ofType_wk (l' := 0) (by decide) (X := S1_ty happly₄ happly₄_tp) hS2
  have hInner : IsEquivInner₆ happly₄ happly₄_tp ∈ I.ofType Γ₆_inv2 0 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, S1_ty happly₄ happly₄_tp, hS1, _, hS2_wk, rfl⟩
  have hMid : IsEquivMid₅ happly₄ happly₄_tp ∈ I.ofType Γ₅_inv1 0 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, InvTy₅, hInv₅, _, hInner, rfl⟩
  have hIsEquiv : IsEquiv₄ happly₄ happly₄_tp ∈ I.ofType Γ₄ 0 (isEquivExpr4 happlyE) :=
    I.mem_ofType_sigma.2 ⟨rfl, InvTy₄, hInv₄, _, hMid, rfl⟩
  exact wrapPi4_mem_ofType I hIsEquiv

end Bridge

end FunextEquivCtx

end GroupoidModel.SetModel
