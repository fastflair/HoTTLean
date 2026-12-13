module

public import HoTTLean.Groupoids.SetModelWitnesses

/-!
# Set-Univalence Witness (`HoTT0.setUv₀₀`) in `GroupoidModel.SetModel.uHomSeq`

Constructs a closed, `sorry`-free semantic witness for HoTT Book Axiom 2.10.3 (`HoTT0.setUv₀₀`)
in the Hofmann–Streicher set-univalent groupoid model `GroupoidModel.SetModel.uHomSeq`:

1. At level 1, `Id (Type₀) A B` has discrete fiber `A ≅ B` in `Core (AsSmall.{1} (Type 0))`
   (bijections in `Type 0`).
2. `ua₂ : Equiv₀₀ A B → Id (Type₀) A B` sends a bi-invertible map `⟨f, g, h, hgf, hfh⟩` to
   the isomorphism `⟨f, g, ...⟩ : A ≅ B` in `Type 0`.
3. For any `toEquiv₂ : Id (Type₀) A B → Equiv₀₀ A B` whose first projection on `refl A` is `id_A`,
   naturality along the canonical isomorphism `⟨⟨𝟙 *, 𝟙 A⟩, p⟩ : (A, A, 𝟙 A) ≅ (A, B, p)` in
   `Γ₂ . Id (Type₀) A B` forces `(toEquiv₂ p).1 = p.hom` without unfolding `UPath.jElim`.
4. Hence `ua₂ (toEquiv₂ p) = p` strictly (by `Iso.ext`) and `toEquiv₂ (ua₂ e) = e` strictly
   (since `isEquiv₀₀ f` is a subsingleton in `Type 0`), so both round-trip homotopies are `refl`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory ChosenTerminal
open Model.UnstructuredUniverse Interpretation

namespace GroupoidModel.SetModel

namespace SetUvCtx

/-! ## Section 1: Context `Γ₂ = () . (A : Type₀) . (B : Type₀)` and Type Formers -/

abbrev Γ₀ : uHomSeq.CObj := uHomSeq.nilCObj
abbrev U₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₀.1
abbrev Γ₁ : uHomSeq.CObj := Γ₀.snoc (by decide) U₀

abbrev vA₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var U₀
lemma vA₁_tp : vA₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1 :=
  (uHomSeq[1].var_tp U₀).trans ((uHomSeq.homSucc 0).comp_wkU _)

abbrev U₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₁.1
abbrev Γ₂ : uHomSeq.CObj := Γ₁.snoc (by decide) U₁

abbrev vA₂ : Γ₂.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].disp U₁ ≫ vA₁
lemma vA₂_tp : vA₂ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₂.1 :=
  (Category.assoc ..).trans ((congrArg (uHomSeq[1].disp U₁ ≫ ·) vA₁_tp).trans ((uHomSeq.homSucc 0).comp_wkU _))

abbrev vB₂ : Γ₂.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var U₁
lemma vB₂_tp : vB₂ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₂.1 :=
  (uHomSeq[1].var_tp U₁).trans ((uHomSeq.homSucc 0).comp_wkU _)

def A₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by decide) vA₁ vA₁_tp
def A₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq[1].disp U₁ ≫ A₁
def B₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by decide) vB₂ vB₂_tp

lemma A₂_eq_el : A₂ = uHomSeq.el (by decide) vA₂ vA₂_tp :=
  uHomSeq.comp_el (by decide) (uHomSeq[1].disp U₁) vA₁ vA₁_tp

/-- Identity type `Id (Type₀) A B` in `U.{1, 4}` over `Γ₂`. -/
def IdAB₂ : Γ₂.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.idIntro 1 (by decide)).Id vA₂ vB₂ vA₂_tp vB₂_tp

/-- Function types `A → B` and `B → A` in `DiscreteU` over `Γ₂`. -/
def FunAB₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (DiscreteU.disp A₂ ≫ B₂)
def FunBA₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := discreteMonomorphicPi.Pi (DiscreteU.disp B₂ ≫ A₂)

/-- `g (f a)` term in `DiscreteU.ext A` used by `isSection₀₀Ty`. -/
def isSection₀₀_gfa {Δ : Ctx.{4}} {A B : Δ ⟶ uHomSeq[0].Ty}
    (f : Δ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (g : Δ ⟶ DiscreteU.Tm) (hg : g ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp B ≫ A)) :
    DiscreteU.ext A ⟶ DiscreteU.Tm :=
  let dA : DiscreteU.ext A ⟶ Δ := DiscreteU.disp A
  let fa : DiscreteU.ext A ⟶ DiscreteU.Tm := discreteMonomorphicPi.unLam (dA ≫ B) f hf
  have hfa_tp : fa ≫ DiscreteU.tp = dA ≫ B := discreteMonomorphicPi.unLam_tp ..
  discreteMonomorphicPi.app
    (DiscreteU.substWk dA B (dA ≫ B) rfl ≫ DiscreteU.disp B ≫ A)
    (dA ≫ g)
    ((Category.assoc ..).trans <|
      (congrArg (dA ≫ ·) hg).trans (discreteMonomorphicPi.Pi_comp dA B rfl (DiscreteU.disp B ≫ A)).symm)
    fa hfa_tp

lemma isSection₀₀_gfa_tp {Δ : Ctx.{4}} {A B : Δ ⟶ uHomSeq[0].Ty}
    (f : Δ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (g : Δ ⟶ DiscreteU.Tm) (hg : g ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp B ≫ A)) :
    isSection₀₀_gfa f hf g hg ≫ DiscreteU.tp = DiscreteU.disp A ≫ A :=
  (discreteMonomorphicPi.app_tp ..).trans <|
    FunextEquivCtx.app_const_tp_aux (DiscreteU.disp A) rfl _ (discreteMonomorphicPi.unLam_tp ..)

/-- `isSection₀₀ f g` in `DiscreteU` over any context `Δ` with `A, B, f, g`. -/
def isSection₀₀Ty {Δ : Ctx.{4}} {A B : Δ ⟶ uHomSeq[0].Ty}
    (f : Δ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (g : Δ ⟶ DiscreteU.Tm) (hg : g ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp B ≫ A)) :
    Δ ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi (A := A)
    (discreteId (isSection₀₀_gfa f hf g hg) (DiscreteU.var A)
      (isSection₀₀_gfa_tp f hf g hg) (DiscreteU.var_tp A))

/-- Context `Γ₂ . (f : A → B) . (g : B → A) . (h : B → A)` for `Equiv₀₀ A B`. -/
abbrev Γ₂f : uHomSeq.CObj := Γ₂.snoc (by decide) FunAB₂
abbrev A₂f : Γ₂f.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp FunAB₂ ≫ A₂
abbrev B₂f : Γ₂f.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp FunAB₂ ≫ B₂
abbrev FunBA₂f : Γ₂f.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp FunAB₂ ≫ FunBA₂

abbrev Γ₂fg : uHomSeq.CObj := Γ₂f.snoc (by decide) FunBA₂f
abbrev FunBA₂fg : Γ₂fg.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp FunBA₂f ≫ FunBA₂f

abbrev Γ₂fgh : uHomSeq.CObj := Γ₂fg.snoc (by decide) FunBA₂fg
abbrev σ_fgh : Γ₂fgh.1 ⟶ Γ₂.1 :=
  DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f ≫ DiscreteU.disp FunAB₂

abbrev A₂fgh : Γ₂fgh.1 ⟶ uHomSeq[0].Ty := σ_fgh ≫ A₂
abbrev B₂fgh : Γ₂fgh.1 ⟶ uHomSeq[0].Ty := σ_fgh ≫ B₂

abbrev f_fgh : Γ₂fgh.1 ⟶ DiscreteU.Tm :=
  DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f ≫ DiscreteU.var FunAB₂
abbrev g_fgh : Γ₂fgh.1 ⟶ DiscreteU.Tm :=
  DiscreteU.disp FunBA₂fg ≫ DiscreteU.var FunBA₂f
abbrev h_fgh : Γ₂fgh.1 ⟶ DiscreteU.Tm :=
  DiscreteU.var FunBA₂fg

lemma disp_FunAB_eq {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₂.1) :
    σ ≫ FunAB₂ = discreteMonomorphicPi.Pi (DiscreteU.disp (σ ≫ A₂) ≫ (σ ≫ B₂)) := by
  dsimp only [FunAB₂]
  refine (discreteMonomorphicPi.Pi_comp σ A₂ rfl (DiscreteU.disp A₂ ≫ B₂)).symm.trans ?_
  exact congrArg (discreteMonomorphicPi.Pi (A := σ ≫ A₂)) <|
    ((Category.assoc ..).symm.trans (congrArg (· ≫ B₂) (substWk_disp DiscreteU σ A₂ (σ ≫ A₂) rfl))).trans
      (Category.assoc ..)

lemma disp_FunBA_eq {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₂.1) :
    σ ≫ FunBA₂ = discreteMonomorphicPi.Pi (DiscreteU.disp (σ ≫ B₂) ≫ (σ ≫ A₂)) := by
  dsimp only [FunBA₂]
  refine (discreteMonomorphicPi.Pi_comp σ B₂ rfl (DiscreteU.disp B₂ ≫ A₂)).symm.trans ?_
  exact congrArg (discreteMonomorphicPi.Pi (A := σ ≫ B₂)) <|
    ((Category.assoc ..).symm.trans (congrArg (· ≫ A₂) (substWk_disp DiscreteU σ B₂ (σ ≫ B₂) rfl))).trans
      (Category.assoc ..)

lemma f_fgh_tp : f_fgh ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A₂fgh ≫ B₂fgh) := by
  refine (Category.assoc ..).trans ?_
  refine (congrArg (DiscreteU.disp FunBA₂fg ≫ ·)
    ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂)))).trans ?_
  exact (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans <|
    (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunAB₂).symm.trans <|
      disp_FunAB_eq σ_fgh

lemma g_fgh_tp : g_fgh ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp B₂fgh ≫ A₂fgh) := by
  refine (Category.assoc ..).trans ?_
  refine (congrArg (DiscreteU.disp FunBA₂fg ≫ ·) (DiscreteU.var_tp FunBA₂f)).trans ?_
  exact (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans <|
    (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunBA₂).symm.trans <|
      disp_FunBA_eq σ_fgh

lemma h_fgh_tp : h_fgh ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp B₂fgh ≫ A₂fgh) := by
  refine (DiscreteU.var_tp FunBA₂fg).trans ?_
  exact (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans <|
    (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunBA₂).symm.trans <|
      disp_FunBA_eq σ_fgh

def Sec1_fgh : Γ₂fgh.1 ⟶ uHomSeq[0].Ty := isSection₀₀Ty f_fgh f_fgh_tp g_fgh g_fgh_tp
def Sec2_fgh : Γ₂fgh.1 ⟶ uHomSeq[0].Ty := isSection₀₀Ty h_fgh h_fgh_tp f_fgh f_fgh_tp

def IsEquivInner_fgh : Γ₂fgh.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig (DiscreteU.disp Sec1_fgh ≫ Sec2_fgh)

def IsEquivMid_fg : Γ₂fg.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig (A := FunBA₂fg) IsEquivInner_fgh

def IsEquiv₀₀_f : Γ₂f.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig (A := FunBA₂f) IsEquivMid_fg

/-- `Equiv₀₀ A B := Σ (f : A → B), isEquiv₀₀ f` in `DiscreteU` over `Γ₂`. -/
def EquivAB₂ : Γ₂.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicSig.Sig (A := FunAB₂) IsEquiv₀₀_f

/-- `Id (Type₀) A B → Equiv₀₀ A B` in `U.{1, 4}` over `Γ₂`. -/
def ToEquivTy₂ : Γ₂.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi (A := IdAB₂) (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)

/-- `Equiv₀₀ A B → Id (Type₀) A B` in `U.{1, 4}` over `Γ₂`. -/
def UaTy₂ : Γ₂.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi (A := EquivAB₂) (uHomSeq[0].disp EquivAB₂ ≫ IdAB₂)

/-! ## Section 2: Fiber Readout for `A₂`, `B₂`, `IdAB₂`, `EquivAB₂` -/

lemma wkU_forget_eq {Δ : Ctx.{4}} {t : Δ ⟶ uHomSeq[1].Tm}
    (ht : t ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ) :
    toCoreAsSmallEquiv t ⋙ PGrpd.forgetToGrpd.{1, 1} =
      toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ) :=
  congrArg toCoreAsSmallEquiv ht

lemma toCoreAsSmallEquiv_wkU_obj {Δ : Ctx.{4}} (x : Δ) :
    (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).obj x =
      Grpd.of (Core (AsSmall.{1} (Type 0))) := by
  change (toCoreAsSmallEquiv asSmallSetClosedType).obj ⟨⟨⟩⟩ = _
  dsimp only [asSmallSetClosedType]
  rw [Equiv.apply_symm_apply]; rfl

lemma grpd_eqToHom_inv_obj {G H : Grpd.{1, 1}} (h : G = H) (a : G) :
    (eqToHom h.symm : H ⥤ G).obj ((eqToHom h : G ⥤ H).obj a) = a := by
  subst h; rfl

/-- Underlying `Type 0` set of a `U.{1, 4}` term `t` of type `wkU Δ` at `x : Δ`. -/
def elObj {Δ : Ctx.{4}} (t : Δ ⟶ uHomSeq[1].Tm) (ht : t ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (x : Δ) : Type 0 :=
  (toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).obj x

/-- Direct identification: the `Core (AsSmall.{1} (Type 0))` object of `t` at `x` has
underlying `Type 0` set equal to `elObj t ht x`. -/
lemma elObj_eq_down {Δ : Ctx.{4}} (t : Δ ⟶ uHomSeq[1].Tm)
    (ht : t ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ) (x : Δ) :
    elObj t ht x =
      AsSmall.down.obj ((eqToHom (toCoreAsSmallEquiv_wkU_obj x) :
        _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj
        (PGrpd.objFiber' (wkU_forget_eq ht) x)).of := by
  have hlift : uHomSeq.el (by decide) t ht ≫ isoExtAsSmallSetClosedType.hom ≫ U.{1, 4}.var asSmallSetClosedType = t :=
    (Category.assoc ..).symm.trans ((uHomSeq.homSucc 0).U_pb.lift_fst t (isTerminal.from Δ) ht)
  have hfib : HEq (PGrpd.objFiber' (wkU_forget_eq ht) x)
      (Core.mk (AsSmall.up.obj (elObj t ht x) : AsSmall.{1} (Type 0))) := by
    refine (PGrpd.objFiber'_heq (wkU_forget_eq ht)).trans ?_
    have aux : ∀ (s : Δ ⟶ U.{1, 4}.Tm),
        s = uHomSeq.el (by decide) t ht ≫ isoExtAsSmallSetClosedType.hom ≫ U.{1, 4}.var asSmallSetClosedType →
        HEq ((toCoreAsSmallEquiv s).obj x).fiber
          (Core.mk (AsSmall.up.obj (elObj t ht x) : AsSmall.{1} (Type 0))) := by
      rintro _ rfl; rfl
    exact aux t hlift.symm
  have hcast : ∀ (G : Grpd.{1, 1}) (hG : G = Grpd.of (Core (AsSmall.{1} (Type 0)))) (a : G),
      HEq a ((eqToHom hG : G ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj a) := by
    rintro _ rfl a; rfl
  have heq_core : (eqToHom (toCoreAsSmallEquiv_wkU_obj x) :
      _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj (PGrpd.objFiber' (wkU_forget_eq ht) x) =
      Core.mk (AsSmall.up.obj (elObj t ht x) : AsSmall.{1} (Type 0)) :=
    eq_of_heq ((hcast _ (toCoreAsSmallEquiv_wkU_obj x) _).symm.trans hfib)
  rw [heq_core]; rfl

/-- Convert an isomorphism `e : elObj t₀ ht₀ x ≅ elObj t₁ ht₁ x` in `Type 0` to a morphism
in `Core (AsSmall.{1} (Type 0))` between the corresponding `PGrpd.objFiber'` objects. -/
def isoToCoreHom {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (x : Δ) (e : elObj t₀ ht₀ x ≅ elObj t₁ ht₁ x) :
    PGrpd.objFiber' (wkU_forget_eq ht₀) x ⟶ PGrpd.objFiber' (wkU_forget_eq ht₁) x :=
  let heq := toCoreAsSmallEquiv_wkU_obj x
  let c0 : Core (AsSmall.{1} (Type 0)) := (eqToHom heq : _ ⥤ _).obj (PGrpd.objFiber' (wkU_forget_eq ht₀) x)
  let c1 : Core (AsSmall.{1} (Type 0)) := (eqToHom heq : _ ⥤ _).obj (PGrpd.objFiber' (wkU_forget_eq ht₁) x)
  let e' : AsSmall.down.obj c0.of ≅ AsSmall.down.obj c1.of :=
    (eqToIso (elObj_eq_down t₀ ht₀ x)).symm ≪≫ e ≪≫ eqToIso (elObj_eq_down t₁ ht₁ x)
  let f : c0 ⟶ c1 := ⟨AsSmall.up.mapIso.{_, _, 1} e'⟩
  eqToHom (grpd_eqToHom_inv_obj heq (PGrpd.objFiber' (wkU_forget_eq ht₀) x)).symm ≫
    (eqToHom heq.symm : _ ⥤ _).map f ≫
    eqToHom (grpd_eqToHom_inv_obj heq (PGrpd.objFiber' (wkU_forget_eq ht₁) x))

/-- Convert a morphism in `Core (AsSmall.{1} (Type 0))` back to an isomorphism in `Type 0`. -/
def coreHomToIso {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (x : Δ)
    (p : PGrpd.objFiber' (wkU_forget_eq ht₀) x ⟶ PGrpd.objFiber' (wkU_forget_eq ht₁) x) :
    elObj t₀ ht₀ x ≅ elObj t₁ ht₁ x :=
  let f := (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ _).map p
  eqToIso (elObj_eq_down t₀ ht₀ x) ≪≫ AsSmall.down.mapIso f.iso ≪≫ (eqToIso (elObj_eq_down t₁ ht₁ x)).symm

lemma coreHomToIso_hom_apply {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (x : Δ) (p : PGrpd.objFiber' (wkU_forget_eq ht₀) x ⟶ PGrpd.objFiber' (wkU_forget_eq ht₁) x)
    (a : elObj t₀ ht₀ x) :
    (coreHomToIso ht₀ ht₁ x p).hom a =
      (eqToIso (elObj_eq_down t₁ ht₁ x)).symm.hom
        (AsSmall.down.map (((eqToHom (toCoreAsSmallEquiv_wkU_obj x) :
          _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map p).iso.hom)
          ((eqToIso (elObj_eq_down t₀ ht₀ x)).hom a)) := rfl

lemma coreHomToIso_isoToCoreHom {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (x : Δ) (e : elObj t₀ ht₀ x ≅ elObj t₁ ht₁ x) :
    coreHomToIso ht₀ ht₁ x (isoToCoreHom ht₀ ht₁ x e) = e := by
  dsimp only [coreHomToIso, isoToCoreHom]
  have hgen : ∀ (G : Grpd.{1, 1}) (heq : G = Grpd.of (Core (AsSmall.{1} (Type 0))))
      (a b : G) (X Y : Type 0)
      (h0 : X = AsSmall.down.obj ((eqToHom heq : _ ⥤ _).obj a).of)
      (h1 : Y = AsSmall.down.obj ((eqToHom heq : _ ⥤ _).obj b).of)
      (e : X ≅ Y),
      eqToIso h0 ≪≫ AsSmall.down.mapIso
        ((eqToHom heq : _ ⥤ _).map
          (eqToHom (grpd_eqToHom_inv_obj heq a).symm ≫
            (eqToHom heq.symm : _ ⥤ _).map
              (⟨AsSmall.up.mapIso.{_, _, 1} ((eqToIso h0).symm ≪≫ e ≪≫ eqToIso h1)⟩ :
                (eqToHom heq : _ ⥤ _).obj a ⟶ (eqToHom heq : _ ⥤ _).obj b) ≫
            eqToHom (grpd_eqToHom_inv_obj heq b))).iso ≪≫ (eqToIso h1).symm = e := by
    rintro _ rfl a b _ _ rfl rfl e
    ext u; rfl
  exact hgen _ (toCoreAsSmallEquiv_wkU_obj x) _ _ _ _ (elObj_eq_down t₀ ht₀ x) (elObj_eq_down t₁ ht₁ x) e

lemma isoToCoreHom_coreHomToIso {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (x : Δ)
    (p : PGrpd.objFiber' (wkU_forget_eq ht₀) x ⟶ PGrpd.objFiber' (wkU_forget_eq ht₁) x) :
    isoToCoreHom ht₀ ht₁ x (coreHomToIso ht₀ ht₁ x p) = p := by
  dsimp only [coreHomToIso, isoToCoreHom]
  have hgen : ∀ (G : Grpd.{1, 1}) (heq : G = Grpd.of (Core (AsSmall.{1} (Type 0))))
      (a b : G) (X Y : Type 0)
      (h0 : X = AsSmall.down.obj ((eqToHom heq : _ ⥤ _).obj a).of)
      (h1 : Y = AsSmall.down.obj ((eqToHom heq : _ ⥤ _).obj b).of)
      (p : a ⟶ b),
      eqToHom (grpd_eqToHom_inv_obj heq a).symm ≫
        (eqToHom heq.symm : _ ⥤ _).map
          (⟨AsSmall.up.mapIso.{_, _, 1}
            ((eqToIso h0).symm ≪≫ (eqToIso h0 ≪≫ AsSmall.down.mapIso ((eqToHom heq : _ ⥤ _).map p).iso ≪≫ (eqToIso h1).symm) ≪≫ eqToIso h1)⟩ :
            (eqToHom heq : _ ⥤ _).obj a ⟶ (eqToHom heq : _ ⥤ _).obj b) ≫
        eqToHom (grpd_eqToHom_inv_obj heq b) = p := by
    rintro _ rfl a b _ _ rfl rfl p
    simp only [eqToHom_refl, Grpd.id_eq_id, Functor.id_map]
    rfl
  exact hgen _ (toCoreAsSmallEquiv_wkU_obj x) _ _ _ _ (elObj_eq_down t₀ ht₀ x) (elObj_eq_down t₁ ht₁ x) p

/-! ## Section 3: Univalence Inverse `ua₂ : Equiv₀₀ A B → Id (Type₀) A B` -/

/-- Unpack an element of `(toCoreAsSmallEquiv EquivAB₂).obj x` into a function `f : A → B`,
left inverse `g : B → A`, right inverse `h : B → A`, and pointwise equations `g (f a) = a`
and `f (h b) = b`. -/
structure EquivData (A B : Type 0) where
  f : A → B
  g : B → A
  h : B → A
  hgf : ∀ a, g (f a) = a
  hfh : ∀ b, f (h b) = b

/-- Any `EquivData A B` yields an isomorphism `A ≅ B` in `Type 0` with `.hom = f`. -/
def EquivData.toIso {A B : Type 0} (d : EquivData A B) : A ≅ B where
  hom := TypeCat.ofHom d.f
  inv := TypeCat.ofHom d.g
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun a => d.hgf a
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun b => by
    change d.f (d.g b) = b
    calc d.f (d.g b) = d.f (d.g (d.f (d.h b))) := by rw [d.hfh b]
      _ = d.f (d.h b) := by rw [d.hgf (d.h b)]
      _ = b := d.hfh b

/-- Two `EquivData A B` with the same `.f` are strictly equal!
This is the set-level proof that `isEquiv₀₀ f` is a proposition (subsingleton) in `Type 0`. -/
lemma EquivData.ext_f {A B : Type 0} {d₁ d₂ : EquivData A B} (hf : d₁.f = d₂.f) : d₁ = d₂ := by
  cases d₁ with | mk f₁ g₁ h₁ hgf₁ hfh₁ =>
  cases d₂ with | mk f₂ g₂ h₂ hgf₂ hfh₂ =>
  dsimp only at hf
  subst hf
  have hg : g₁ = g₂ := by
    funext b
    calc g₁ b = g₁ (f₁ (h₂ b)) := by rw [hfh₂ b]
      _ = h₂ b := hgf₁ (h₂ b)
      _ = g₂ (f₁ (h₂ b)) := (hgf₂ (h₂ b)).symm
      _ = g₂ b := by rw [hfh₂ b]
  have hh : h₁ = h₂ := by
    funext b
    calc h₁ b = g₁ (f₁ (h₁ b)) := (hgf₁ (h₁ b)).symm
      _ = g₁ b := by rw [hfh₁ b]
      _ = g₁ (f₁ (h₂ b)) := by rw [hfh₂ b]
      _ = h₂ b := hgf₁ (h₂ b)
  subst hg; subst hh; rfl

private lemma secOfTm_unLam_const {Δ : Ctx.{4}} {A B : Δ ⟶ DiscreteU.Ty}
    (f : Δ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (x : Δ) (a : (toCoreAsSmallEquiv A).obj x) :
    secOfTm (discreteMonomorphicPi.unLam (DiscreteU.disp A ≫ B) f hf)
      (discreteMonomorphicPi.unLam_tp ..) ⟨x, Discrete.mk a⟩ =
    piSecOfTm f hf x a := by
  dsimp only [discreteMonomorphicPi]
  exact secOfTm_tmOfSec (DiscreteU.disp A ≫ B) _ _ ⟨x, Discrete.mk a⟩

lemma secOfTm_cast_eqToHom {Δ : Ctx.{4}} {A₁ A₂ : Δ ⟶ DiscreteU.Ty} (hA : A₁ = A₂)
    (t : Δ ⟶ DiscreteU.Tm) (h₁ : t ≫ DiscreteU.tp = A₁) (h₂ : t ≫ DiscreteU.tp = A₂) (x : Δ) :
    (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) hA) :
      (toCoreAsSmallEquiv A₁).obj x ⟶ (toCoreAsSmallEquiv A₂).obj x) (secOfTm t h₁ x) =
    secOfTm t h₂ x := by
  subst hA; rfl

lemma secOfTm_var {Δ : Ctx.{4}} (A : Δ ⟶ DiscreteU.Ty) (x : Δ) (a : (toCoreAsSmallEquiv A).obj x) :
    secOfTm (DiscreteU.var A) (DiscreteU.var_tp A) ⟨x, Discrete.mk a⟩ = a := by
  dsimp only [secOfTm]
  have h1 : PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp A)) ⟨x, Discrete.mk a⟩ = Discrete.mk a := by
    apply eq_of_heq
    refine (PGrpd.objFiber'_heq (tm_forget_eq (DiscreteU.var_tp A))).trans ?_
    have hvar : DiscreteU.var A ≫ embed.mapTm = U.{0, 4}.var (A ≫ embed.mapTy) :=
      embed.pb.lift_fst ..
    have aux : ∀ (t : DiscreteU.ext A ⟶ U.{0, 4}.Tm), t = U.{0, 4}.var (A ≫ embed.mapTy) →
        HEq ((toCoreAsSmallEquiv t).obj ⟨x, Discrete.mk a⟩).fiber (Discrete.mk a) := by
      rintro _ rfl; rfl
    exact aux _ hvar
  exact congrArg Discrete.as h1

lemma DiscreteU_sec_obj {Δ : Ctx.{4}} (A : Δ ⟶ DiscreteU.Ty)
    (t : Δ ⟶ DiscreteU.Tm) (ht : t ≫ DiscreteU.tp = A) (x : Δ) :
    (DiscreteU.sec A t ht).obj x = ⟨x, Discrete.mk (secOfTm t ht x)⟩ := by
  have hbase : ((DiscreteU.sec A t ht).obj x).base = x := by
    have hdisp := DiscreteU.sec_disp A t ht
    exact congrArg (fun F : Δ ⟶ Δ => F.obj x) hdisp
  have hvar := DiscreteU.sec_var A t ht
  have hsc := secOfTm_comp (DiscreteU.sec A t ht) (DiscreteU.var A) (DiscreteU.var_tp A) x
  have htp_eq : DiscreteU.sec A t ht ≫ DiscreteU.disp A ≫ A = A :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A) (DiscreteU.sec_disp A t ht)).trans (Category.id_comp A))
  have hcast := secOfTm_cast_eqToHom htp_eq (DiscreteU.sec A t ht ≫ DiscreteU.var A)
    ((Category.assoc ..).trans (congrArg _ (DiscreteU.var_tp A)))
    (((Category.assoc ..).trans (congrArg _ (DiscreteU.var_tp A))).trans htp_eq) x
  have heq_tm : ∀ (s₁ s₂ : Δ ⟶ DiscreteU.Tm) (hs : s₁ = s₂)
      (h₁ : s₁ ≫ DiscreteU.tp = A) (h₂ : s₂ ≫ DiscreteU.tp = A),
      secOfTm s₁ h₁ x = secOfTm s₂ h₂ x := by
    rintro _ _ rfl _ _; rfl
  have hsec_eq : secOfTm (DiscreteU.sec A t ht ≫ DiscreteU.var A)
      (((Category.assoc ..).trans (congrArg _ (DiscreteU.var_tp A))).trans htp_eq) x =
      secOfTm t ht x := heq_tm _ _ hvar _ ht
  have hfib_val : ∀ (p : DiscreteU.ext A) (hp : p.base = x)
      (he : (toCoreAsSmallEquiv (DiscreteU.disp A ≫ A)).obj p = (toCoreAsSmallEquiv A).obj x),
      (eqToHom he : _ ⟶ _) (secOfTm (DiscreteU.var A) (DiscreteU.var_tp A) p) = secOfTm t ht x →
      p = ⟨x, Discrete.mk (secOfTm t ht x)⟩ := by
    rintro ⟨b, ⟨a⟩⟩ rfl he hval
    have h1 := (typeCat_eqToHom_refl he _).symm.trans hval
    have h2 := (secOfTm_var A b a).symm.trans h1
    exact congrArg (fun a' => (⟨b, Discrete.mk a'⟩ : DiscreteU.ext A)) h2
  exact hfib_val ((DiscreteU.sec A t ht).obj x) hbase _
    ((congrArg (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) htp_eq) : _ ⟶ _) hsc.symm).trans
      (hcast.trans hsec_eq))

lemma secOfTm_isSection₀₀_gfa {Δ : Ctx.{4}} {A B : Δ ⟶ DiscreteU.Ty}
    (f : Δ ⟶ DiscreteU.Tm) (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (g : Δ ⟶ DiscreteU.Tm) (hg : g ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp B ≫ A))
    (x : Δ) (a : (toCoreAsSmallEquiv A).obj x) :
    secOfTm (isSection₀₀_gfa f hf g hg) (isSection₀₀_gfa_tp f hf g hg) ⟨x, Discrete.mk a⟩ =
      piSecOfTm g hg x (piSecOfTm f hf x a) := by
  let f_un := discreteMonomorphicPi.unLam (DiscreteU.disp A ≫ B) f hf
  let hf_un : f_un ≫ DiscreteU.tp = DiscreteU.disp A ≫ B := discreteMonomorphicPi.unLam_tp ..
  let g_un := discreteMonomorphicPi.unLam (DiscreteU.disp B ≫ A) g hg
  let hg_un : g_un ≫ DiscreteU.tp = DiscreteU.disp B ≫ A := discreteMonomorphicPi.unLam_tp ..
  let sw := DiscreteU.substWk (DiscreteU.disp A) B (DiscreteU.disp A ≫ B) rfl
  let secf := DiscreteU.sec (DiscreteU.disp A ≫ B) f_un hf_un
  let σ : DiscreteU.ext A ⟶ DiscreteU.ext B := secf ≫ sw
  have hdg : (DiscreteU.disp A ≫ g) ≫ DiscreteU.tp =
      discreteMonomorphicPi.Pi (sw ≫ DiscreteU.disp B ≫ A) :=
    (Category.assoc ..).trans <|
      (congrArg (DiscreteU.disp A ≫ ·) hg).trans
        (discreteMonomorphicPi.Pi_comp (DiscreteU.disp A) B rfl (DiscreteU.disp B ≫ A)).symm
  have hcomp_eq : isSection₀₀_gfa f hf g hg = σ ≫ g_un := by
    change secf ≫ discreteMonomorphicPi.unLam (sw ≫ DiscreteU.disp B ≫ A) (DiscreteU.disp A ≫ g) hdg =
      (secf ≫ sw) ≫ g_un
    rw [discreteMonomorphicPi.unLam_comp (DiscreteU.disp A) rfl g hg, Category.assoc]
  have hσ_tp : σ ≫ (DiscreteU.disp B ≫ A) = DiscreteU.disp A ≫ A :=
    FunextEquivCtx.app_const_tp_aux (DiscreteU.disp A) rfl f_un hf_un
  have htp_rhs : (σ ≫ g_un) ≫ DiscreteU.tp = DiscreteU.disp A ≫ A :=
    (Category.assoc σ g_un DiscreteU.tp).trans ((congrArg (σ ≫ ·) hg_un).trans hσ_tp)
  have hsw_obj : σ.obj ⟨x, Discrete.mk a⟩ = ⟨x, Discrete.mk (piSecOfTm f hf x a)⟩ := by
    change sw.obj (secf.obj ⟨x, Discrete.mk a⟩) = _
    have hsec_obj : secf.obj ⟨x, Discrete.mk a⟩ = ⟨⟨x, Discrete.mk a⟩, Discrete.mk (piSecOfTm f hf x a)⟩ :=
      (DiscreteU_sec_obj (DiscreteU.disp A ≫ B) f_un hf_un ⟨x, Discrete.mk a⟩).trans <|
        congrArg (fun b : (toCoreAsSmallEquiv B).obj x =>
            (⟨⟨x, Discrete.mk a⟩, Discrete.mk b⟩ : DiscreteU.ext (DiscreteU.disp A ≫ B)))
          (secOfTm_unLam_const f hf x a)
    rw [hsec_obj]
    change (DiscreteU.substWk (DiscreteU.disp A) B (DiscreteU.disp A ≫ B) rfl).obj _ = _
    rw [DiscreteU_substWk_eq_pre]
    rfl
  have aux : ∀ (t₁ t₂ : DiscreteU.ext A ⟶ DiscreteU.Tm) (ht : t₁ = t₂)
      (h₁ : t₁ ≫ DiscreteU.tp = DiscreteU.disp A ≫ A) (h₂ : t₂ ≫ DiscreteU.tp = DiscreteU.disp A ≫ A),
      secOfTm t₁ h₁ ⟨x, Discrete.mk a⟩ = secOfTm t₂ h₂ ⟨x, Discrete.mk a⟩ := by
    rintro _ _ rfl _ _; rfl
  refine (aux _ _ hcomp_eq _ htp_rhs).trans ?_
  have hsc := secOfTm_comp σ g_un hg_un ⟨x, Discrete.mk a⟩
  have hsc2 := secOfTm_cast_eqToHom hσ_tp (σ ≫ g_un)
    ((Category.assoc σ g_un DiscreteU.tp).trans (congrArg (σ ≫ ·) hg_un)) htp_rhs ⟨x, Discrete.mk a⟩
  refine hsc2.symm.trans ?_
  have hcast : ∀ (p : DiscreteU.ext B) (hp : p = ⟨x, Discrete.mk (piSecOfTm f hf x a)⟩)
      (he : (toCoreAsSmallEquiv (DiscreteU.disp B ≫ A)).obj p =
        (toCoreAsSmallEquiv (DiscreteU.disp A ≫ A)).obj ⟨x, Discrete.mk a⟩),
      (eqToHom he : _ ⟶ _) (secOfTm g_un hg_un p) = piSecOfTm g hg x (piSecOfTm f hf x a) := by
    rintro _ rfl he
    exact (typeCat_eqToHom_refl he _).trans (secOfTm_unLam_const g hg x (piSecOfTm f hf x a))
  have h1 := congrArg (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj ⟨x, Discrete.mk a⟩) hσ_tp) : _ ⟶ _) hsc
  exact h1.trans (hcast (σ.obj ⟨x, Discrete.mk a⟩) hsw_obj _)

lemma piSecOfTm_cast {Δ : Ctx.{4}} {A B : Δ ⟶ DiscreteU.Ty} {P : Δ ⟶ DiscreteU.Ty}
    (hP : P = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (f : Δ ⟶ DiscreteU.Tm) (hf0 : f ≫ DiscreteU.tp = P)
    (hf : f ≫ DiscreteU.tp = discreteMonomorphicPi.Pi (DiscreteU.disp A ≫ B))
    (x : Δ) (hP_obj : (toCoreAsSmallEquiv P).obj x = ((toCoreAsSmallEquiv A).obj x → (toCoreAsSmallEquiv B).obj x))
    (a : (toCoreAsSmallEquiv A).obj x) :
    piSecOfTm f hf x a = (eqToHom hP_obj : _ ⟶ _) (secOfTm f hf0 x) a := by
  subst hP; rfl

lemma equivAB_obj_eq (x : Γ₂.1) :
    (toCoreAsSmallEquiv EquivAB₂).obj x =
      Σ f : (toCoreAsSmallEquiv FunAB₂).obj x,
        (toCoreAsSmallEquiv IsEquiv₀₀_f).obj ⟨x, Discrete.mk f⟩ := by
  change (toCoreAsSmallEquiv (discreteSig IsEquiv₀₀_f)).obj x = _
  dsimp only [discreteSig]; rw [Equiv.apply_symm_apply]; rfl

lemma isEquiv_obj_eq (x : Γ₂.1) (f : (toCoreAsSmallEquiv FunAB₂).obj x) :
    (toCoreAsSmallEquiv IsEquiv₀₀_f).obj ⟨x, Discrete.mk f⟩ =
      Σ g : (toCoreAsSmallEquiv FunBA₂f).obj ⟨x, Discrete.mk f⟩,
        (toCoreAsSmallEquiv IsEquivMid_fg).obj ⟨⟨x, Discrete.mk f⟩, Discrete.mk g⟩ := by
  change (toCoreAsSmallEquiv (discreteSig IsEquivMid_fg)).obj _ = _
  dsimp only [discreteSig]; rw [Equiv.apply_symm_apply]; rfl

lemma isEquivMid_obj_eq (x : Γ₂.1) (f : (toCoreAsSmallEquiv FunAB₂).obj x)
    (g : (toCoreAsSmallEquiv FunBA₂f).obj ⟨x, Discrete.mk f⟩) :
    (toCoreAsSmallEquiv IsEquivMid_fg).obj ⟨⟨x, Discrete.mk f⟩, Discrete.mk g⟩ =
      Σ h : (toCoreAsSmallEquiv FunBA₂fg).obj ⟨⟨x, Discrete.mk f⟩, Discrete.mk g⟩,
        (toCoreAsSmallEquiv IsEquivInner_fgh).obj ⟨⟨⟨x, Discrete.mk f⟩, Discrete.mk g⟩, Discrete.mk h⟩ := by
  change (toCoreAsSmallEquiv (discreteSig IsEquivInner_fgh)).obj _ = _
  dsimp only [discreteSig]; rw [Equiv.apply_symm_apply]; rfl

lemma funAB_obj_eq (x : Γ₂.1) :
    (toCoreAsSmallEquiv FunAB₂).obj x =
      ((toCoreAsSmallEquiv A₂).obj x → (toCoreAsSmallEquiv B₂).obj x) := by
  change (toCoreAsSmallEquiv (discretePi (DiscreteU.disp A₂ ≫ B₂))).obj x = _
  dsimp only [discretePi]; rw [Equiv.apply_symm_apply]; rfl

lemma funBA_obj_eq (x : Γ₂.1) :
    (toCoreAsSmallEquiv FunBA₂).obj x =
      ((toCoreAsSmallEquiv B₂).obj x → (toCoreAsSmallEquiv A₂).obj x) := by
  change (toCoreAsSmallEquiv (discretePi (DiscreteU.disp B₂ ≫ A₂))).obj x = _
  dsimp only [discretePi]; rw [Equiv.apply_symm_apply]; rfl

/-- Extract the underlying `EquivData` from an element of `(toCoreAsSmallEquiv EquivAB₂).obj x`. -/
def unpackEquiv (x : Γ₂.1) (e : (toCoreAsSmallEquiv EquivAB₂).obj x) :
    EquivData ((toCoreAsSmallEquiv A₂).obj x) ((toCoreAsSmallEquiv B₂).obj x) :=
  let p0 := (eqToHom (equivAB_obj_eq x) : _ ⟶ _) e
  let p1 := (eqToHom (isEquiv_obj_eq x p0.1) : _ ⟶ _) p0.2
  let p2 := (eqToHom (isEquivMid_obj_eq x p0.1 p1.1) : _ ⟶ _) p1.2
  let f : (toCoreAsSmallEquiv A₂).obj x → (toCoreAsSmallEquiv B₂).obj x :=
    (eqToHom (funAB_obj_eq x) : _ ⟶ _) p0.1
  let g : (toCoreAsSmallEquiv B₂).obj x → (toCoreAsSmallEquiv A₂).obj x :=
    (eqToHom (funBA_obj_eq x) : _ ⟶ _) p1.1
  let h : (toCoreAsSmallEquiv B₂).obj x → (toCoreAsSmallEquiv A₂).obj x :=
    (eqToHom (funBA_obj_eq x) : _ ⟶ _) p2.1
  ⟨f, g, h, by
    let xfgh : Γ₂fgh.1 := ⟨⟨⟨x, Discrete.mk p0.1⟩, Discrete.mk p1.1⟩, Discrete.mk p2.1⟩
    have h3 : (toCoreAsSmallEquiv IsEquivInner_fgh).obj xfgh =
        Σ _s1 : (toCoreAsSmallEquiv Sec1_fgh).obj xfgh,
          (toCoreAsSmallEquiv Sec2_fgh).obj xfgh := by
      change (toCoreAsSmallEquiv (discreteSig (DiscreteU.disp Sec1_fgh ≫ Sec2_fgh))).obj xfgh = _
      dsimp only [discreteSig]; rw [Equiv.apply_symm_apply]; rfl
    let p3 := (eqToHom h3 : _ ⟶ _) p2.2
    have hf_tp0 : f_fgh ≫ DiscreteU.tp = σ_fgh ≫ FunAB₂ :=
      (Category.assoc ..).trans <|
        (congrArg (DiscreteU.disp FunBA₂fg ≫ ·)
          ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂)))).trans <|
          (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunAB₂).symm
    have hg_tp0 : g_fgh ≫ DiscreteU.tp = σ_fgh ≫ FunBA₂ :=
      (Category.assoc ..).trans <|
        (congrArg (DiscreteU.disp FunBA₂fg ≫ ·) (DiscreteU.var_tp FunBA₂f)).trans <|
          (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunBA₂).symm
    have hf_sec : secOfTm f_fgh hf_tp0 xfgh = p0.1 := by
      have h1 := secOfTm_comp (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f ≫ DiscreteU.var FunAB₂)
        ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂))) xfgh
      have h2 := secOfTm_comp (DiscreteU.disp FunBA₂f) (DiscreteU.var FunAB₂) (DiscreteU.var_tp FunAB₂)
        ⟨⟨x, Discrete.mk p0.1⟩, Discrete.mk p1.1⟩
      have hcast : secOfTm f_fgh
          ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂fg ≫ ·)
            ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂)))))
          xfgh = secOfTm f_fgh hf_tp0 xfgh :=
        eq_of_heq (secOfTm_cast
          ((Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunAB₂).symm)
          f_fgh _ hf_tp0 xfgh)
      exact hcast.symm.trans (h1.trans (h2.trans (secOfTm_var FunAB₂ x p0.1)))
    have hg_sec : secOfTm g_fgh hg_tp0 xfgh = p1.1 := by
      have h1 := secOfTm_comp (DiscreteU.disp FunBA₂fg) (DiscreteU.var FunBA₂f) (DiscreteU.var_tp FunBA₂f) xfgh
      have hcast : secOfTm g_fgh
          ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂fg ≫ ·) (DiscreteU.var_tp FunBA₂f)))
          xfgh = secOfTm g_fgh hg_tp0 xfgh :=
        eq_of_heq (secOfTm_cast
          ((Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunBA₂).symm)
          g_fgh _ hg_tp0 xfgh)
      exact hcast.symm.trans (h1.trans (secOfTm_var FunBA₂f ⟨x, Discrete.mk p0.1⟩ p1.1))
    have hf_val : ∀ a, piSecOfTm f_fgh f_fgh_tp xfgh a = f a := fun a =>
      (piSecOfTm_cast (disp_FunAB_eq σ_fgh) f_fgh hf_tp0 f_fgh_tp xfgh (funAB_obj_eq x) a).trans
        (congrFun (congrArg (eqToHom (funAB_obj_eq x) : _ ⟶ _) hf_sec) a)
    have hg_val : ∀ b, piSecOfTm g_fgh g_fgh_tp xfgh b = g b := fun b =>
      (piSecOfTm_cast (disp_FunBA_eq σ_fgh) g_fgh hg_tp0 g_fgh_tp xfgh (funBA_obj_eq x) b).trans
        (congrFun (congrArg (eqToHom (funBA_obj_eq x) : _ ⟶ _) hg_sec) b)
    intro a
    have hs1 : (toCoreAsSmallEquiv Sec1_fgh).obj xfgh =
        ∀ a : (toCoreAsSmallEquiv A₂fgh).obj xfgh,
          (PGrpd.objFiber' (tm_forget_eq (isSection₀₀_gfa_tp f_fgh f_fgh_tp g_fgh g_fgh_tp))
              ⟨xfgh, Discrete.mk a⟩ ⟶
           PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp A₂fgh)) ⟨xfgh, Discrete.mk a⟩) := by
      change (toCoreAsSmallEquiv (discretePi _)).obj xfgh = _
      dsimp only [discretePi]; rw [Equiv.apply_symm_apply]
      refine congrArg (fun F : (toCoreAsSmallEquiv A₂fgh).obj xfgh → Type 0 => ∀ a, F a) ?_
      funext a'; dsimp only [discreteId]; rw [Equiv.apply_symm_apply]; rfl
    have qa : secOfTm (isSection₀₀_gfa f_fgh f_fgh_tp g_fgh g_fgh_tp)
        (isSection₀₀_gfa_tp f_fgh f_fgh_tp g_fgh g_fgh_tp) ⟨xfgh, Discrete.mk a⟩ =
        secOfTm (DiscreteU.var A₂fgh) (DiscreteU.var_tp A₂fgh) ⟨xfgh, Discrete.mk a⟩ :=
      ((eqToHom hs1 : _ ⟶ _) p3.1 a).eq
    have hqa := secOfTm_isSection₀₀_gfa f_fgh f_fgh_tp g_fgh g_fgh_tp xfgh a
    have hvar := secOfTm_var A₂fgh xfgh a
    have hstep : piSecOfTm g_fgh g_fgh_tp xfgh (f a) =
        piSecOfTm g_fgh g_fgh_tp xfgh (piSecOfTm f_fgh f_fgh_tp xfgh a) := by
      have hfa := hf_val a
      generalize piSecOfTm f_fgh f_fgh_tp xfgh a = b' at hfa
      cases hfa; rfl
    exact (hg_val (f a)).symm.trans (hstep.trans (hqa.symm.trans (qa.trans hvar))), by
    let xfgh : Γ₂fgh.1 := ⟨⟨⟨x, Discrete.mk p0.1⟩, Discrete.mk p1.1⟩, Discrete.mk p2.1⟩
    have h3 : (toCoreAsSmallEquiv IsEquivInner_fgh).obj xfgh =
        Σ _s1 : (toCoreAsSmallEquiv Sec1_fgh).obj xfgh,
          (toCoreAsSmallEquiv Sec2_fgh).obj xfgh := by
      change (toCoreAsSmallEquiv (discreteSig (DiscreteU.disp Sec1_fgh ≫ Sec2_fgh))).obj xfgh = _
      dsimp only [discreteSig]; rw [Equiv.apply_symm_apply]; rfl
    let p3 := (eqToHom h3 : _ ⟶ _) p2.2
    have hf_tp0 : f_fgh ≫ DiscreteU.tp = σ_fgh ≫ FunAB₂ :=
      (Category.assoc ..).trans <|
        (congrArg (DiscreteU.disp FunBA₂fg ≫ ·)
          ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂)))).trans <|
          (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunAB₂).symm
    have hh_tp0 : h_fgh ≫ DiscreteU.tp = σ_fgh ≫ FunBA₂ :=
      (DiscreteU.var_tp FunBA₂fg).trans <|
        (Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
          (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunBA₂).symm
    have hf_sec : secOfTm f_fgh hf_tp0 xfgh = p0.1 := by
      have h1 := secOfTm_comp (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f ≫ DiscreteU.var FunAB₂)
        ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂))) xfgh
      have h2 := secOfTm_comp (DiscreteU.disp FunBA₂f) (DiscreteU.var FunAB₂) (DiscreteU.var_tp FunAB₂)
        ⟨⟨x, Discrete.mk p0.1⟩, Discrete.mk p1.1⟩
      have hcast : secOfTm f_fgh
          ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂fg ≫ ·)
            ((Category.assoc ..).trans (congrArg (DiscreteU.disp FunBA₂f ≫ ·) (DiscreteU.var_tp FunAB₂)))))
          xfgh = secOfTm f_fgh hf_tp0 xfgh :=
        eq_of_heq (secOfTm_cast
          ((Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunAB₂).symm)
          f_fgh _ hf_tp0 xfgh)
      exact hcast.symm.trans (h1.trans (h2.trans (secOfTm_var FunAB₂ x p0.1)))
    have hh_sec : secOfTm h_fgh hh_tp0 xfgh = p2.1 := by
      have hcast : secOfTm h_fgh (DiscreteU.var_tp FunBA₂fg) xfgh = secOfTm h_fgh hh_tp0 xfgh :=
        eq_of_heq (secOfTm_cast
          ((Category.assoc (DiscreteU.disp FunBA₂fg) (DiscreteU.disp FunBA₂f) _).symm.trans
            (Category.assoc (DiscreteU.disp FunBA₂fg ≫ DiscreteU.disp FunBA₂f) (DiscreteU.disp FunAB₂) FunBA₂).symm)
          h_fgh (DiscreteU.var_tp FunBA₂fg) hh_tp0 xfgh)
      exact hcast.symm.trans (secOfTm_var FunBA₂fg ⟨⟨x, Discrete.mk p0.1⟩, Discrete.mk p1.1⟩ p2.1)
    have hf_val : ∀ a, piSecOfTm f_fgh f_fgh_tp xfgh a = f a := fun a =>
      (piSecOfTm_cast (disp_FunAB_eq σ_fgh) f_fgh hf_tp0 f_fgh_tp xfgh (funAB_obj_eq x) a).trans
        (congrFun (congrArg (eqToHom (funAB_obj_eq x) : _ ⟶ _) hf_sec) a)
    have hh_val : ∀ b, piSecOfTm h_fgh h_fgh_tp xfgh b = h b := fun b =>
      (piSecOfTm_cast (disp_FunBA_eq σ_fgh) h_fgh hh_tp0 h_fgh_tp xfgh (funBA_obj_eq x) b).trans
        (congrFun (congrArg (eqToHom (funBA_obj_eq x) : _ ⟶ _) hh_sec) b)
    intro b
    have hs2 : (toCoreAsSmallEquiv Sec2_fgh).obj xfgh =
        ∀ b : (toCoreAsSmallEquiv B₂fgh).obj xfgh,
          (PGrpd.objFiber' (tm_forget_eq (isSection₀₀_gfa_tp h_fgh h_fgh_tp f_fgh f_fgh_tp))
              ⟨xfgh, Discrete.mk b⟩ ⟶
           PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp B₂fgh)) ⟨xfgh, Discrete.mk b⟩) := by
      change (toCoreAsSmallEquiv (discretePi _)).obj xfgh = _
      dsimp only [discretePi]; rw [Equiv.apply_symm_apply]
      refine congrArg (fun F : (toCoreAsSmallEquiv B₂fgh).obj xfgh → Type 0 => ∀ b, F b) ?_
      funext b'; dsimp only [discreteId]; rw [Equiv.apply_symm_apply]; rfl
    have qb : secOfTm (isSection₀₀_gfa h_fgh h_fgh_tp f_fgh f_fgh_tp)
        (isSection₀₀_gfa_tp h_fgh h_fgh_tp f_fgh f_fgh_tp) ⟨xfgh, Discrete.mk b⟩ =
        secOfTm (DiscreteU.var B₂fgh) (DiscreteU.var_tp B₂fgh) ⟨xfgh, Discrete.mk b⟩ :=
      ((eqToHom hs2 : _ ⟶ _) p3.2 b).eq
    have hqb := secOfTm_isSection₀₀_gfa h_fgh h_fgh_tp f_fgh f_fgh_tp xfgh b
    have hvar := secOfTm_var B₂fgh xfgh b
    have hstep : piSecOfTm f_fgh f_fgh_tp xfgh (h b) =
        piSecOfTm f_fgh f_fgh_tp xfgh (piSecOfTm h_fgh h_fgh_tp xfgh b) := by
      have hhb := hh_val b
      generalize piSecOfTm h_fgh h_fgh_tp xfgh b = a' at hhb
      cases hhb; rfl
    exact (hf_val (h b)).symm.trans (hstep.trans (hqb.symm.trans (qb.trans hvar)))⟩

/-! ## Section 4: `ua₂`, Naturality of `toEquiv₂`, and `setUv₀₀Witness` -/

lemma typeCat_eqToHom_injective {X Y : Type 0} (h : X = Y) {a b : X}
    (hab : (eqToHom h : X ⟶ Y) a = (eqToHom h : X ⟶ Y) b) : a = b := by
  subst h; exact hab

/-- Two elements of `EquivAB₂` with the same underlying function `.f` are strictly equal
(because `isEquiv₀₀ f` is a subsingleton in `Type 0`). -/
lemma unpackEquiv_injective (x : Γ₂.1) (e₁ e₂ : (toCoreAsSmallEquiv EquivAB₂).obj x)
    (hf : (unpackEquiv x e₁).f = (unpackEquiv x e₂).f) : e₁ = e₂ := by
  have hdata : unpackEquiv x e₁ = unpackEquiv x e₂ := EquivData.ext_f hf
  have hf_eq : (eqToHom (funAB_obj_eq x) : _ ⟶ _) ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).1 =
      (eqToHom (funAB_obj_eq x) : _ ⟶ _) ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).1 :=
    congrArg EquivData.f hdata
  have hg_eq : (eqToHom (funBA_obj_eq x) : _ ⟶ _)
      ((eqToHom (isEquiv_obj_eq x ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).1) : _ ⟶ _)
        ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).2).1 =
      (eqToHom (funBA_obj_eq x) : _ ⟶ _)
      ((eqToHom (isEquiv_obj_eq x ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).1) : _ ⟶ _)
        ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).2).1 :=
    congrArg EquivData.g hdata
  have hh_eq : (eqToHom (funBA_obj_eq x) : _ ⟶ _)
      ((eqToHom (isEquivMid_obj_eq x _
          ((eqToHom (isEquiv_obj_eq x ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).1) : _ ⟶ _)
            ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).2).1) : _ ⟶ _)
        ((eqToHom (isEquiv_obj_eq x ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).1) : _ ⟶ _)
          ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₁).2).2).1 =
      (eqToHom (funBA_obj_eq x) : _ ⟶ _)
      ((eqToHom (isEquivMid_obj_eq x _
          ((eqToHom (isEquiv_obj_eq x ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).1) : _ ⟶ _)
            ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).2).1) : _ ⟶ _)
        ((eqToHom (isEquiv_obj_eq x ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).1) : _ ⟶ _)
          ((eqToHom (equivAB_obj_eq x) : _ ⟶ _) e₂).2).2).1 :=
    congrArg EquivData.h hdata
  apply typeCat_eqToHom_injective (equivAB_obj_eq x)
  have haux0 : ∀ (p0₁ p0₂ : Σ f : (toCoreAsSmallEquiv FunAB₂).obj x,
        (toCoreAsSmallEquiv IsEquiv₀₀_f).obj ⟨x, Discrete.mk f⟩),
      (eqToHom (funAB_obj_eq x) : _ ⟶ _) p0₁.1 = (eqToHom (funAB_obj_eq x) : _ ⟶ _) p0₂.1 →
      (eqToHom (funBA_obj_eq x) : _ ⟶ _) ((eqToHom (isEquiv_obj_eq x p0₁.1) : _ ⟶ _) p0₁.2).1 =
        (eqToHom (funBA_obj_eq x) : _ ⟶ _) ((eqToHom (isEquiv_obj_eq x p0₂.1) : _ ⟶ _) p0₂.2).1 →
      (eqToHom (funBA_obj_eq x) : _ ⟶ _)
        ((eqToHom (isEquivMid_obj_eq x p0₁.1 ((eqToHom (isEquiv_obj_eq x p0₁.1) : _ ⟶ _) p0₁.2).1) : _ ⟶ _)
          ((eqToHom (isEquiv_obj_eq x p0₁.1) : _ ⟶ _) p0₁.2).2).1 =
        (eqToHom (funBA_obj_eq x) : _ ⟶ _)
        ((eqToHom (isEquivMid_obj_eq x p0₂.1 ((eqToHom (isEquiv_obj_eq x p0₂.1) : _ ⟶ _) p0₂.2).1) : _ ⟶ _)
          ((eqToHom (isEquiv_obj_eq x p0₂.1) : _ ⟶ _) p0₂.2).2).1 →
      p0₁ = p0₂ := by
    rintro ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ hf' hg' hh'
    have hp0_1 : f₁ = f₂ := typeCat_eqToHom_injective (funAB_obj_eq x) hf'
    subst hp0_1
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply typeCat_eqToHom_injective (isEquiv_obj_eq x f₁)
    have haux1 : ∀ (p1₁ p1₂ : Σ g : (toCoreAsSmallEquiv FunBA₂f).obj ⟨x, Discrete.mk f₁⟩,
          (toCoreAsSmallEquiv IsEquivMid_fg).obj ⟨⟨x, Discrete.mk f₁⟩, Discrete.mk g⟩),
        (eqToHom (funBA_obj_eq x) : _ ⟶ _) p1₁.1 = (eqToHom (funBA_obj_eq x) : _ ⟶ _) p1₂.1 →
        (eqToHom (funBA_obj_eq x) : _ ⟶ _) ((eqToHom (isEquivMid_obj_eq x f₁ p1₁.1) : _ ⟶ _) p1₁.2).1 =
          (eqToHom (funBA_obj_eq x) : _ ⟶ _) ((eqToHom (isEquivMid_obj_eq x f₁ p1₂.1) : _ ⟶ _) p1₂.2).1 →
        p1₁ = p1₂ := by
      rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ hg'' hh''
      have hp1_1 : g₁ = g₂ := typeCat_eqToHom_injective (funBA_obj_eq x) hg''
      subst hp1_1
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply typeCat_eqToHom_injective (isEquivMid_obj_eq x f₁ g₁)
      have haux2 : ∀ (p2₁ p2₂ : Σ h : (toCoreAsSmallEquiv FunBA₂fg).obj ⟨⟨x, Discrete.mk f₁⟩, Discrete.mk g₁⟩,
            (toCoreAsSmallEquiv IsEquivInner_fgh).obj ⟨⟨⟨x, Discrete.mk f₁⟩, Discrete.mk g₁⟩, Discrete.mk h⟩),
          (eqToHom (funBA_obj_eq x) : _ ⟶ _) p2₁.1 = (eqToHom (funBA_obj_eq x) : _ ⟶ _) p2₂.1 →
          p2₁ = p2₂ := by
        rintro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ hh'''
        have hp2_1 : h₁ = h₂ := typeCat_eqToHom_injective (funBA_obj_eq x) hh'''
        subst hp2_1
        refine Sigma.ext rfl (heq_of_eq ?_)
        let xfgh : Γ₂fgh.1 := ⟨⟨⟨x, Discrete.mk f₁⟩, Discrete.mk g₁⟩, Discrete.mk h₁⟩
        have h3 : (toCoreAsSmallEquiv IsEquivInner_fgh).obj xfgh =
            Σ _s1 : (toCoreAsSmallEquiv Sec1_fgh).obj xfgh,
              (toCoreAsSmallEquiv Sec2_fgh).obj xfgh := by
          change (toCoreAsSmallEquiv (discreteSig (DiscreteU.disp Sec1_fgh ≫ Sec2_fgh))).obj xfgh = _
          dsimp only [discreteSig]; rw [Equiv.apply_symm_apply]; rfl
        apply typeCat_eqToHom_injective h3
        have hs1 : (toCoreAsSmallEquiv Sec1_fgh).obj xfgh =
            ∀ a : (toCoreAsSmallEquiv A₂fgh).obj xfgh,
              (PGrpd.objFiber' (tm_forget_eq (isSection₀₀_gfa_tp f_fgh f_fgh_tp g_fgh g_fgh_tp))
                  ⟨xfgh, Discrete.mk a⟩ ⟶
               PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp A₂fgh)) ⟨xfgh, Discrete.mk a⟩) := by
          change (toCoreAsSmallEquiv (discretePi _)).obj xfgh = _
          dsimp only [discretePi]; rw [Equiv.apply_symm_apply]
          refine congrArg (fun F : (toCoreAsSmallEquiv A₂fgh).obj xfgh → Type 0 => ∀ a, F a) ?_
          funext a'; dsimp only [discreteId]; rw [Equiv.apply_symm_apply]; rfl
        have hs2 : (toCoreAsSmallEquiv Sec2_fgh).obj xfgh =
            ∀ b : (toCoreAsSmallEquiv B₂fgh).obj xfgh,
              (PGrpd.objFiber' (tm_forget_eq (isSection₀₀_gfa_tp h_fgh h_fgh_tp f_fgh f_fgh_tp))
                  ⟨xfgh, Discrete.mk b⟩ ⟶
               PGrpd.objFiber' (tm_forget_eq (DiscreteU.var_tp B₂fgh)) ⟨xfgh, Discrete.mk b⟩) := by
          change (toCoreAsSmallEquiv (discretePi _)).obj xfgh = _
          dsimp only [discretePi]; rw [Equiv.apply_symm_apply]
          refine congrArg (fun F : (toCoreAsSmallEquiv B₂fgh).obj xfgh → Type 0 => ∀ b, F b) ?_
          funext b'; dsimp only [discreteId]; rw [Equiv.apply_symm_apply]; rfl
        have hs1_sub : Subsingleton ((toCoreAsSmallEquiv Sec1_fgh).obj xfgh) := by
          rw [hs1]; exact ⟨fun f g => funext fun a => by obtain ⟨q1⟩ := f a; obtain ⟨q2⟩ := g a; congr 1⟩
        have hs2_sub : Subsingleton ((toCoreAsSmallEquiv Sec2_fgh).obj xfgh) := by
          rw [hs2]; exact ⟨fun f g => funext fun b => by obtain ⟨q1⟩ := f b; obtain ⟨q2⟩ := g b; congr 1⟩
        exact Sigma.ext (@Subsingleton.elim _ hs1_sub _ _) (heq_of_eq (@Subsingleton.elim _ hs2_sub _ _))
      exact haux2 _ _ hh''
    exact haux1 _ _ hg' hh'
  exact haux0 _ _ hf_eq hg_eq hh_eq

/-- Naturality of `(unpackEquiv x e).f` along any morphism `u : x ⟶ y` in `Γ₂.1`:
transporting `e` along `u` conjugates `e.f` by `A₂.map u` and `B₂.map u`. -/
lemma unpackEquiv_natural {x y : Γ₂.1} (u : x ⟶ y)
    (e : (toCoreAsSmallEquiv EquivAB₂).obj x) (a : (toCoreAsSmallEquiv A₂).obj x) :
    (unpackEquiv y ((toCoreAsSmallEquiv EquivAB₂).map u e)).f ((toCoreAsSmallEquiv A₂).map u a) =
      (toCoreAsSmallEquiv B₂).map u ((unpackEquiv x e).f a) := by
  have heqSig : toCoreAsSmallEquiv EquivAB₂ = discreteSigFunctor IsEquiv₀₀_f :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv (discreteSigFunctor IsEquiv₀₀_f)
  have heqPi : toCoreAsSmallEquiv FunAB₂ = discretePiFunctor (DiscreteU.disp A₂ ≫ B₂) :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv (discretePiFunctor (DiscreteU.disp A₂ ≫ B₂))
  have hSig_map := CategoryTheory.Functor.congr_hom heqSig u
  have hPi_map := CategoryTheory.Functor.congr_hom heqPi u
  have hfst : ((eqToHom (CategoryTheory.Functor.congr_obj heqSig y) : _ ⟶ _)
      ((toCoreAsSmallEquiv EquivAB₂).map u e)).1 =
      (toCoreAsSmallEquiv FunAB₂).map u
        ((eqToHom (CategoryTheory.Functor.congr_obj heqSig x) : _ ⟶ _) e).1 := by
    have h1 : (eqToHom (CategoryTheory.Functor.congr_obj heqSig y) : _ ⟶ _)
        ((toCoreAsSmallEquiv EquivAB₂).map u e) =
        (discreteSigFunctor IsEquiv₀₀_f).map u
          ((eqToHom (CategoryTheory.Functor.congr_obj heqSig x) : _ ⟶ _) e) := by
      change ((toCoreAsSmallEquiv EquivAB₂).map u ≫ eqToHom (CategoryTheory.Functor.congr_obj heqSig y)) e =
        (eqToHom (CategoryTheory.Functor.congr_obj heqSig x) ≫ (discreteSigFunctor IsEquiv₀₀_f).map u) e
      rw [hSig_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact congrArg Sigma.fst h1
  have hPi_app : ∀ (g : (toCoreAsSmallEquiv FunAB₂).obj x) (b : (toCoreAsSmallEquiv A₂).obj y),
      (eqToHom (CategoryTheory.Functor.congr_obj heqPi y) : _ ⟶ _) ((toCoreAsSmallEquiv FunAB₂).map u g) b =
        (toCoreAsSmallEquiv B₂).map u
          ((eqToHom (CategoryTheory.Functor.congr_obj heqPi x) : _ ⟶ _) g
            ((toCoreAsSmallEquiv A₂).map (inv u) b)) := by
    intro g b
    have h1 : (eqToHom (CategoryTheory.Functor.congr_obj heqPi y) : _ ⟶ _) ((toCoreAsSmallEquiv FunAB₂).map u g) =
        (discretePiFunctor (DiscreteU.disp A₂ ≫ B₂)).map u
          ((eqToHom (CategoryTheory.Functor.congr_obj heqPi x) : _ ⟶ _) g) := by
      change ((toCoreAsSmallEquiv FunAB₂).map u ≫ eqToHom (CategoryTheory.Functor.congr_obj heqPi y)) g =
        (eqToHom (CategoryTheory.Functor.congr_obj heqPi x) ≫ (discretePiFunctor (DiscreteU.disp A₂ ≫ B₂)).map u) g
      rw [hPi_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact congrFun h1 b
  have hinv_a : (toCoreAsSmallEquiv A₂).map (inv u) ((toCoreAsSmallEquiv A₂).map u a) = a := by
    change ((toCoreAsSmallEquiv A₂).map u ≫ (toCoreAsSmallEquiv A₂).map (inv u)) a = a
    rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
  change (eqToHom (CategoryTheory.Functor.congr_obj heqPi y) : _ ⟶ _)
      ((eqToHom (CategoryTheory.Functor.congr_obj heqSig y) : _ ⟶ _)
        ((toCoreAsSmallEquiv EquivAB₂).map u e)).1 ((toCoreAsSmallEquiv A₂).map u a) = _
  rw [hfst, hPi_app, hinv_a]
  rfl

/-- Constant-functor action of `wkU Δ` on morphisms: `(toCoreAsSmallEquiv (wkU Δ)).map u`
is the identity on `Core (AsSmall.{1} (Type 0))` (up to `eqToHom`). -/
lemma wkU_map_eq_id {Δ : Ctx.{4}} {x y : Δ} (u : x ⟶ y) :
    (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u =
      eqToHom (toCoreAsSmallEquiv_wkU_obj x) ≫ eqToHom (toCoreAsSmallEquiv_wkU_obj y).symm := by
  have h1 : (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u =
      𝟙 ((toCoreAsSmallEquiv asSmallSetClosedType).obj ⟨⟨⟩⟩) :=
    CategoryTheory.Functor.map_id (toCoreAsSmallEquiv asSmallSetClosedType) (⟨⟨⟩⟩ : 𝟭_ Ctx.{4})
  exact h1.trans ((eqToHom_refl _ rfl).symm.trans (eqToHom_trans (toCoreAsSmallEquiv_wkU_obj x) (toCoreAsSmallEquiv_wkU_obj y).symm).symm)

lemma wkU_map_obj_eq {Δ : Ctx.{4}} {x y : Δ} (u : x ⟶ y)
    (c : (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).obj x) :
    (eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj
        (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).obj c) =
      (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj c := by
  have hF : (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u ≫
      (eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))) =
      (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))) :=
    (congrArg (· ≫ eqToHom (toCoreAsSmallEquiv_wkU_obj y)) (wkU_map_eq_id u)).trans <|
      (Category.assoc (eqToHom (toCoreAsSmallEquiv_wkU_obj x)) _ _).trans <|
        (congrArg (eqToHom (toCoreAsSmallEquiv_wkU_obj x) ≫ ·)
          ((eqToHom_trans (toCoreAsSmallEquiv_wkU_obj y).symm (toCoreAsSmallEquiv_wkU_obj y)).trans
            (eqToHom_refl _ rfl))).trans (Category.comp_id _)
  exact congrArg (fun F : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0))) => F.obj c) hF

/-- On morphisms `u : x ⟶ y`, `PGrpd.mapFiber' (wkU_forget_eq ht) u` corresponds in `Type 0`
to `(toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).map u`. -/
lemma elMap_eq_map {Δ : Ctx.{4}} (t : Δ ⟶ uHomSeq[1].Tm)
    (ht : t ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    {x y : Δ} (u : x ⟶ y) (a : elObj t ht x) :
    (eqToIso (elObj_eq_down t ht y)).symm.hom
      (AsSmall.down.map
        (((eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map
            (PGrpd.mapFiber' (wkU_forget_eq ht) u)).iso.hom)
        ((eqToIso ((elObj_eq_down t ht x).trans
            (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of)
              (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht) x)).symm))).hom a)) =
      (toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).map u a := by
  have hlift : uHomSeq.el (by decide) t ht ≫ isoExtAsSmallSetClosedType.hom ≫ U.{1, 4}.var asSmallSetClosedType = t :=
    (Category.assoc ..).symm.trans ((uHomSeq.homSucc 0).U_pb.lift_fst t (isTerminal.from Δ) ht)
  let F := uHomSeq.el (by decide) t ht ≫ isoExtAsSmallSetClosedType.hom ≫ U.{1, 4}.var asSmallSetClosedType
  have aux : ∀ (s : Δ ⟶ uHomSeq[1].Tm) (hs : s = F) (hstp : s ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
      (hX : elObj t ht x = elObj s hstp x) (hY : elObj s hstp y = elObj t ht y),
      (eqToHom hY : elObj s hstp y ⟶ elObj t ht y)
        ((eqToIso (elObj_eq_down s hstp y)).symm.hom
          (AsSmall.down.map
            (((eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map
                (PGrpd.mapFiber' (wkU_forget_eq hstp) u)).iso.hom)
            ((eqToIso ((elObj_eq_down s hstp x).trans
                (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of)
                  (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq hstp) x)).symm))).hom
              ((eqToHom hX : elObj t ht x ⟶ elObj s hstp x) a)))) =
        (toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).map u a := by
    rintro _ rfl hstp hX hY
    have hmap_fib : ((toCoreAsSmallEquiv F).map u).fiber =
        ⟨AsSmall.up.mapIso.{_, _, 1} ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).mapIso (asIso u))⟩ := by
      have : ∀ {C : Type 1} [Category.{1} C] {X Y : Core C} (f g : X ⟶ Y),
          f.iso.hom = g.iso.hom → f = g := by
        intro _ _ _ _ ⟨fi⟩ ⟨gi⟩ h; congr 1; exact Iso.ext h
      exact this _ _ rfl
    have hpm : HEq (PGrpd.mapFiber' (wkU_forget_eq hstp) u) ((toCoreAsSmallEquiv F).map u).fiber := by
      dsimp only [PGrpd.mapFiber', PGrpd.mapFiber'EqToHom, PGrpd.objFiber'EqToHom]
      have hheq : ∀ (G : Grpd.{1, 1}) (hG : G = (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).obj y)
          {a b : G} (m : a ⟶ b),
          HEq ((eqToHom hG : G ⥤ _).map m) m := by
        rintro _ rfl _ _ m; rfl
      have hcomp_eq : ∀ {C : Type 1} [Category.{1} C] {p q r : C} (hpq : p = q) (m : q ⟶ r),
          HEq (eqToHom hpq ≫ m) m := by
        rintro _ _ _ _ _ rfl m; simp
      exact (hcomp_eq _ _).trans (hheq _ _ _)
    have hpm2 : HEq
        ((eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map
            (PGrpd.mapFiber' (wkU_forget_eq hstp) u))
        ((⟨AsSmall.up.mapIso.{_, _, 1} ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).mapIso (asIso u))⟩ :
          Core.mk (AsSmall.up.obj (elObj t ht x) : AsSmall.{1} (Type 0)) ⟶
          Core.mk (AsSmall.up.obj (elObj t ht y) : AsSmall.{1} (Type 0)))) := by
      have hheq : ∀ (G : Grpd.{1, 1}) (hG : G = Grpd.of (Core (AsSmall.{1} (Type 0))))
          {a b : G} (m : a ⟶ b), HEq ((eqToHom hG : G ⥤ _).map m) m := by
        rintro _ rfl _ _ m; rfl
      exact (hheq _ _ _).trans (hpm.trans (heq_of_eq hmap_fib))
    have hhom_heq : ∀ {X₀ X₁ Y₀ Y₁ : Type 0} (hX' : X₀ = X₁) (hY' : Y₀ = Y₁)
        (c0 : Core (AsSmall.{1} (Type 0))) (c1 : Core (AsSmall.{1} (Type 0)))
        (hc0 : c0 = Core.mk (AsSmall.up.obj X₁ : AsSmall.{1} (Type 0)))
        (hc1 : c1 = Core.mk (AsSmall.up.obj Y₁ : AsSmall.{1} (Type 0)))
        (m : c0 ⟶ c1) (f : X₁ ≅ Y₁)
        (hm : HEq m (⟨AsSmall.up.mapIso.{_, _, 1} f⟩ :
          Core.mk (AsSmall.up.obj X₁ : AsSmall.{1} (Type 0)) ⟶
          Core.mk (AsSmall.up.obj Y₁ : AsSmall.{1} (Type 0))))
        (hX'' : X₀ = AsSmall.down.obj c0.of) (hY'' : Y₀ = AsSmall.down.obj c1.of) (v : X₀),
        (eqToIso hY'').symm.hom (AsSmall.down.map m.iso.hom ((eqToIso hX'').hom v)) =
          (eqToHom hY'.symm : Y₁ ⟶ Y₀) (f.hom ((eqToHom hX' : X₀ ⟶ X₁) v)) := by
      rintro _ _ _ _ rfl rfl _ _ rfl rfl m f hm hX'' hY'' v
      have hm' : m = ⟨AsSmall.up.mapIso.{_, _, 1} f⟩ := eq_of_heq hm
      subst hm'
      rfl
    have hc0 : (eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj
        (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).obj
          (PGrpd.objFiber' (wkU_forget_eq hstp) x)) =
        Core.mk (AsSmall.up.obj (elObj t ht x) : AsSmall.{1} (Type 0)) := by
      refine (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq hstp) x)).trans ?_
      apply eq_of_heq
      have hcast : ∀ (G : Grpd.{1, 1}) (hG : G = Grpd.of (Core (AsSmall.{1} (Type 0)))) (c : G),
          HEq ((eqToHom hG : G ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj c) c := by
        rintro _ rfl c; rfl
      exact (hcast _ _ _).trans (PGrpd.objFiber'_heq (wkU_forget_eq hstp))
    have hc1 : (eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj
        (PGrpd.objFiber' (wkU_forget_eq hstp) y) =
        Core.mk (AsSmall.up.obj (elObj t ht y) : AsSmall.{1} (Type 0)) := by
      apply eq_of_heq
      have hcast : ∀ (G : Grpd.{1, 1}) (hG : G = Grpd.of (Core (AsSmall.{1} (Type 0)))) (c : G),
          HEq ((eqToHom hG : G ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj c) c := by
        rintro _ rfl c; rfl
      exact (hcast _ _ _).trans (PGrpd.objFiber'_heq (wkU_forget_eq hstp))
    have hval := hhom_heq hX.symm hY _ _ hc0 hc1 _
      ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).mapIso (asIso u)) hpm2
      ((elObj_eq_down F hstp x).trans
        (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of)
          (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq hstp) x)).symm))
      (elObj_eq_down F hstp y)
      ((eqToHom hX : elObj t ht x ⟶ elObj F hstp x) a)
    refine (congrArg (eqToHom hY : elObj F hstp y ⟶ elObj t ht y) hval).trans ?_
    exact (typeCat_eqToHom_trans hY.symm hY _).trans <|
      (typeCat_eqToHom_refl rfl _).trans <|
        congrArg ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t ht)).map u) <|
          (typeCat_eqToHom_trans hX hX.symm a).trans (typeCat_eqToHom_refl rfl a)
  exact aux t hlift.symm ht rfl rfl

lemma typeCat_hom_congr {X Y : Type 0} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x :=
  congrArg (fun k : X ⟶ Y => k x) h

private lemma coreHomToIso_wkU_map {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    {x y : Δ} (u : x ⟶ y)
    (g : PGrpd.objFiber' (wkU_forget_eq ht₀) x ⟶ PGrpd.objFiber' (wkU_forget_eq ht₁) x)
    (v : elObj t₀ ht₀ x) :
    AsSmall.down.map
      (((eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map
        (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).map g)).iso.hom)
      ((eqToIso ((elObj_eq_down t₀ ht₀ x).trans
        (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of)
          (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₀) x)).symm))).hom v) =
    (eqToIso ((elObj_eq_down t₁ ht₁ x).trans
      (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of)
        (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₁) x)).symm))).hom
      ((coreHomToIso ht₀ ht₁ x g).hom v) := by
  let Fy := (eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0))))
  let Fx := (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0))))
  have hF_eq : (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u ⋙ Fy = Fx := by
    dsimp only [Fy, Fx]; rw [wkU_map_eq_id u]
    change (eqToHom (toCoreAsSmallEquiv_wkU_obj x) ≫ eqToHom (toCoreAsSmallEquiv_wkU_obj y).symm) ≫
      eqToHom (toCoreAsSmallEquiv_wkU_obj y) = eqToHom (toCoreAsSmallEquiv_wkU_obj x)
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hgu_map : Fy.map (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).map g) =
      eqToHom (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₀) x)) ≫
        Fx.map g ≫
        eqToHom (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₁) x)).symm :=
    CategoryTheory.Functor.congr_hom hF_eq g
  have hgen : ∀ {X₀ X₁ : Type 0} {c0 c0' c1 c1' : Core (AsSmall.{1} (Type 0))}
      (hc0 : c0' = c0) (hc1 : c1' = c1) (hX₀ : X₀ = AsSmall.down.obj c0.of)
      (hX₁ : X₁ = AsSmall.down.obj c1.of) (k : c0 ⟶ c1) (k' : c0' ⟶ c1')
      (hk : k' = eqToHom hc0 ≫ k ≫ eqToHom hc1.symm) (w : X₀),
      AsSmall.down.map k'.iso.hom
        ((eqToIso (hX₀.trans (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of) hc0.symm))).hom w) =
      (eqToIso (hX₁.trans (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of) hc1.symm))).hom
        ((eqToIso hX₁).symm.hom (AsSmall.down.map k.iso.hom ((eqToIso hX₀).hom w))) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl k _ rfl w
    simp [Category.id_comp, Category.comp_id]
  exact (hgen (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₀) x))
    (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₁) x))
    (elObj_eq_down t₀ ht₀ x) (elObj_eq_down t₁ ht₁ x)
    (Fx.map g) (Fy.map (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).map g))
    hgu_map v).trans
    (congrArg (eqToIso ((elObj_eq_down t₁ ht₁ x).trans
      (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of)
        (wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₁) x)).symm))).hom
      (coreHomToIso_hom_apply ht₀ ht₁ x g v).symm)

/-- `coreHomToIso` turns `IdMap` conjugation `inv m₀ ≫ (wkU.map u).map g ≫ m₁` into
conjugation of `(coreHomToIso ... g).hom` by `el t₀` on the left and `el t₁` on the right. -/
lemma coreHomToIso_conj {Δ : Ctx.{4}} {t₀ t₁ : Δ ⟶ uHomSeq[1].Tm}
    (ht₀ : t₀ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    (ht₁ : t₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Δ)
    {x y : Δ} (u : x ⟶ y)
    (g : PGrpd.objFiber' (wkU_forget_eq ht₀) x ⟶ PGrpd.objFiber' (wkU_forget_eq ht₁) x)
    (a : elObj t₀ ht₀ y) :
    (coreHomToIso ht₀ ht₁ y
      (inv (PGrpd.mapFiber' (wkU_forget_eq ht₀) u) ≫
        (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).map g) ≫
        PGrpd.mapFiber' (wkU_forget_eq ht₁) u)).hom a =
    (toCoreAsSmallEquiv (uHomSeq.el (by decide) t₁ ht₁)).map u
      ((coreHomToIso ht₀ ht₁ x g).hom
        ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t₀ ht₀)).map (inv u) a)) := by
  let Fy := (eqToHom (toCoreAsSmallEquiv_wkU_obj y) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0))))
  let Fx := (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0))))
  let m₀ := PGrpd.mapFiber' (wkU_forget_eq ht₀) u
  let m₁ := PGrpd.mapFiber' (wkU_forget_eq ht₁) u
  let gu := ((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).map g
  have hmap_comp : (Fy.map (inv m₀ ≫ gu ≫ m₁)).iso.hom =
      (inv (Fy.map m₀)).iso.hom ≫ (Fy.map gu).iso.hom ≫ (Fy.map m₁).iso.hom := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_inv]
    rfl
  have hdown_comp : AsSmall.down.map (Fy.map (inv m₀ ≫ gu ≫ m₁)).iso.hom =
      AsSmall.down.map (inv (Fy.map m₀)).iso.hom ≫
        AsSmall.down.map (Fy.map gu).iso.hom ≫
        AsSmall.down.map (Fy.map m₁).iso.hom := by
    rw [hmap_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  refine (coreHomToIso_hom_apply ht₀ ht₁ y _ a).trans ?_
  refine (congrArg (eqToIso (elObj_eq_down t₁ ht₁ y)).symm.hom (typeCat_hom_congr hdown_comp _)).trans ?_
  -- Step 1: Identify `AsSmall.down.map (inv (Fy.map m₀)).iso.hom ((eqToIso _).hom a)`
  have hobj₀ : Fy.obj (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).obj
        (PGrpd.objFiber' (wkU_forget_eq ht₀) x)) =
      Fx.obj (PGrpd.objFiber' (wkU_forget_eq ht₀) x) :=
    wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₀) x)
  have hobj₁ : Fy.obj (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Δ)).map u).obj
        (PGrpd.objFiber' (wkU_forget_eq ht₁) x)) =
      Fx.obj (PGrpd.objFiber' (wkU_forget_eq ht₁) x) :=
    wkU_map_obj_eq u (PGrpd.objFiber' (wkU_forget_eq ht₁) x)
  have hstep1 : AsSmall.down.map (inv (Fy.map m₀)).iso.hom ((eqToIso (elObj_eq_down t₀ ht₀ y)).hom a) =
      (eqToIso ((elObj_eq_down t₀ ht₀ x).trans
        (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of) hobj₀.symm))).hom
        ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t₀ ht₀)).map (inv u) a) := by
    let a' := (toCoreAsSmallEquiv (uHomSeq.el (by decide) t₀ ht₀)).map (inv u) a
    have hfm := elMap_eq_map t₀ ht₀ u a'
    have hinv_u : (toCoreAsSmallEquiv (uHomSeq.el (by decide) t₀ ht₀)).map u a' = a := by
      change ((toCoreAsSmallEquiv (uHomSeq.el (by decide) t₀ ht₀)).map (inv u) ≫
        (toCoreAsSmallEquiv (uHomSeq.el (by decide) t₀ ht₀)).map u) a = a
      rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl
    rw [hinv_u] at hfm
    have hfm' : AsSmall.down.map (Fy.map m₀).iso.hom
        ((eqToIso ((elObj_eq_down t₀ ht₀ x).trans
          (congrArg (fun c : Core (AsSmall.{1} (Type 0)) => AsSmall.down.obj c.of) hobj₀.symm))).hom a') =
        (eqToIso (elObj_eq_down t₀ ht₀ y)).hom a := by
      have hcancel_iso : ∀ {X Y : Type 0} (h : X = Y) (w : Y),
          (eqToIso h).hom ((eqToIso h).symm.hom w) = w := by rintro _ _ rfl w; rfl
      exact (hcancel_iso (elObj_eq_down t₀ ht₀ y) _).symm.trans
        (congrArg (eqToIso (elObj_eq_down t₀ ht₀ y)).hom hfm)
    have hcancel : ∀ w, AsSmall.down.map (inv (Fy.map m₀)).iso.hom (AsSmall.down.map (Fy.map m₀).iso.hom w) = w := by
      intro w
      have hcomp : AsSmall.down.map (Fy.map m₀).iso.hom ≫ AsSmall.down.map (inv (Fy.map m₀)).iso.hom = 𝟙 _ := by
        have h3 : (Fy.map m₀).iso.hom ≫ (inv (Fy.map m₀)).iso.hom = 𝟙 _ := by
          change (Fy.map m₀ ≫ inv (Fy.map m₀)).iso.hom = 𝟙 _
          rw [IsIso.hom_inv_id]; rfl
        exact (CategoryTheory.Functor.map_comp AsSmall.down _ _).symm.trans
          ((congrArg AsSmall.down.map h3).trans (CategoryTheory.Functor.map_id AsSmall.down _))
      exact typeCat_hom_congr hcomp w
    exact (congrArg (AsSmall.down.map (inv (Fy.map m₀)).iso.hom) hfm'.symm).trans (hcancel _)
  exact (congrArg (eqToIso (elObj_eq_down t₁ ht₁ y)).symm.hom
    (congrArg (AsSmall.down.map (Fy.map m₁).iso.hom)
      (congrArg (AsSmall.down.map (Fy.map gu).iso.hom) hstep1))).trans <|
    (congrArg (eqToIso (elObj_eq_down t₁ ht₁ y)).symm.hom
      (congrArg (AsSmall.down.map (Fy.map m₁).iso.hom)
        (coreHomToIso_wkU_map ht₀ ht₁ u g _))).trans
      (elMap_eq_map t₁ ht₁ u _)

private lemma idAB_hom_subsingleton (x : Γ₂.1) (a b : (toCoreAsSmallEquiv IdAB₂).obj x) :
    Subsingleton (a ⟶ b) := by
  have hIdEq : toCoreAsSmallEquiv IdAB₂ =
      FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv
      (FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp))
  have h := CategoryTheory.Functor.congr_obj hIdEq x
  have aux : ∀ (G : Grpd.{1, 1})
      (hG : G = Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶
        PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x)))
      (a b : G), Subsingleton (a ⟶ b) := by
    rintro _ rfl a b
    exact ⟨fun ⟨h1⟩ ⟨h2⟩ => by congr 1⟩
  exact aux _ h a b

/-- Direct construction of the body of `ua₂ : Equiv₀₀ A B → Id (Type₀) A B` as a `PGrpd.{1, 1}`
functor over `uHomSeq[0].disp EquivAB₂ ≫ IdAB₂`. -/
def ua₂_pgrpd : (DiscreteU.ext EquivAB₂ : Type 4) ⥤ PGrpd.{1, 1} where
  obj p :=
    ⟨(toCoreAsSmallEquiv IdAB₂).obj p.base,
     (eqToHom (show Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) p.base ⟶
          PGrpd.objFiber' (wkU_forget_eq vB₂_tp) p.base)) =
        (toCoreAsSmallEquiv IdAB₂).obj p.base by
          have h : toCoreAsSmallEquiv IdAB₂ =
              FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) :=
            Equiv.apply_symm_apply toCoreAsSmallEquiv
              (FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp))
          exact (CategoryTheory.Functor.congr_obj h p.base).symm) : _ ⥤ _).obj
      (Discrete.mk (isoToCoreHom vA₂_tp vB₂_tp p.base
        (eqToIso (congrArg (fun F => (toCoreAsSmallEquiv F).obj p.base) A₂_eq_el).symm ≪≫
          (unpackEquiv p.base p.fiber.as).toIso)))⟩
  map {p q} u := by
    refine ⟨(toCoreAsSmallEquiv IdAB₂).map u.base, ?_⟩
    have hIdEq : toCoreAsSmallEquiv IdAB₂ =
        FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) :=
      Equiv.apply_symm_apply toCoreAsSmallEquiv
        (FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp))
    have hmap := CategoryTheory.Functor.congr_hom hIdEq u.base
    let castObj (r : DiscreteU.ext EquivAB₂) :
        Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) r.base ⟶
          PGrpd.objFiber' (wkU_forget_eq vB₂_tp) r.base)) ⥤ (toCoreAsSmallEquiv IdAB₂).obj r.base :=
      eqToHom (CategoryTheory.Functor.congr_obj hIdEq r.base).symm
    have hstep : ((toCoreAsSmallEquiv IdAB₂).map u.base).obj
        ((castObj p).obj (Discrete.mk (isoToCoreHom vA₂_tp vB₂_tp p.base
          (eqToIso (congrArg (fun F => (toCoreAsSmallEquiv F).obj p.base) A₂_eq_el).symm ≪≫
            (unpackEquiv p.base p.fiber.as).toIso)))) =
        (castObj q).obj (Discrete.mk (isoToCoreHom vA₂_tp vB₂_tp q.base
          (eqToIso (congrArg (fun F => (toCoreAsSmallEquiv F).obj q.base) A₂_eq_el).symm ≪≫
            (unpackEquiv q.base q.fiber.as).toIso))) := by
      have hnat : ((castObj p) ⋙ (toCoreAsSmallEquiv IdAB₂).map u.base) =
          FunctorOperation.IdMap (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) u.base ⋙ castObj q := by
        dsimp only [castObj]
        change eqToHom (CategoryTheory.Functor.congr_obj hIdEq p.base).symm ≫
            (toCoreAsSmallEquiv IdAB₂).map u.base =
          FunctorOperation.IdMap (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) u.base ≫
            eqToHom (CategoryTheory.Functor.congr_obj hIdEq q.base).symm
        rw [hmap, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; rfl
      refine (congrArg (fun F : _ ⥤ _ => F.obj _) hnat).trans ?_
      apply congrArg (castObj q).obj
      apply Discrete.ext
      refine (isoToCoreHom_coreHomToIso vA₂_tp vB₂_tp q.base _).symm.trans ?_
      apply congrArg (isoToCoreHom vA₂_tp vB₂_tp q.base)
      ext a
      have heq_e : q.fiber.as = (toCoreAsSmallEquiv EquivAB₂).map u.base p.fiber.as := u.fiber.eq.symm
      have hA_inv : (toCoreAsSmallEquiv A₂).map u.base ((toCoreAsSmallEquiv A₂).map (inv u.base)
          ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj q.base) A₂_eq_el).symm : _ ⟶ _) a)) =
          (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj q.base) A₂_eq_el).symm : _ ⟶ _) a := by
        change ((toCoreAsSmallEquiv A₂).map (inv u.base) ≫ (toCoreAsSmallEquiv A₂).map u.base) _ = _
        rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl
      have hnat_e := unpackEquiv_natural u.base p.fiber.as
        ((toCoreAsSmallEquiv A₂).map (inv u.base)
          ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj q.base) A₂_eq_el).symm : _ ⟶ _) a))
      rw [hA_inv, ← heq_e] at hnat_e
      have hconj := coreHomToIso_conj vA₂_tp vB₂_tp u.base
        (isoToCoreHom vA₂_tp vB₂_tp p.base
          (eqToIso (congrArg (fun F => (toCoreAsSmallEquiv F).obj p.base) A₂_eq_el).symm ≪≫
            (unpackEquiv p.base p.fiber.as).toIso)) a
      rw [coreHomToIso_isoToCoreHom] at hconj
      refine hconj.trans ?_
      have hA2_comm :
          (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj p.base) A₂_eq_el).symm : _ ⟶ _)
            ((toCoreAsSmallEquiv (uHomSeq.el (by decide) vA₂ vA₂_tp)).map (inv u.base) a) =
          (toCoreAsSmallEquiv A₂).map (inv u.base)
            ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj q.base) A₂_eq_el).symm : _ ⟶ _) a) := by
        have h := CategoryTheory.Functor.congr_hom (congrArg toCoreAsSmallEquiv A₂_eq_el) (inv u.base)
        change ((toCoreAsSmallEquiv (uHomSeq.el (by decide) vA₂ vA₂_tp)).map (inv u.base) ≫
            eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj p.base) A₂_eq_el).symm) a =
          (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj q.base) A₂_eq_el).symm ≫
            (toCoreAsSmallEquiv A₂).map (inv u.base)) a
        rw [h, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      change (toCoreAsSmallEquiv B₂).map u.base
        ((unpackEquiv p.base p.fiber.as).f
          ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj p.base) A₂_eq_el).symm : _ ⟶ _)
            ((toCoreAsSmallEquiv (uHomSeq.el (by decide) vA₂ vA₂_tp)).map (inv u.base) a))) = _
      rw [hA2_comm, ← hnat_e]; rfl
    exact eqToHom hstep
  map_id p := by
    apply Functor.Grothendieck.Hom.ext
    · exact @Subsingleton.elim _ (idAB_hom_subsingleton p.base _ _) _ _
    · exact CategoryTheory.Functor.map_id (toCoreAsSmallEquiv IdAB₂) p.base
  map_comp u₁ u₂ := by
    apply Functor.Grothendieck.Hom.ext
    · exact @Subsingleton.elim _ (idAB_hom_subsingleton _ _ _) _ _
    · exact CategoryTheory.Functor.map_comp (toCoreAsSmallEquiv IdAB₂) u₁.base u₂.base

def ua₂_body : DiscreteU.ext EquivAB₂ ⟶ uHomSeq[1].Tm :=
  toCoreAsSmallEquiv.symm ua₂_pgrpd

lemma ua₂_body_tp : ua₂_body ≫ uHomSeq[1].tp = DiscreteU.disp EquivAB₂ ≫ IdAB₂ := by
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv ua₂_body = ua₂_pgrpd :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv ua₂_pgrpd
  refine (congrArg (· ⋙ PGrpd.forgetToGrpd.{1, 1}) h1).trans ?_
  have h2 : toCoreAsSmallEquiv (DiscreteU.disp EquivAB₂ ≫ IdAB₂) =
      DiscreteU.disp EquivAB₂ ⋙ toCoreAsSmallEquiv IdAB₂ :=
    toCoreAsSmallEquiv_apply_comp_left (DiscreteU.disp EquivAB₂) IdAB₂
  refine Eq.trans ?_ h2.symm
  refine CategoryTheory.Functor.ext
    (fun p => show (toCoreAsSmallEquiv IdAB₂).obj p.base =
      (toCoreAsSmallEquiv IdAB₂).obj ((DiscreteU.disp EquivAB₂).obj p) from rfl)
    (fun _ _ _ => ?_)
  dsimp only [Functor.comp_map, PGrpd.forgetToGrpd_map, ua₂_pgrpd]
  exact (Category.id_comp _).symm.trans (Category.comp_id _).symm

/-- `ua₂ : Equiv₀₀ A B → Id (Type₀) A B` in `U.{1, 4}` over `Γ₂`. -/
def ua₂ : Γ₂.1 ⟶ uHomSeq[1].Tm :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).lam (A := EquivAB₂)
    (DiscreteU.disp EquivAB₂ ≫ IdAB₂) ua₂_body ua₂_body_tp

lemma ua₂_tp : ua₂ ≫ uHomSeq[1].tp = UaTy₂ :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).lam_tp ..

lemma ua₂_unLam :
    (uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam
      (DiscreteU.disp EquivAB₂ ≫ IdAB₂) ua₂ ua₂_tp = ua₂_body :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_lam ..

/-! ### Diagonal, Reflexivity, and Naturality of `toEquiv₂` -/

lemma idAB_obj_eq (x : Γ₂.1) :
    (toCoreAsSmallEquiv IdAB₂).obj x =
      Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶
        PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x)) := by
  have hIdEq : toCoreAsSmallEquiv IdAB₂ =
      FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv
      (FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp))
  exact CategoryTheory.Functor.congr_obj hIdEq x

/-- Diagonal section `Γ₁ ⟶ Γ₂` sending `A ↦ (A, A)`. -/
def diag₁ : Γ₁.1 ⟶ Γ₂.1 := uHomSeq[1].sec U₁ vA₁ vA₁_tp

lemma diag₁_disp : diag₁ ≫ uHomSeq[1].disp U₁ = 𝟙 Γ₁.1 := uHomSeq[1].sec_disp U₁ vA₁ vA₁_tp
lemma diag₁_vA₂ : diag₁ ≫ vA₂ = vA₁ :=
  (Category.assoc ..).symm.trans ((congrArg (· ≫ vA₁) diag₁_disp).trans (Category.id_comp vA₁))
lemma diag₁_vB₂ : diag₁ ≫ vB₂ = vA₁ := uHomSeq[1].sec_var U₁ vA₁ vA₁_tp

lemma diag₁_A₂ : diag₁ ≫ A₂ = A₁ :=
  (Category.assoc ..).symm.trans ((congrArg (· ≫ A₁) diag₁_disp).trans (Category.id_comp A₁))

lemma diag₁_B₂ : diag₁ ≫ B₂ = A₁ :=
  (uHomSeq.comp_el (by decide) diag₁ vB₂ vB₂_tp).trans <|
    (uHomSeq.homSucc 0).U_pb.hom_ext
      (((uHomSeq.homSucc 0).U_pb.lift_fst ..).trans <|
        diag₁_vB₂.trans ((uHomSeq.homSucc 0).U_pb.lift_fst ..).symm)
      (isTerminal.hom_ext _ _)

/-- Reflexivity term `refl A : Id (Type₀) A A` over `Γ₁`. -/
def reflA₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := (uHomSeq.idIntro 1 (by decide)).refl vA₁ vA₁_tp

lemma reflA₁_tp : reflA₁ ≫ uHomSeq[1].tp = diag₁ ≫ IdAB₂ := by
  refine ((uHomSeq.idIntro 1 (by decide)).refl_tp vA₁ vA₁_tp).trans ?_
  refine Eq.trans ?_ ((uHomSeq.idIntro 1 (by decide)).Id_comp diag₁ vA₂ vB₂ vA₂_tp vB₂_tp)
  have aux : ∀ (a b : Γ₁.1 ⟶ uHomSeq[1].Tm) (ha : a = vA₁) (hb : b = vA₁)
      (ha_tp : a ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1)
      (hb_tp : b ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1),
      (uHomSeq.idIntro 1 (by decide)).Id vA₁ vA₁ vA₁_tp vA₁_tp =
        (uHomSeq.idIntro 1 (by decide)).Id a b ha_tp hb_tp := by
    rintro _ _ rfl rfl _ _; rfl
  exact aux (diag₁ ≫ vA₂) (diag₁ ≫ vB₂) diag₁_vA₂ diag₁_vB₂ _ _

/-- Section `Γ₁ ⟶ Γ₂ . Id (Type₀) A B` sending `A ↦ (A, A, refl A)`. -/
def diagRefl₁ : Γ₁.1 ⟶ uHomSeq[1].ext IdAB₂ :=
  uHomSeq[1].substCons diag₁ IdAB₂ reflA₁ reflA₁_tp

lemma diagRefl₁_disp : diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ = diag₁ :=
  uHomSeq[1].substCons_disp diag₁ IdAB₂ reflA₁ reflA₁_tp

lemma diagRefl₁_var : diagRefl₁ ≫ uHomSeq[1].var IdAB₂ = reflA₁ :=
  uHomSeq[1].substCons_var diag₁ IdAB₂ reflA₁ reflA₁_tp

/-- Canonical morphism `u_p : diag₁.obj x.base ⟶ x` in `Γ₂.1 = ∫(toCoreAsSmallEquiv U₁)`
whose base is `𝟙 x.base` and whose fiber is `p_core : A_x ≅ B_x`. -/
def diagToHom (x : Γ₂.1)
    (p : PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶ PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x) :
    diag₁.obj x.base ⟶ x := by
  have hbase : (diag₁.obj x.base).base = x.base :=
    congrArg (fun F : Γ₁.1 ⟶ Γ₁.1 => F.obj x.base) diag₁_disp
  have hfib_A : HEq (diag₁.obj x.base).fiber (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x) := by
    have h1 : HEq (diag₁.obj x.base).fiber ((toCoreAsSmallEquiv vA₁).obj x.base).fiber := by
      have hv : diag₁ ≫ U.{1, 4}.var U₁ = vA₁ := diag₁_vB₂
      have aux : ∀ (s : Γ₁.1 ⟶ U.{1, 4}.Tm), s = diag₁ ≫ U.{1, 4}.var U₁ →
          HEq (diag₁.obj x.base).fiber ((toCoreAsSmallEquiv s).obj x.base).fiber := by
        rintro _ rfl; rfl
      exact aux vA₁ hv.symm
    have h2 : HEq ((toCoreAsSmallEquiv vA₁).obj x.base).fiber
        (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x) :=
      (PGrpd.objFiber'_heq (wkU_forget_eq vA₂_tp)).symm
    exact h1.trans h2
  have hfib_B : HEq x.fiber (PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x) :=
    (PGrpd.objFiber'_heq (wkU_forget_eq vB₂_tp)).symm
  have hfib_A_eq : ((toCoreAsSmallEquiv U₁).map (eqToHom hbase)).obj (diag₁.obj x.base).fiber =
      PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x := by
    apply eq_of_heq
    have hmap_heq : ∀ {a b : Γ₁.1} (hab : a = b) (c : (toCoreAsSmallEquiv U₁).obj a),
        HEq (((toCoreAsSmallEquiv U₁).map (eqToHom hab)).obj c) c := by
      rintro _ _ rfl c; simp
    exact (hmap_heq hbase _).trans hfib_A
  have hfib_B_eq : x.fiber = PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x := eq_of_heq hfib_B
  exact ⟨eqToHom hbase, eqToHom hfib_A_eq ≫ p ≫ eqToHom hfib_B_eq.symm⟩

lemma diagToHom_disp (x : Γ₂.1)
    (p : PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶ PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x) :
    (uHomSeq[1].disp U₁).map (diagToHom x p) =
      eqToHom (congrArg (fun F : Γ₁.1 ⟶ Γ₁.1 => F.obj x.base) diag₁_disp) :=
  rfl

/-- Along `diagToHom x p`, `A₂.map` is the `eqToHom` identification of `A₂ (diag₁ x.base)` with `A₂ x`. -/
lemma A₂_map_diagToHom (x : Γ₂.1)
    (p : PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶ PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x)
    (a : (toCoreAsSmallEquiv A₂).obj (diag₁.obj x.base)) :
    (toCoreAsSmallEquiv A₂).map (diagToHom x p) a =
      (eqToHom (congrArg (fun y : Γ₁.1 => (toCoreAsSmallEquiv A₁).obj y)
        (congrArg (fun F : Γ₁.1 ⟶ Γ₁.1 => F.obj x.base) diag₁_disp)) : _ ⟶ _) a := by
  have h1 : (toCoreAsSmallEquiv A₂).map (diagToHom x p) =
      (toCoreAsSmallEquiv A₁).map ((uHomSeq[1].disp U₁).map (diagToHom x p)) := rfl
  rw [h1, diagToHom_disp]
  have aux : ∀ {y z : Γ₁.1} (h : y = z) (v : (toCoreAsSmallEquiv A₁).obj y),
      (toCoreAsSmallEquiv A₁).map (eqToHom h) v =
        (eqToHom (congrArg (toCoreAsSmallEquiv A₁).obj h) : _ ⟶ _) v := by
    rintro _ _ rfl v; simp
  exact aux _ a

/-- Along `diagToHom x p`, `B₂.map` is `(coreHomToIso vA₂_tp vB₂_tp x p).hom` (up to `eqToHom`). -/
lemma B₂_map_diagToHom (x : Γ₂.1)
    (p : PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶ PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x)
    (a : (toCoreAsSmallEquiv B₂).obj (diag₁.obj x.base)) :
    (toCoreAsSmallEquiv B₂).map (diagToHom x p) a =
      (coreHomToIso vA₂_tp vB₂_tp x p).hom
        ((eqToHom (show (toCoreAsSmallEquiv B₂).obj (diag₁.obj x.base) = elObj vA₂ vA₂_tp x by
            exact (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x.base).trans
              ((CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv A₂_eq_el) x))) : _ ⟶ _) a) := by
  have hB := elMap_eq_map vB₂ vB₂_tp (diagToHom x p) a
  refine hB.symm.trans ?_
  refine (congrArg (eqToIso (elObj_eq_down vB₂ vB₂_tp x)).symm.hom ?_).trans
    (coreHomToIso_hom_apply vA₂_tp vB₂_tp x p _).symm
  -- Identify `PGrpd.mapFiber' (wkU_forget_eq vB₂_tp) (diagToHom x p)` with `p` (up to `eqToHom`)
  have hpm_heq : HEq (PGrpd.mapFiber' (wkU_forget_eq vB₂_tp) (diagToHom x p)) p := by
    have h1 : HEq (PGrpd.mapFiber' (wkU_forget_eq vB₂_tp) (diagToHom x p))
        ((toCoreAsSmallEquiv vB₂).map (diagToHom x p)).fiber := by
      dsimp only [PGrpd.mapFiber', PGrpd.mapFiber'EqToHom, PGrpd.objFiber'EqToHom]
      have hheq : ∀ (G : Grpd.{1, 1}) (hG : G = (toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Γ₂.1)).obj x)
          {u v : G} (m : u ⟶ v), HEq ((eqToHom hG : G ⥤ _).map m) m := by
        rintro _ rfl _ _ m; rfl
      have hcomp_eq : ∀ {C : Type 1} [Category.{1} C] {u v w : C} (huv : u = v) (m : v ⟶ w),
          HEq (eqToHom huv ≫ m) m := by
        rintro _ _ _ _ _ rfl m; simp
      exact (hcomp_eq _ _).trans (hheq _ _ _)
    have h2 : ((toCoreAsSmallEquiv vB₂).map (diagToHom x p)).fiber = (diagToHom x p).fiber := rfl
    have h3 : HEq (diagToHom x p).fiber p := by
      dsimp only [diagToHom]
      have hcomp_l : ∀ {C : Type 1} [Category.{1} C] {u v w : C} (huv : u = v) (m : v ⟶ w),
          HEq (eqToHom huv ≫ m) m := by rintro _ _ _ _ _ rfl m; simp
      have hcomp_r : ∀ {C : Type 1} [Category.{1} C] {u v w : C} (m : u ⟶ v) (hvw : v = w),
          HEq (m ≫ eqToHom hvw) m := by rintro _ _ _ _ _ m rfl; simp
      exact (hcomp_l _ _).trans (hcomp_r p _)
    exact h1.trans ((heq_of_eq h2).trans h3)
  have hFx_heq : HEq
      ((eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map
        (PGrpd.mapFiber' (wkU_forget_eq vB₂_tp) (diagToHom x p)))
      ((eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).map p) := by
    have hheq : ∀ (G : Grpd.{1, 1}) (hG : G = Grpd.of (Core (AsSmall.{1} (Type 0))))
        {u v : G} (m : u ⟶ v), HEq ((eqToHom hG : G ⥤ _).map m) m := by
      rintro _ rfl _ _ m; rfl
    exact (hheq _ _ _).trans (hpm_heq.trans (hheq _ _ _).symm)
  have hgen : ∀ {X₀ X₁ : Type 0} {c0 c0' c1 : Core (AsSmall.{1} (Type 0))}
      (hc0 : c0 = c0') (hX₀ : X₀ = AsSmall.down.obj c0.of) (hX₁ : X₁ = AsSmall.down.obj c0'.of)
      (hX : X₀ = X₁) (m : c0 ⟶ c1) (m' : c0' ⟶ c1) (hm : HEq m m') (v : X₀),
      AsSmall.down.map m.iso.hom ((eqToIso hX₀).hom v) =
        AsSmall.down.map m'.iso.hom ((eqToIso hX₁).hom ((eqToHom hX : X₀ ⟶ X₁) v)) := by
    rintro _ _ _ _ _ rfl rfl rfl hX m m' hm v
    have hm' : m = m' := eq_of_heq hm
    subst hm'; rw [typeCat_eqToHom_refl]
  have hc0 : (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj
      (((toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Γ₂.1)).map (diagToHom x p)).obj
        (PGrpd.objFiber' (wkU_forget_eq vB₂_tp) (diag₁.obj x.base))) =
      (eqToHom (toCoreAsSmallEquiv_wkU_obj x) : _ ⥤ Grpd.of (Core (AsSmall.{1} (Type 0)))).obj
        (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x) := by
    refine (wkU_map_obj_eq (diagToHom x p) _).trans ?_
    apply eq_of_heq
    have hcast : ∀ (G : Grpd.{1, 1}) (hG : G = Grpd.of (Core (AsSmall.{1} (Type 0)))) (c : G),
        HEq ((eqToHom hG : G ⥤ _).obj c) c := by rintro _ rfl c; rfl
    have h1 : HEq (PGrpd.objFiber' (wkU_forget_eq vB₂_tp) (diag₁.obj x.base))
        (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x) := by
      have hv : diag₁ ≫ vB₂ = vA₁ := diag₁_vB₂
      have aux : ∀ (s : Γ₁.1 ⟶ U.{1, 4}.Tm), s = diag₁ ≫ vB₂ →
          HEq ((toCoreAsSmallEquiv vB₂).obj (diag₁.obj x.base)).fiber ((toCoreAsSmallEquiv s).obj x.base).fiber := by
        rintro _ rfl; rfl
      exact (PGrpd.objFiber'_heq (wkU_forget_eq vB₂_tp)).trans <|
        (aux vA₁ hv.symm).trans (PGrpd.objFiber'_heq (wkU_forget_eq vA₂_tp)).symm
    exact (hcast _ _ _).trans (h1.trans (hcast _ _ _).symm)
  exact hgen hc0 _ (elObj_eq_down vA₂ vA₂_tp x) _ _ _ hFx_heq a

private lemma diagRefl_fib_heq (x : Γ₂.1) :
    HEq (((eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) : _ ⥤ _).obj
        (diagRefl₁.obj x.base).fiber).as)
      (𝟙 (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base)) := by
  have hvar : diagRefl₁ ≫ U.{1, 4}.var IdAB₂ = reflA₁ := diagRefl₁_var
  have h1 : HEq (diagRefl₁.obj x.base).fiber ((toCoreAsSmallEquiv reflA₁).obj x.base).fiber := by
    have aux : ∀ (s : Γ₁.1 ⟶ U.{1, 4}.Tm), s = diagRefl₁ ≫ U.{1, 4}.var IdAB₂ →
        HEq (diagRefl₁.obj x.base).fiber ((toCoreAsSmallEquiv s).obj x.base).fiber := by
      rintro _ rfl; rfl
    exact aux reflA₁ hvar.symm
  have h2 : HEq ((eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) : _ ⥤ _).obj
        (diagRefl₁.obj x.base).fiber)
      (diagRefl₁.obj x.base).fiber := by
    have hcast : ∀ (G H : Grpd.{1, 1}) (hG : G = H) (c : G), HEq ((eqToHom hG : G ⥤ H).obj c) c := by
      rintro _ _ rfl c; rfl
    exact hcast _ _ _ _
  have h3 : HEq ((toCoreAsSmallEquiv reflA₁).obj x.base).fiber
      (Discrete.mk (𝟙 (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base))) := by
    let p_const : GroupoidModel.cylinder.{4}.I.obj Γ₁.1 ⟶ U.{1, 4}.Tm :=
      GroupoidModel.cylinder.{4}.π.app Γ₁.1 ≫ vA₁
    have hp_const_tp : toCoreAsSmallEquiv.{1, 4, 4, 4} p_const ⋙ PGrpd.forgetToGrpd =
        CategoryTheory.Prod.snd Grpd.Interval Γ₁.1 ⋙ toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Γ₁.1) := by
      have h : p_const ≫ U.{1, 4}.tp = GroupoidModel.cylinder.{4}.π.app Γ₁.1 ≫ (uHomSeq.homSucc 0).wkU Γ₁.1 :=
        (Category.assoc ..).trans (congrArg _ vA₁_tp)
      exact (toCoreAsSmallEquiv_apply_comp_right.{1, 4, 4, 4} p_const PGrpd.forgetToGrpd).symm.trans
        ((congrArg toCoreAsSmallEquiv h).trans (toCoreAsSmallEquiv_apply_comp_left _ _))
    have hrefl_eq : toCoreAsSmallEquiv reflA₁ =
        FunctorOperation.Path.path hp_const_tp :=
      Equiv.apply_symm_apply toCoreAsSmallEquiv (FunctorOperation.Path.path hp_const_tp)
    have hfib_path : HEq ((toCoreAsSmallEquiv reflA₁).obj x.base).fiber
        (FunctorOperation.Path.pathFibObj hp_const_tp x.base) := by
      have aux : ∀ (G : Γ₁.1 ⥤ PGrpd.{1, 1}), G = FunctorOperation.Path.path hp_const_tp →
          HEq (G.obj x.base).fiber (FunctorOperation.Path.pathFibObj hp_const_tp x.base) := by
        rintro _ rfl; rfl
      exact aux _ hrefl_eq
    have hpf_id : HEq (FunctorOperation.Path.pathFibObj hp_const_tp x.base)
        (Discrete.mk (𝟙 (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base))) := by
      have hmap_id : HEq (PGrpd.mapFiber' hp_const_tp (FunctorOperation.Path.ft x.base))
          (𝟙 ((toCoreAsSmallEquiv vA₁).obj x.base).fiber) := by
        have hmf : ((toCoreAsSmallEquiv p_const).map (FunctorOperation.Path.ft x.base)).fiber =
            ((toCoreAsSmallEquiv vA₁).map (𝟙 x.base)).fiber := rfl
        have hmid : HEq ((toCoreAsSmallEquiv vA₁).map (𝟙 x.base)).fiber
            (𝟙 ((toCoreAsSmallEquiv vA₁).obj x.base).fiber) := by
          have h : (toCoreAsSmallEquiv vA₁).map (𝟙 x.base) = 𝟙 ((toCoreAsSmallEquiv vA₁).obj x.base) :=
            CategoryTheory.Functor.map_id (toCoreAsSmallEquiv vA₁) x.base
          have aux : ∀ {a b : PGrpd.{1, 1}} (m₁ m₂ : a ⟶ b), m₁ = m₂ → HEq m₁.fiber m₂.fiber := by
            rintro _ _ _ _ rfl; rfl
          exact aux _ _ h
        exact (PGrpd.mapFiber'_heq hp_const_tp (FunctorOperation.Path.ft x.base)).trans
          ((heq_of_eq hmf).trans hmid)
      have hobj_heq : HEq (PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.ff x.base))
          (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base) :=
        (PGrpd.objFiber'_heq hp_const_tp).trans (PGrpd.objFiber'_heq (wkU_forget_eq vA₁_tp)).symm
      have hpf_eq : HEq (PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.tt x.base))
          (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base) :=
        (PGrpd.objFiber'_heq hp_const_tp).trans (PGrpd.objFiber'_heq (wkU_forget_eq vA₁_tp)).symm
      have hfib_tt : PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.ff x.base) =
          PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.tt x.base) :=
        eq_of_heq (hobj_heq.trans hpf_eq.symm)
      have hmf_id : HEq (PGrpd.mapFiber' hp_const_tp (FunctorOperation.Path.ft x.base))
          (𝟙 (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base)) := by
        refine hmap_id.trans ?_
        have aux_id : ∀ {G₁ G₂ : Grpd.{1, 1}} (hG : G₁ = G₂) (c₁ : G₁) (c₂ : G₂),
            HEq c₁ c₂ → HEq (𝟙 c₁) (𝟙 c₂) := by
          rintro _ _ rfl c₁ _ h; cases eq_of_heq h; rfl
        exact aux_id (CategoryTheory.Functor.congr_obj (wkU_forget_eq vA₁_tp) x.base) _ _
          (PGrpd.objFiber'_heq (wkU_forget_eq vA₁_tp)).symm
      have hgen_pf : ∀ {C : Type 1} [Category.{1} C] {p0 p1 p2 : C} (hp01 : p0 = p1) (hp12 : p1 = p2)
          (m : p1 ⟶ p2) (hm : HEq m (𝟙 p2)),
          HEq (Discrete.mk (eqToHom hp01 ≫ m)) (Discrete.mk (𝟙 p2)) := by
        rintro _ _ _ _ _ rfl rfl m hm
        cases eq_of_heq hm; simp
      have h1 : PGrpd.objFiber' (FunctorOperation.Path.path0_comp_forgetToGrpd hp_const_tp) x.base =
          ((CategoryTheory.Prod.snd Grpd.Interval Γ₁.1 ⋙ toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Γ₁.1)).map
            (FunctorOperation.Path.ft x.base)).obj (PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.ff x.base)) := by
        simp [FunctorOperation.Path.objFiber'_path0 hp_const_tp]; rfl
      have h2 : ((CategoryTheory.Prod.snd Grpd.Interval Γ₁.1 ⋙ toCoreAsSmallEquiv ((uHomSeq.homSucc 0).wkU Γ₁.1)).map
            (FunctorOperation.Path.ft x.base)).obj (PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.ff x.base)) =
          PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.tt x.base) := by
        simpa using hfib_tt
      have h3' : HEq (PGrpd.mapFiber' hp_const_tp (FunctorOperation.Path.ft x.base))
          (𝟙 (PGrpd.objFiber' hp_const_tp (FunctorOperation.Path.tt x.base))) := by
        refine hmf_id.trans ?_
        have aux_id : ∀ {G₁ G₂ : Grpd.{1, 1}} (hG : G₁ = G₂) (c₁ : G₁) (c₂ : G₂),
            HEq c₁ c₂ → HEq (𝟙 c₁) (𝟙 c₂) := by
          rintro _ _ rfl c₁ _ h; cases eq_of_heq h; rfl
        exact aux_id rfl _ _ hpf_eq.symm
      refine (hgen_pf h1 h2 _ h3').trans ?_
      have aux_d : ∀ {G₁ G₂ : Grpd.{1, 1}} (hG : G₁ = G₂) (c₁ : G₁) (c₂ : G₂),
          HEq c₁ c₂ → HEq (Discrete.mk (𝟙 c₁)) (Discrete.mk (𝟙 c₂)) := by
        rintro _ _ rfl c₁ _ h; cases eq_of_heq h; rfl
      exact aux_d rfl _ _ hpf_eq
    exact hfib_path.trans hpf_id
  have h4 : HEq ((eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) : _ ⥤ _).obj
        (diagRefl₁.obj x.base).fiber)
      (Discrete.mk (𝟙 (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base))) :=
    h2.trans (h1.trans h3)
  have hdisc : ∀ {α β : Type 1} (hα : α = β) (a : Discrete α) (b : Discrete β), HEq a b → HEq a.as b.as := by
    rintro _ _ rfl ⟨a⟩ ⟨b⟩ h; cases eq_of_heq h; rfl
  have hhom_eq : (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) (diagRefl₁.obj x.base).base ⟶
        PGrpd.objFiber' (wkU_forget_eq vB₂_tp) (diagRefl₁.obj x.base).base) =
      (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base ⟶
        PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base) := by
    have aux : ∀ {G₁ G₂ : Grpd.{1, 1}} (hG : G₁ = G₂) (a b : G₁) (c : G₂),
        HEq a c → HEq b c → (a ⟶ b) = (c ⟶ c) := by
      rintro _ _ rfl a b c ha hb; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    have hvA' : diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vA₂ = vA₁ :=
      (Category.assoc ..).symm.trans ((congrArg (· ≫ vA₂) diagRefl₁_disp).trans diag₁_vA₂)
    have hvB' : diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vB₂ = vA₁ :=
      (Category.assoc ..).symm.trans ((congrArg (· ≫ vB₂) diagRefl₁_disp).trans diag₁_vB₂)
    have hA : HEq (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) (diagRefl₁.obj x.base).base)
        (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base) := by
      have a1 : ∀ (t : Γ₁.1 ⟶ U.{1, 4}.Tm), t = diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vA₂ →
          HEq ((toCoreAsSmallEquiv vA₂).obj (diagRefl₁.obj x.base).base).fiber
            ((toCoreAsSmallEquiv t).obj x.base).fiber := by rintro _ rfl; rfl
      exact (PGrpd.objFiber'_heq (wkU_forget_eq vA₂_tp)).trans <|
        (a1 vA₁ hvA'.symm).trans (PGrpd.objFiber'_heq (wkU_forget_eq vA₁_tp)).symm
    have hB : HEq (PGrpd.objFiber' (wkU_forget_eq vB₂_tp) (diagRefl₁.obj x.base).base)
        (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base) := by
      have a2 : ∀ (t : Γ₁.1 ⟶ U.{1, 4}.Tm), t = diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vB₂ →
          HEq ((toCoreAsSmallEquiv vB₂).obj (diagRefl₁.obj x.base).base).fiber
            ((toCoreAsSmallEquiv t).obj x.base).fiber := by rintro _ rfl; rfl
      exact (PGrpd.objFiber'_heq (wkU_forget_eq vB₂_tp)).trans <|
        (a2 vA₁ hvB'.symm).trans (PGrpd.objFiber'_heq (wkU_forget_eq vA₁_tp)).symm
    exact aux ((toCoreAsSmallEquiv_wkU_obj _).trans (toCoreAsSmallEquiv_wkU_obj x.base).symm) _ _ _ hA hB
  exact hdisc hhom_eq _ _ h4

lemma diagRefl_coreHom_id (x : Γ₂.1)
    (v : elObj vA₂ vA₂_tp (diagRefl₁.obj x.base).base) :
    (coreHomToIso vA₂_tp vB₂_tp (diagRefl₁.obj x.base).base
      (((eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) : _ ⥤ _).obj
        (diagRefl₁.obj x.base).fiber).as)).hom v =
    (eqToHom (show elObj vA₂ vA₂_tp (diagRefl₁.obj x.base).base = elObj vB₂ vB₂_tp (diagRefl₁.obj x.base).base by
        have hbase_eq : (diagRefl₁.obj x.base).base = diag₁.obj x.base :=
          congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x.base) diagRefl₁_disp
        refine (congrArg (fun F => (toCoreAsSmallEquiv F).obj (diagRefl₁.obj x.base).base) A₂_eq_el).symm.trans ?_
        refine (congrArg (toCoreAsSmallEquiv A₂).obj hbase_eq).trans ?_
        refine (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_A₂) x.base).trans ?_
        exact (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x.base).symm.trans
          (congrArg (toCoreAsSmallEquiv B₂).obj hbase_eq.symm)) : _ ⟶ _) v := by
  have hrefl_fib := diagRefl_fib_heq x
  have hgen_id : ∀ {G : Grpd.{1, 1}} (heq : G = Grpd.of (Core (AsSmall.{1} (Type 0))))
      {c0 c1 : G} (hc : c0 = c1) (m : c0 ⟶ c1) (hm : HEq m (𝟙 c0))
      {X₀ X₁ : Type 0} (h0 : X₀ = AsSmall.down.obj ((eqToHom heq : _ ⥤ _).obj c0).of)
      (h1 : X₁ = AsSmall.down.obj ((eqToHom heq : _ ⥤ _).obj c1).of)
      (hX : X₀ = X₁) (w : X₀),
      (eqToIso h1).symm.hom (AsSmall.down.map ((eqToHom heq : _ ⥤ _).map m).iso.hom ((eqToIso h0).hom w)) =
        (eqToHom hX : X₀ ⟶ X₁) w := by
    rintro _ rfl _ _ rfl m hm _ _ rfl rfl hX w
    cases eq_of_heq hm
    rfl
  have hvA : diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vA₂ = vA₁ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ vA₂) diagRefl₁_disp).trans diag₁_vA₂)
  have hvB : diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vB₂ = vA₁ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ vB₂) diagRefl₁_disp).trans diag₁_vB₂)
  have hc_eq : PGrpd.objFiber' (wkU_forget_eq vA₂_tp) (diagRefl₁.obj x.base).base =
      PGrpd.objFiber' (wkU_forget_eq vB₂_tp) (diagRefl₁.obj x.base).base := by
    apply eq_of_heq
    have aux : ∀ (s₁ s₂ : Γ₂.1 ⟶ U.{1, 4}.Tm),
        diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ s₁ = vA₁ →
        diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ s₂ = vA₁ →
        HEq ((toCoreAsSmallEquiv s₁).obj (diagRefl₁.obj x.base).base).fiber
          ((toCoreAsSmallEquiv s₂).obj (diagRefl₁.obj x.base).base).fiber := by
      intro s₁ s₂ h1 h2
      have h1' : HEq ((toCoreAsSmallEquiv s₁).obj (diagRefl₁.obj x.base).base).fiber
          ((toCoreAsSmallEquiv vA₁).obj x.base).fiber := by
        have a1 : ∀ (t : Γ₁.1 ⟶ U.{1, 4}.Tm), t = diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ s₁ →
            HEq ((toCoreAsSmallEquiv s₁).obj (diagRefl₁.obj x.base).base).fiber
              ((toCoreAsSmallEquiv t).obj x.base).fiber := by rintro _ rfl; rfl
        exact a1 vA₁ h1.symm
      have h2' : HEq ((toCoreAsSmallEquiv s₂).obj (diagRefl₁.obj x.base).base).fiber
          ((toCoreAsSmallEquiv vA₁).obj x.base).fiber := by
        have a2 : ∀ (t : Γ₁.1 ⟶ U.{1, 4}.Tm), t = diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ s₂ →
            HEq ((toCoreAsSmallEquiv s₂).obj (diagRefl₁.obj x.base).base).fiber
              ((toCoreAsSmallEquiv t).obj x.base).fiber := by rintro _ rfl; rfl
        exact a2 vA₁ h2.symm
      exact h1'.trans h2'.symm
    exact (PGrpd.objFiber'_heq (wkU_forget_eq vA₂_tp)).trans <|
      (aux vA₂ vB₂ hvA hvB).trans (PGrpd.objFiber'_heq (wkU_forget_eq vB₂_tp)).symm
  have hfib_A_heq : HEq (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) (diagRefl₁.obj x.base).base)
      (PGrpd.objFiber' (wkU_forget_eq vA₁_tp) x.base) := by
    have aux : ∀ (t : Γ₁.1 ⟶ U.{1, 4}.Tm), t = diagRefl₁ ≫ uHomSeq[1].disp IdAB₂ ≫ vA₂ →
        HEq ((toCoreAsSmallEquiv vA₂).obj (diagRefl₁.obj x.base).base).fiber
          ((toCoreAsSmallEquiv t).obj x.base).fiber := by rintro _ rfl; rfl
    exact (PGrpd.objFiber'_heq (wkU_forget_eq vA₂_tp)).trans <|
      (aux vA₁ hvA.symm).trans (PGrpd.objFiber'_heq (wkU_forget_eq vA₁_tp)).symm
  have hm_id : HEq
      (((eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) : _ ⥤ _).obj
        (diagRefl₁.obj x.base).fiber).as)
      (𝟙 (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) (diagRefl₁.obj x.base).base)) := by
    refine hrefl_fib.trans ?_
    have aux_id : ∀ (G₁ G₂ : Grpd.{1, 1}) (hG : G₁ = G₂) (c₁ : G₁) (c₂ : G₂),
        HEq c₁ c₂ → HEq (𝟙 c₁) (𝟙 c₂) := by
      rintro _ _ rfl c₁ _ h; cases eq_of_heq h; rfl
    exact aux_id _ _ ((toCoreAsSmallEquiv_wkU_obj x.base).trans (toCoreAsSmallEquiv_wkU_obj _).symm)
      _ _ hfib_A_heq.symm
  exact (coreHomToIso_hom_apply vA₂_tp vB₂_tp (diagRefl₁.obj x.base).base _ v).trans
    (hgen_id (toCoreAsSmallEquiv_wkU_obj _) hc_eq _ hm_id _ _ _ v)

/-- Lift `diagToHom x p` to a morphism `diagRefl₁.obj x.base ⟶ ⟨x, q⟩` in `uHomSeq[1].ext IdAB₂`,
where `q` is the fiber element corresponding to `p`. -/
def diagReflToHom (x : Γ₂.1) (q : (toCoreAsSmallEquiv IdAB₂).obj x) :
    diagRefl₁.obj x.base ⟶ (⟨x, q⟩ : uHomSeq[1].ext IdAB₂) := by
  let p : PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶ PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x :=
    ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj q).as
  have hbase_eq : (diagRefl₁.obj x.base).base = diag₁.obj x.base :=
    congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x.base) diagRefl₁_disp
  refine ⟨eqToHom hbase_eq ≫ diagToHom x p, ?_⟩
  have hIdEq : toCoreAsSmallEquiv IdAB₂ =
      FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) :=
    Equiv.apply_symm_apply toCoreAsSmallEquiv
      (FunctorOperation.Id (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp))
  have hobj_eq : ((toCoreAsSmallEquiv IdAB₂).map (eqToHom hbase_eq ≫ diagToHom x p)).obj
      (diagRefl₁.obj x.base).fiber = q := by
    have hinj : ∀ (a b : (toCoreAsSmallEquiv IdAB₂).obj x),
        ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj a).as =
        ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj b).as → a = b := by
      have aux : ∀ (G : Grpd.{1, 1})
          (hG : G = Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶
            PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x)))
          (a b : G),
          ((eqToHom hG : G ⥤ _).obj a).as = ((eqToHom hG : G ⥤ _).obj b).as → a = b := by
        rintro _ rfl ⟨a⟩ ⟨b⟩ h; cases h; rfl
      exact aux _ (idAB_obj_eq x)
    apply hinj
    let u := eqToHom hbase_eq ≫ diagToHom x p
    have hmap := CategoryTheory.Functor.congr_hom hIdEq u
    have hnat : (toCoreAsSmallEquiv IdAB₂).map u ⋙ (eqToHom (idAB_obj_eq x) : _ ⥤ _) =
        (eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) : _ ⥤ _) ⋙
          FunctorOperation.IdMap (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) u := by
      change (toCoreAsSmallEquiv IdAB₂).map u ≫ eqToHom (idAB_obj_eq x) =
        eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) ≫
          FunctorOperation.IdMap (wkU_forget_eq vA₂_tp) (wkU_forget_eq vB₂_tp) u
      refine (congrArg (· ≫ eqToHom (idAB_obj_eq x)) hmap).trans ?_
      refine (Category.assoc (eqToHom _) _ _).trans ?_
      refine congrArg (eqToHom (idAB_obj_eq (diagRefl₁.obj x.base).base) ≫ ·) ?_
      exact (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (Category.comp_id _)
    refine (congrArg (fun F : _ ⥤ _ => (F.obj (diagRefl₁.obj x.base).fiber).as) hnat).trans ?_
    refine (isoToCoreHom_coreHomToIso vA₂_tp vB₂_tp x _).symm.trans ?_
    refine (congrArg (isoToCoreHom vA₂_tp vB₂_tp x) ?_).trans (isoToCoreHom_coreHomToIso vA₂_tp vB₂_tp x p)
    ext a
    refine (coreHomToIso_conj vA₂_tp vB₂_tp u _ a).trans ?_
    refine (congrArg ((toCoreAsSmallEquiv (uHomSeq.el (by decide) vB₂ vB₂_tp)).map u)
      (diagRefl_coreHom_id x _)).trans ?_
    -- Now use `B₂_map_diagToHom` and `A₂_map_diagToHom`!
    have hcomp_B : (toCoreAsSmallEquiv (uHomSeq.el (by decide) vB₂ vB₂_tp)).map u =
        (toCoreAsSmallEquiv B₂).map (eqToHom hbase_eq) ≫ (toCoreAsSmallEquiv B₂).map (diagToHom x p) :=
      CategoryTheory.Functor.map_comp (toCoreAsSmallEquiv B₂) (eqToHom hbase_eq) (diagToHom x p)
    refine (typeCat_hom_congr hcomp_B _).trans ?_
    refine (B₂_map_diagToHom x p _).trans ?_
    apply congrArg (coreHomToIso vA₂_tp vB₂_tp x p).hom
    -- Show the argument simplifies back to `a` via `A₂_map_diagToHom`
    have hA_inv : (toCoreAsSmallEquiv (uHomSeq.el (by decide) vA₂ vA₂_tp)).map (inv u) a =
        (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj (diagRefl₁.obj x.base).base) A₂_eq_el) : _ ⟶ _)
          ((toCoreAsSmallEquiv A₂).map (inv u)
            ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm : _ ⟶ _) a)) := by
      have haux : ∀ {F₁ F₂ : Γ₂.1 ⥤ Type 0} (hF : F₁ = F₂) (w : F₂.obj x),
          F₂.map (inv u) w =
            (eqToHom (CategoryTheory.Functor.congr_obj hF (diagRefl₁.obj x.base).base) : _ ⟶ _)
              (F₁.map (inv u) ((eqToHom (CategoryTheory.Functor.congr_obj hF x).symm : _ ⟶ _) w)) := by
        rintro _ _ rfl w; rfl
      exact haux (congrArg toCoreAsSmallEquiv A₂_eq_el) a
    have hA_eqToHom : ∀ (y : Γ₂.1) (hy : y = diag₁.obj x.base) (v : (toCoreAsSmallEquiv A₂).obj y)
        (hB : (toCoreAsSmallEquiv A₂).obj y = (toCoreAsSmallEquiv A₂).obj x),
        (eqToHom hB : _ ⟶ _) v = (toCoreAsSmallEquiv A₂).map (eqToHom hy ≫ diagToHom x p) v := by
      rintro _ rfl v hB
      exact (A₂_map_diagToHom x p v).symm.trans (congrArg (fun m => (toCoreAsSmallEquiv A₂).map m v)
        ((Category.id_comp _).symm.trans (congrArg (· ≫ diagToHom x p) (eqToHom_refl _ rfl).symm)))
    have hB_eqToHom : ∀ {y z : Γ₂.1} (hyz : y = z) (v : (toCoreAsSmallEquiv B₂).obj y),
        (toCoreAsSmallEquiv B₂).map (eqToHom hyz) v =
          (eqToHom (congrArg (toCoreAsSmallEquiv B₂).obj hyz) : _ ⟶ _) v := by
      rintro _ _ rfl v; simp
    refine (congrArg _ (congrArg ((toCoreAsSmallEquiv B₂).map (eqToHom hbase_eq)) (congrArg _ hA_inv))).trans ?_
    refine (congrArg _ (hB_eqToHom hbase_eq _)).trans ?_
    refine (typeCat_eqToHom_trans _ _ _).trans ?_
    refine (typeCat_eqToHom_trans _ _ _).trans ?_
    refine (typeCat_eqToHom_trans _ _ _).trans ?_
    have hA_eq : (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x.base).base = (toCoreAsSmallEquiv A₂).obj x :=
      (congrArg (toCoreAsSmallEquiv A₂).obj hbase_eq).trans
        (congrArg (toCoreAsSmallEquiv A₁).obj (congrArg (fun F : Γ₁.1 ⟶ Γ₁.1 => F.obj x.base) diag₁_disp))
    refine (typeCat_eqToHom_trans hA_eq (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) _).symm.trans ?_
    refine (congrArg (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) : _ ⟶ _)
      (hA_eqToHom (diagRefl₁.obj x.base).base hbase_eq _ hA_eq)).trans ?_
    have hcancel : (toCoreAsSmallEquiv A₂).map u ((toCoreAsSmallEquiv A₂).map (inv u)
        ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm : _ ⟶ _) a)) =
        (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm : _ ⟶ _) a := by
      have hm : (toCoreAsSmallEquiv A₂).map (inv u) ≫ (toCoreAsSmallEquiv A₂).map u = 𝟙 _ :=
        (CategoryTheory.Functor.map_comp (toCoreAsSmallEquiv A₂) (inv u) u).symm.trans <|
          (congrArg (toCoreAsSmallEquiv A₂).map (IsIso.inv_hom_id u)).trans
            (CategoryTheory.Functor.map_id (toCoreAsSmallEquiv A₂) x)
      exact typeCat_hom_congr hm _
    exact (congrArg (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) : _ ⟶ _) hcancel).trans
      ((typeCat_eqToHom_trans _ _ a).trans (typeCat_eqToHom_refl rfl a))
  exact eqToHom hobj_eq

lemma diagReflToHom_base (x : Γ₂.1) (q : (toCoreAsSmallEquiv IdAB₂).obj x) :
    (diagReflToHom x q).base =
      eqToHom (congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x.base) diagRefl₁_disp) ≫
        diagToHom x ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj q).as := rfl

/-- Key naturality theorem: for ANY `toEquiv₂ : Id (Type₀) A B → Equiv₀₀ A B` whose first
projection on `refl A` is the identity function `id_A`, the underlying function of `toEquiv₂ p`
at any `(x, q)` is `(coreHomToIso vA₂_tp vB₂_tp x p).hom` — proved with ZERO `UPath.jElim`
unfolding via `secOfTm_natural` along `diagReflToHom x q`. -/
lemma toEquiv_fst_eq_hom
    (tE_un : uHomSeq[1].ext IdAB₂ ⟶ DiscreteU.Tm)
    (htE_un : tE_un ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)
    (hRefl : ∀ (x₁ : Γ₁.1) (a : (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base),
      (unpackEquiv (diagRefl₁.obj x₁).base
        (secOfTm tE_un htE_un (diagRefl₁.obj x₁))).f a =
      (eqToHom (show (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base =
          (toCoreAsSmallEquiv B₂).obj (diagRefl₁.obj x₁).base by
        have hb : (diagRefl₁.obj x₁).base = diag₁.obj x₁ :=
          congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x₁) diagRefl₁_disp
        exact (congrArg (toCoreAsSmallEquiv A₂).obj hb).trans <|
          (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_A₂) x₁).trans <|
            (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x₁).symm.trans
              (congrArg (toCoreAsSmallEquiv B₂).obj hb.symm)) : _ ⟶ _) a)
    (x : Γ₂.1) (q : (toCoreAsSmallEquiv IdAB₂).obj x) (a : (toCoreAsSmallEquiv A₂).obj x) :
    (unpackEquiv x (secOfTm tE_un htE_un ⟨x, q⟩)).f a =
    (coreHomToIso vA₂_tp vB₂_tp x ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj q).as).hom
      ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) : _ ⟶ _) a) := by
  let u' := diagReflToHom x q
  have hnat_sec : (toCoreAsSmallEquiv EquivAB₂).map u'.base (secOfTm tE_un htE_un (diagRefl₁.obj x.base)) =
      secOfTm tE_un htE_un ⟨x, q⟩ :=
    secOfTm_natural tE_un htE_un u'
  have hnat_e := unpackEquiv_natural u'.base (secOfTm tE_un htE_un (diagRefl₁.obj x.base))
    ((toCoreAsSmallEquiv A₂).map (inv u'.base) a)
  have hA_inv : (toCoreAsSmallEquiv A₂).map u'.base ((toCoreAsSmallEquiv A₂).map (inv u'.base) a) = a := by
    have hm : (toCoreAsSmallEquiv A₂).map (inv u'.base) ≫ (toCoreAsSmallEquiv A₂).map u'.base = 𝟙 _ :=
      (CategoryTheory.Functor.map_comp (toCoreAsSmallEquiv A₂) (inv u'.base) u'.base).symm.trans <|
        (congrArg (toCoreAsSmallEquiv A₂).map (IsIso.inv_hom_id u'.base)).trans
          (CategoryTheory.Functor.map_id (toCoreAsSmallEquiv A₂) x)
    exact typeCat_hom_congr hm a
  have hstep0 : (unpackEquiv x (secOfTm tE_un htE_un ⟨x, q⟩)).f a =
      (toCoreAsSmallEquiv B₂).map u'.base
        ((unpackEquiv (diagRefl₁.obj x.base).base (secOfTm tE_un htE_un (diagRefl₁.obj x.base))).f
          ((toCoreAsSmallEquiv A₂).map (inv u'.base) a)) :=
    (congrArg (unpackEquiv x (secOfTm tE_un htE_un ⟨x, q⟩)).f hA_inv.symm).trans <|
      (congrArg (fun e => (unpackEquiv x e).f ((toCoreAsSmallEquiv A₂).map u'.base ((toCoreAsSmallEquiv A₂).map (inv u'.base) a)))
        hnat_sec.symm).trans hnat_e
  refine hstep0.trans ?_
  refine (congrArg ((toCoreAsSmallEquiv B₂).map u'.base) (hRefl x.base _)).trans ?_
  let p := ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj q).as
  have hbase_eq : (diagRefl₁.obj x.base).base = diag₁.obj x.base :=
    congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x.base) diagRefl₁_disp
  have hcomp_B : (toCoreAsSmallEquiv B₂).map u'.base =
      (toCoreAsSmallEquiv B₂).map (eqToHom hbase_eq) ≫ (toCoreAsSmallEquiv B₂).map (diagToHom x p) :=
    (congrArg (toCoreAsSmallEquiv B₂).map (diagReflToHom_base x q)).trans
      (CategoryTheory.Functor.map_comp (toCoreAsSmallEquiv B₂) (eqToHom hbase_eq) (diagToHom x p))
  refine (typeCat_hom_congr hcomp_B _).trans ?_
  refine (B₂_map_diagToHom x p _).trans ?_
  apply congrArg (coreHomToIso vA₂_tp vB₂_tp x p).hom
  have hB_eqToHom : ∀ {y z : Γ₂.1} (hyz : y = z) (v : (toCoreAsSmallEquiv B₂).obj y),
      (toCoreAsSmallEquiv B₂).map (eqToHom hyz) v =
        (eqToHom (congrArg (toCoreAsSmallEquiv B₂).obj hyz) : _ ⟶ _) v := by
    rintro _ _ rfl v; simp
  refine (congrArg _ (hB_eqToHom hbase_eq _)).trans ?_
  refine (typeCat_eqToHom_trans _ _ _).trans ?_
  refine (typeCat_eqToHom_trans _ _ _).trans ?_
  have hA_eqToHom : ∀ (y : Γ₂.1) (hy : y = diag₁.obj x.base) (v : (toCoreAsSmallEquiv A₂).obj y)
      (hB : (toCoreAsSmallEquiv A₂).obj y = (toCoreAsSmallEquiv A₂).obj x),
      (eqToHom hB : _ ⟶ _) v = (toCoreAsSmallEquiv A₂).map (eqToHom hy ≫ diagToHom x p) v := by
    rintro _ rfl v hB
    exact (A₂_map_diagToHom x p v).symm.trans (congrArg (fun m => (toCoreAsSmallEquiv A₂).map m v)
      ((Category.id_comp _).symm.trans (congrArg (· ≫ diagToHom x p) (eqToHom_refl _ rfl).symm)))
  have hA_eq : (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x.base).base = (toCoreAsSmallEquiv A₂).obj x :=
    (congrArg (toCoreAsSmallEquiv A₂).obj hbase_eq).trans
      (congrArg (toCoreAsSmallEquiv A₁).obj (congrArg (fun F : Γ₁.1 ⟶ Γ₁.1 => F.obj x.base) diag₁_disp))
  refine (typeCat_eqToHom_trans hA_eq (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) _).symm.trans ?_
  have hA_u' : (toCoreAsSmallEquiv A₂).map (eqToHom hbase_eq ≫ diagToHom x p)
      ((toCoreAsSmallEquiv A₂).map (inv u'.base) a) =
      (toCoreAsSmallEquiv A₂).map u'.base ((toCoreAsSmallEquiv A₂).map (inv u'.base) a) :=
    typeCat_hom_congr (congrArg (toCoreAsSmallEquiv A₂).map (diagReflToHom_base x q).symm) _
  exact (congrArg (eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) : _ ⟶ _)
    ((hA_eqToHom (diagRefl₁.obj x.base).base hbase_eq _ hA_eq).trans (hA_u'.trans hA_inv)))

/-! ### Strict Round-Trip Identities and `setUv₀₀Witness` -/

/-- Strict round-trip 1: `ua₂ (toEquiv₂ p) = p` on `uHomSeq[1].ext IdAB₂`. -/
lemma ua₂_comp_toEquiv₂
    (tE_un : uHomSeq[1].ext IdAB₂ ⟶ DiscreteU.Tm)
    (htE_un : tE_un ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)
    (hRefl : ∀ (x₁ : Γ₁.1) (a : (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base),
      (unpackEquiv (diagRefl₁.obj x₁).base
        (secOfTm tE_un htE_un (diagRefl₁.obj x₁))).f a =
      (eqToHom (show (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base =
          (toCoreAsSmallEquiv B₂).obj (diagRefl₁.obj x₁).base by
        have hb : (diagRefl₁.obj x₁).base = diag₁.obj x₁ :=
          congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x₁) diagRefl₁_disp
        exact (congrArg (toCoreAsSmallEquiv A₂).obj hb).trans <|
          (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_A₂) x₁).trans <|
            (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x₁).symm.trans
              (congrArg (toCoreAsSmallEquiv B₂).obj hb.symm)) : _ ⟶ _) a) :
    DiscreteU.sec (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) tE_un htE_un ≫
      DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) rfl ≫
      ua₂_body = uHomSeq[1].var IdAB₂ := by
  let σ : uHomSeq[1].ext IdAB₂ ⟶ DiscreteU.ext EquivAB₂ :=
    DiscreteU.sec (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) tE_un htE_un ≫
      DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) rfl
  have hσ_disp : σ ≫ DiscreteU.disp EquivAB₂ = uHomSeq[1].disp IdAB₂ :=
    (Category.assoc ..).trans <|
      (congrArg (DiscreteU.sec _ tE_un htE_un ≫ ·) (substWk_disp DiscreteU ..)).trans <|
        (Category.assoc ..).symm.trans <|
          (congrArg (· ≫ uHomSeq[1].disp IdAB₂) (DiscreteU.sec_disp ..)).trans (Category.id_comp _)
  have hlhs_tp : (σ ≫ ua₂_body) ≫ uHomSeq[1].tp = uHomSeq[1].disp IdAB₂ ≫ IdAB₂ :=
    (Category.assoc ..).trans <|
      (congrArg (σ ≫ ·) ua₂_body_tp).trans <|
        (Category.assoc ..).symm.trans (congrArg (· ≫ IdAB₂) hσ_disp)
  have hσ_obj : ∀ (z : uHomSeq[1].ext IdAB₂),
      σ.obj z = ⟨z.base, Discrete.mk (secOfTm tE_un htE_un z)⟩ := by
    intro z
    have h1 := DiscreteU_sec_obj (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) tE_un htE_un z
    exact (congrArg (DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ _ rfl).obj h1).trans
      (congrArg (fun F : DiscreteU.ext (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) ⟶ DiscreteU.ext EquivAB₂ =>
          F.obj ⟨z, Discrete.mk (secOfTm tE_un htE_un z)⟩)
        (DiscreteU_substWk_eq_pre (uHomSeq[1].disp IdAB₂) EquivAB₂))
  refine (Category.assoc ..).symm.trans ?_
  apply toCoreAsSmallEquiv.injective
  have hlhs_eq : toCoreAsSmallEquiv (σ ≫ ua₂_body) = σ ⋙ ua₂_pgrpd :=
    (toCoreAsSmallEquiv_apply_comp_left σ ua₂_body).trans
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply toCoreAsSmallEquiv ua₂_pgrpd))
  refine hlhs_eq.trans ?_
  have hfib_all : ∀ (z : uHomSeq[1].ext IdAB₂),
      HEq ((σ ⋙ ua₂_pgrpd).obj z).fiber ((toCoreAsSmallEquiv (uHomSeq[1].var IdAB₂)).obj z).fiber := by
    rintro ⟨x, q⟩
    have hobj : ua₂_pgrpd.obj (σ.obj ⟨x, q⟩) = ua₂_pgrpd.obj ⟨x, Discrete.mk (secOfTm tE_un htE_un ⟨x, q⟩)⟩ :=
      congrArg ua₂_pgrpd.obj (hσ_obj ⟨x, q⟩)
    have hfib_eq : (ua₂_pgrpd.obj ⟨x, Discrete.mk (secOfTm tE_un htE_un ⟨x, q⟩)⟩).fiber = q := by
      have hinj : ∀ (a b : (toCoreAsSmallEquiv IdAB₂).obj x),
          ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj a).as =
          ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj b).as → a = b := by
        have aux : ∀ (G : Grpd.{1, 1})
            (hG : G = Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶
              PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x)))
            (a b : G),
            ((eqToHom hG : G ⥤ _).obj a).as = ((eqToHom hG : G ⥤ _).obj b).as → a = b := by
          rintro _ rfl ⟨a⟩ ⟨b⟩ h; cases h; rfl
        exact aux _ (idAB_obj_eq x)
      apply hinj
      have hcast_inv : ∀ (a : Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶
            PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x))),
          (eqToHom (idAB_obj_eq x) : _ ⥤ _).obj ((eqToHom (idAB_obj_eq x).symm : _ ⥤ _).obj a) = a := by
        intro a
        have aux : ∀ (G H : Grpd.{1, 1}) (hG : G = H) (a : H),
            (eqToHom hG : G ⥤ H).obj ((eqToHom hG.symm : H ⥤ G).obj a) = a := by
          rintro _ _ rfl a; rfl
        exact aux _ _ (idAB_obj_eq x) a
      have hstep : ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj
          (ua₂_pgrpd.obj ⟨x, Discrete.mk (secOfTm tE_un htE_un ⟨x, q⟩)⟩).fiber).as =
          isoToCoreHom vA₂_tp vB₂_tp x
            (eqToIso (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm ≪≫
              (unpackEquiv x (secOfTm tE_un htE_un ⟨x, q⟩)).toIso) :=
        congrArg Discrete.as (hcast_inv _)
      refine hstep.trans ?_
      refine Eq.trans (congrArg (isoToCoreHom vA₂_tp vB₂_tp x) ?_)
        (isoToCoreHom_coreHomToIso vA₂_tp vB₂_tp x ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj q).as)
      ext a
      have h1 := toEquiv_fst_eq_hom tE_un htE_un hRefl x q
        ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm : _ ⟶ _) a)
      refine h1.trans ?_
      exact congrArg (coreHomToIso vA₂_tp vB₂_tp x ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj q).as).hom
        ((typeCat_eqToHom_trans _ _ a).trans (typeCat_eqToHom_refl rfl a))
    have hvar_fib : ((toCoreAsSmallEquiv (uHomSeq[1].var IdAB₂)).obj ⟨x, q⟩).fiber = q := rfl
    have aux : ∀ {a b : PGrpd.{1, 1}}, a = b → HEq a.fiber b.fiber := by rintro _ _ rfl; rfl
    exact (aux hobj).trans (heq_of_eq (hfib_eq.trans hvar_fib.symm))
  apply PGrpd.Functor.hext
  · have h1 : (σ ⋙ ua₂_pgrpd) ⋙ PGrpd.forgetToGrpd = toCoreAsSmallEquiv ((σ ≫ ua₂_body) ≫ uHomSeq[1].tp) := by
      rw [← hlhs_eq]; rfl
    have h2 : toCoreAsSmallEquiv (uHomSeq[1].var IdAB₂) ⋙ PGrpd.forgetToGrpd =
        toCoreAsSmallEquiv (uHomSeq[1].var IdAB₂ ≫ uHomSeq[1].tp) := rfl
    exact h1.trans ((congrArg toCoreAsSmallEquiv (hlhs_tp.trans (uHomSeq[1].var_tp IdAB₂).symm)).trans h2.symm)
  · exact hfib_all
  · intro z₁ z₂ u
    have hsub : ∀ {G₁ G₂ : Grpd.{1, 1}} (hG : G₁ = G₂) {a₁ b₁ : G₁} {a₂ b₂ : G₂}
        (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) (hS : Subsingleton (a₂ ⟶ b₂))
        (m₁ : a₁ ⟶ b₁) (m₂ : a₂ ⟶ b₂), HEq m₁ m₂ := by
      rintro _ _ rfl _ _ _ _ ha hb hS m₁ m₂
      cases eq_of_heq ha; cases eq_of_heq hb; exact heq_of_eq (@Subsingleton.elim _ hS m₁ m₂)
    have hmap_base : ((σ ⋙ ua₂_pgrpd).map u).base =
        eqToHom (congrArg (toCoreAsSmallEquiv IdAB₂).obj (congrArg (fun p : DiscreteU.ext EquivAB₂ => p.base) (hσ_obj z₁))) ≫
          ((toCoreAsSmallEquiv (uHomSeq[1].var IdAB₂)).map u).base ≫
          eqToHom (congrArg (toCoreAsSmallEquiv IdAB₂).obj (congrArg (fun p : DiscreteU.ext EquivAB₂ => p.base) (hσ_obj z₂))).symm := by
      have heqF : toCoreAsSmallEquiv (σ ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂) =
          toCoreAsSmallEquiv (uHomSeq[1].disp IdAB₂ ≫ IdAB₂) :=
        congrArg toCoreAsSmallEquiv ((Category.assoc ..).symm.trans (congrArg (· ≫ IdAB₂) hσ_disp))
      exact CategoryTheory.Functor.congr_hom heqF u
    have hgen_map : ∀ {G₁ G₂ H₁ H₂ : Grpd.{1, 1}} (hG : G₁ = G₂) (hH : H₁ = H₂)
        (F₁ : G₁ ⥤ H₁) (F₂ : G₂ ⥤ H₂) (hF : F₁ = eqToHom hG ≫ F₂ ≫ eqToHom hH.symm)
        (a₁ : G₁) (a₂ : G₂) (ha : HEq a₁ a₂),
        HEq (F₁.obj a₁) (F₂.obj a₂) := by
      rintro _ _ _ _ rfl rfl F₁ F₂ hF a₁ _ ha
      cases eq_of_heq ha
      subst hF; simp
    exact hsub
      (congrArg (toCoreAsSmallEquiv IdAB₂).obj (congrArg (fun p : DiscreteU.ext EquivAB₂ => p.base) (hσ_obj z₂)))
      (hgen_map
        (congrArg (toCoreAsSmallEquiv IdAB₂).obj (congrArg (fun p : DiscreteU.ext EquivAB₂ => p.base) (hσ_obj z₁)))
        (congrArg (toCoreAsSmallEquiv IdAB₂).obj (congrArg (fun p : DiscreteU.ext EquivAB₂ => p.base) (hσ_obj z₂)))
        _ _ hmap_base _ _ (hfib_all z₁))
      (hfib_all z₂)
      (idAB_hom_subsingleton z₂.base _ _) _ _

/-- Strict round-trip 2: `toEquiv₂ (ua₂ e) = e` on `DiscreteU.ext EquivAB₂`. -/
lemma toEquiv₂_comp_ua₂
    (tE_un : uHomSeq[1].ext IdAB₂ ⟶ DiscreteU.Tm)
    (htE_un : tE_un ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)
    (hRefl : ∀ (x₁ : Γ₁.1) (a : (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base),
      (unpackEquiv (diagRefl₁.obj x₁).base
        (secOfTm tE_un htE_un (diagRefl₁.obj x₁))).f a =
      (eqToHom (show (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base =
          (toCoreAsSmallEquiv B₂).obj (diagRefl₁.obj x₁).base by
        have hb : (diagRefl₁.obj x₁).base = diag₁.obj x₁ :=
          congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x₁) diagRefl₁_disp
        exact (congrArg (toCoreAsSmallEquiv A₂).obj hb).trans <|
          (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_A₂) x₁).trans <|
            (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x₁).symm.trans
              (congrArg (toCoreAsSmallEquiv B₂).obj hb.symm)) : _ ⟶ _) a) :
    uHomSeq[1].sec (DiscreteU.disp EquivAB₂ ≫ IdAB₂) ua₂_body ua₂_body_tp ≫
      uHomSeq[1].substWk (DiscreteU.disp EquivAB₂) IdAB₂ (DiscreteU.disp EquivAB₂ ≫ IdAB₂) rfl ≫
      tE_un = DiscreteU.var EquivAB₂ := by
  let σ : DiscreteU.ext EquivAB₂ ⟶ uHomSeq[1].ext IdAB₂ :=
    uHomSeq[1].sec (DiscreteU.disp EquivAB₂ ≫ IdAB₂) ua₂_body ua₂_body_tp ≫
      uHomSeq[1].substWk (DiscreteU.disp EquivAB₂) IdAB₂ (DiscreteU.disp EquivAB₂ ≫ IdAB₂) rfl
  have hσ_disp : σ ≫ uHomSeq[1].disp IdAB₂ = DiscreteU.disp EquivAB₂ :=
    (Category.assoc ..).trans <|
      (congrArg (uHomSeq[1].sec _ ua₂_body ua₂_body_tp ≫ ·) (substWk_disp uHomSeq[1] ..)).trans <|
        (Category.assoc ..).symm.trans <|
          (congrArg (· ≫ DiscreteU.disp EquivAB₂) (uHomSeq[1].sec_disp ..)).trans (Category.id_comp _)
  have hσ_var : σ ≫ uHomSeq[1].var IdAB₂ = ua₂_body :=
    (Category.assoc ..).trans <|
      (congrArg (uHomSeq[1].sec _ ua₂_body ua₂_body_tp ≫ ·) (substWk_var uHomSeq[1] ..)).trans
        (uHomSeq[1].sec_var ..)
  have hlhs_tp : (σ ≫ tE_un) ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂ ≫ EquivAB₂ :=
    (Category.assoc ..).trans <|
      (congrArg (σ ≫ ·) htE_un).trans <|
        (Category.assoc ..).symm.trans (congrArg (· ≫ EquivAB₂) hσ_disp)
  refine (Category.assoc ..).symm.trans ?_
  rw [← tmOfSec_secOfTm (σ ≫ tE_un) hlhs_tp, ← tmOfSec_secOfTm (DiscreteU.var EquivAB₂) (DiscreteU.var_tp EquivAB₂)]
  apply tmOfSec_eq_of_sec_eq
  rintro ⟨x, ⟨e⟩⟩
  refine Eq.trans ?_ (secOfTm_var EquivAB₂ x e).symm
  apply unpackEquiv_injective x
  -- Identify `σ.obj ⟨x, Discrete.mk e⟩ = ⟨x, (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber⟩`
  have hσ_obj : σ.obj ⟨x, Discrete.mk e⟩ = ⟨x, (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber⟩ := by
    have hbase : (σ.obj ⟨x, Discrete.mk e⟩).base = x :=
      congrArg (fun F : DiscreteU.ext EquivAB₂ ⟶ Γ₂.1 => F.obj ⟨x, Discrete.mk e⟩) hσ_disp
    have hfib : HEq (σ.obj ⟨x, Discrete.mk e⟩).fiber (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber := by
      have h1 : HEq (σ.obj ⟨x, Discrete.mk e⟩).fiber ((toCoreAsSmallEquiv ua₂_body).obj ⟨x, Discrete.mk e⟩).fiber := by
        have aux : ∀ (s : DiscreteU.ext EquivAB₂ ⟶ U.{1, 4}.Tm), s = σ ≫ U.{1, 4}.var IdAB₂ →
            HEq (σ.obj ⟨x, Discrete.mk e⟩).fiber ((toCoreAsSmallEquiv s).obj ⟨x, Discrete.mk e⟩).fiber := by
          rintro _ rfl; rfl
        exact aux ua₂_body hσ_var.symm
      have h2 : toCoreAsSmallEquiv ua₂_body = ua₂_pgrpd :=
        Equiv.apply_symm_apply toCoreAsSmallEquiv ua₂_pgrpd
      have h3 : HEq ((toCoreAsSmallEquiv ua₂_body).obj ⟨x, Discrete.mk e⟩).fiber
          (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber := by
        have aux : ∀ (G : DiscreteU.ext EquivAB₂ ⥤ PGrpd.{1, 1}), G = ua₂_pgrpd →
            HEq (G.obj ⟨x, Discrete.mk e⟩).fiber (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber := by
          rintro _ rfl; rfl
        exact aux _ h2
      exact h1.trans h3
    have hpair : ∀ (p q : uHomSeq[1].ext IdAB₂), p.base = q.base → HEq p.fiber q.fiber → p = q := by
      rintro ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ rfl hf; cases eq_of_heq hf; rfl
    exact hpair _ _ hbase hfib
  have hsec_gen : ∀ (τ : DiscreteU.ext EquivAB₂ ⟶ uHomSeq[1].ext IdAB₂)
      (hτ_ty : τ ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ = DiscreteU.disp EquivAB₂ ≫ EquivAB₂)
      (hτ_tp : (τ ≫ tE_un) ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂ ≫ EquivAB₂)
      (hτ_obj : τ.obj ⟨x, Discrete.mk e⟩ = ⟨x, (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber⟩),
      secOfTm (τ ≫ tE_un) hτ_tp ⟨x, Discrete.mk e⟩ =
        secOfTm tE_un htE_un ⟨x, (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber⟩ := by
    intro τ hτ_ty hτ_tp hτ_obj
    have hsc := secOfTm_comp τ tE_un htE_un ⟨x, Discrete.mk e⟩
    have hcast := secOfTm_cast_eqToHom hτ_ty
      (τ ≫ tE_un) ((Category.assoc ..).trans (congrArg (τ ≫ ·) htE_un)) hτ_tp ⟨x, Discrete.mk e⟩
    refine hcast.symm.trans ?_
    have hrew : ∀ (z : uHomSeq[1].ext IdAB₂) (hz : z = ⟨x, (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber⟩)
        (he : (toCoreAsSmallEquiv (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)).obj z =
          (toCoreAsSmallEquiv (DiscreteU.disp EquivAB₂ ≫ EquivAB₂)).obj ⟨x, Discrete.mk e⟩),
        (eqToHom he : _ ⟶ _) (secOfTm tE_un htE_un z) =
          secOfTm tE_un htE_un ⟨x, (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber⟩ := by
      rintro _ rfl he; exact typeCat_eqToHom_refl he _
    have h1 := congrArg (eqToHom (congrArg (fun F : DiscreteU.ext EquivAB₂ ⟶ DiscreteU.Ty =>
        (toCoreAsSmallEquiv F).obj ⟨x, Discrete.mk e⟩) hτ_ty) :
        (toCoreAsSmallEquiv (τ ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)).obj ⟨x, Discrete.mk e⟩ ⟶
        (toCoreAsSmallEquiv (DiscreteU.disp EquivAB₂ ≫ EquivAB₂)).obj ⟨x, Discrete.mk e⟩) hsc
    exact h1.trans (hrew (τ.obj ⟨x, Discrete.mk e⟩) hτ_obj _)
  have hsec_eq := hsec_gen σ ((Category.assoc ..).symm.trans (congrArg (· ≫ EquivAB₂) hσ_disp)) hlhs_tp hσ_obj
  refine (congrArg (fun e' => (unpackEquiv x e').f) hsec_eq).trans ?_
  funext a
  refine (toEquiv_fst_eq_hom tE_un htE_un hRefl x (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber a).trans ?_
  have hcast_inv : ∀ (q : Grpd.of (Discrete (PGrpd.objFiber' (wkU_forget_eq vA₂_tp) x ⟶
        PGrpd.objFiber' (wkU_forget_eq vB₂_tp) x))),
      (eqToHom (idAB_obj_eq x) : _ ⥤ _).obj ((eqToHom (idAB_obj_eq x).symm : _ ⥤ _).obj q) = q := by
    intro q
    have aux : ∀ (G H : Grpd.{1, 1}) (hG : G = H) (q : H),
        (eqToHom hG : G ⥤ H).obj ((eqToHom hG.symm : H ⥤ G).obj q) = q := by
      rintro _ _ rfl q; rfl
    exact aux _ _ (idAB_obj_eq x) q
  let iso_e : elObj vA₂ vA₂_tp x ≅ elObj vB₂ vB₂_tp x :=
    eqToIso (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm ≪≫
      (unpackEquiv x e).toIso
  have hp_eq : ((eqToHom (idAB_obj_eq x) : _ ⥤ _).obj (ua₂_pgrpd.obj ⟨x, Discrete.mk e⟩).fiber).as =
      isoToCoreHom vA₂_tp vB₂_tp x iso_e :=
    congrArg Discrete.as (hcast_inv _)
  refine (congrArg (fun p => (coreHomToIso vA₂_tp vB₂_tp x p).hom
      ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) : _ ⟶ _) a)) hp_eq).trans ?_
  refine (congrArg (fun iso : elObj vA₂ vA₂_tp x ≅ elObj vB₂ vB₂_tp x => iso.hom
      ((eqToHom (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el) : _ ⟶ _) a))
      (coreHomToIso_isoToCoreHom vA₂_tp vB₂_tp x iso_e)).trans ?_
  exact congrArg (unpackEquiv x e).f
    ((typeCat_eqToHom_trans (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el)
        (congrArg (fun F => (toCoreAsSmallEquiv F).obj x) A₂_eq_el).symm a).trans
      (typeCat_eqToHom_refl rfl a))

/-! ### `isSetTy`, `setUv₀₀T₀`, and `setUv₀₀Witness` -/

/-- Semantic type `isSet₀ A = ∀ (a b : A) (p q : Id a b), Id p q` in `DiscreteU`. -/
def isSetIdab {Δ : Ctx.{4}} (A : Δ ⟶ uHomSeq[0].Ty) :
    DiscreteU.ext (DiscreteU.disp A ≫ A) ⟶ uHomSeq[0].Ty :=
  let da := DiscreteU.disp A
  let Aa : DiscreteU.ext A ⟶ uHomSeq[0].Ty := da ≫ A
  let db := DiscreteU.disp Aa
  let Ab : DiscreteU.ext Aa ⟶ uHomSeq[0].Ty := db ≫ Aa
  let a_b : DiscreteU.ext Aa ⟶ DiscreteU.Tm := db ≫ DiscreteU.var A
  let b_b : DiscreteU.ext Aa ⟶ DiscreteU.Tm := DiscreteU.var Aa
  let a_b_tp : a_b ≫ DiscreteU.tp = Ab := (Category.assoc ..).trans (congrArg (db ≫ ·) (DiscreteU.var_tp A))
  let b_b_tp : b_b ≫ DiscreteU.tp = Ab := DiscreteU.var_tp Aa
  discreteId a_b b_b a_b_tp b_b_tp

def isSetIdpq {Δ : Ctx.{4}} (A : Δ ⟶ uHomSeq[0].Ty) :
    DiscreteU.ext (DiscreteU.disp (isSetIdab A) ≫ isSetIdab A) ⟶ uHomSeq[0].Ty :=
  let Idab := isSetIdab A
  let dp := DiscreteU.disp Idab
  let Idab_p : DiscreteU.ext Idab ⟶ uHomSeq[0].Ty := dp ≫ Idab
  let dq := DiscreteU.disp Idab_p
  let Idab_q : DiscreteU.ext Idab_p ⟶ uHomSeq[0].Ty := dq ≫ Idab_p
  let p_q : DiscreteU.ext Idab_p ⟶ DiscreteU.Tm := dq ≫ DiscreteU.var Idab
  let q_q : DiscreteU.ext Idab_p ⟶ DiscreteU.Tm := DiscreteU.var Idab_p
  let p_q_tp : p_q ≫ DiscreteU.tp = Idab_q := (Category.assoc ..).trans (congrArg (dq ≫ ·) (DiscreteU.var_tp Idab))
  let q_q_tp : q_q ≫ DiscreteU.tp = Idab_q := DiscreteU.var_tp Idab_p
  discreteId p_q q_q p_q_tp q_q_tp

def isSetTy {Δ : Ctx.{4}} (A : Δ ⟶ uHomSeq[0].Ty) : Δ ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi (A := A) <|
    discreteMonomorphicPi.Pi (A := DiscreteU.disp A ≫ A) <|
      discreteMonomorphicPi.Pi (A := isSetIdab A) <|
        discreteMonomorphicPi.Pi (A := DiscreteU.disp (isSetIdab A) ≫ isSetIdab A)
          (isSetIdpq A)

abbrev isSetA₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := isSetTy A₂
abbrev Γ₃ : uHomSeq.CObj := Γ₂.snoc (by decide) isSetA₂
abbrev isSetB₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := DiscreteU.disp isSetA₂ ≫ isSetTy B₂
abbrev Γ₄ : uHomSeq.CObj := Γ₃.snoc (by decide) isSetB₃

/-- Context `Γ₂ . (g : EquivAB₂ → IdAB₂) . (h : EquivAB₂ → IdAB₂)` for `isEquiv₁₀ toEquiv₂`. -/
abbrev Γ₂g : uHomSeq.CObj := Γ₂.snoc (by decide) UaTy₂
abbrev UaTy₂g : Γ₂g.1 ⟶ uHomSeq[1].Ty := uHomSeq[1].disp UaTy₂ ≫ UaTy₂
abbrev Γ₂gh : uHomSeq.CObj := Γ₂g.snoc (by decide) UaTy₂g
abbrev σ_gh : Γ₂gh.1 ⟶ Γ₂.1 := uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].disp UaTy₂
abbrev IdAB₂gh : Γ₂gh.1 ⟶ uHomSeq[1].Ty := σ_gh ≫ IdAB₂
abbrev EquivAB₂gh : Γ₂gh.1 ⟶ uHomSeq[0].Ty := σ_gh ≫ EquivAB₂
abbrev Γ₂ghP : uHomSeq.CObj := Γ₂gh.snoc (by decide) IdAB₂gh
abbrev Γ₂ghE : uHomSeq.CObj := Γ₂gh.snoc (by decide) EquivAB₂gh

lemma app_const_tp_gen {U V : Model.UnstructuredUniverse Ctx.{4}} {Δ Γ : Ctx.{4}}
    (σ : Δ ⟶ Γ) {A : Γ ⟶ U.Ty} {σA : Δ ⟶ U.Ty} (eq : σ ≫ A = σA)
    {B : Γ ⟶ V.Ty} (a : Δ ⟶ U.Tm) (ha : a ≫ U.tp = σA) :
    U.sec σA a ha ≫ U.substWk σ A σA eq ≫ U.disp A ≫ B = σ ≫ B := by
  subst eq
  rw [← Category.assoc (U.substWk ..), substWk_disp, Category.assoc,
      ← Category.assoc (U.sec ..), U.sec_disp, Category.id_comp]

section WithToEquiv

variable (toEquiv₂ : Γ₂.1 ⟶ uHomSeq[1].Tm) (htE : toEquiv₂ ≫ uHomSeq[1].tp = ToEquivTy₂)

/-- `toEquiv₂ p` in `Γ₂ghP`. -/
def tE_p_ghP : Γ₂ghP.1 ⟶ DiscreteU.Tm :=
  (uHomSeq.polyPi 1 0 (by decide) (by decide)).app
    (uHomSeq[1].substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) IdAB₂ (uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh)
      (Category.assoc ..) ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)
    ((uHomSeq[1].disp IdAB₂gh ≫ σ_gh) ≫ toEquiv₂)
    ((Category.assoc ..).trans <|
      (congrArg ((uHomSeq[1].disp IdAB₂gh ≫ σ_gh) ≫ ·) htE).trans
        ((uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi_comp
          (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) IdAB₂ (Category.assoc ..) (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)).symm)
    (uHomSeq[1].var IdAB₂gh) (uHomSeq[1].var_tp IdAB₂gh)

lemma tE_p_ghP_tp : tE_p_ghP toEquiv₂ htE ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh :=
  ((uHomSeq.polyPi 1 0 (by decide) (by decide)).app_tp ..).trans <|
    (app_const_tp_gen (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) (Category.assoc ..) _ _).trans (Category.assoc ..)

/-- `g (toEquiv₂ p)` in `Γ₂ghP`. -/
def g_tE_p_ghP : Γ₂ghP.1 ⟶ uHomSeq[1].Tm :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).app
    (DiscreteU.substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂ (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh)
      (Category.assoc ..) ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂)
    (uHomSeq[1].disp IdAB₂gh ≫ uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].var UaTy₂)
    (by
      refine (Category.assoc ..).trans <|
        (congrArg (uHomSeq[1].disp IdAB₂gh ≫ ·)
          ((Category.assoc ..).trans (congrArg (uHomSeq[1].disp UaTy₂g ≫ ·) (uHomSeq[1].var_tp UaTy₂)))).trans ?_
      refine ((Category.assoc (uHomSeq[1].disp IdAB₂gh) (uHomSeq[1].disp UaTy₂g) _).symm.trans ?_).trans
        ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp
          (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂ (Category.assoc ..) (DiscreteU.disp EquivAB₂ ≫ IdAB₂)).symm
      exact (Category.assoc (uHomSeq[1].disp IdAB₂gh) (uHomSeq[1].disp UaTy₂g) _).trans
        (congrArg (uHomSeq[1].disp IdAB₂gh ≫ ·)
          (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) UaTy₂).symm))
    (tE_p_ghP toEquiv₂ htE) (tE_p_ghP_tp toEquiv₂ htE)

lemma g_tE_p_ghP_tp : g_tE_p_ghP toEquiv₂ htE ≫ uHomSeq[1].tp = uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh :=
  ((uHomSeq.polyPi 0 1 (by decide) (by decide)).app_tp ..).trans <|
    (app_const_tp_gen (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) (Category.assoc ..) _ _).trans (Category.assoc ..)

/-- `isSection₁₀ toEquiv₂ g` in `Γ₂gh`. -/
def S1_uv : Γ₂gh.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := IdAB₂gh)
    ((uHomSeq.idIntro 1 (by decide)).Id (g_tE_p_ghP toEquiv₂ htE) (uHomSeq[1].var IdAB₂gh)
      (g_tE_p_ghP_tp toEquiv₂ htE) (uHomSeq[1].var_tp IdAB₂gh))

/-- `h e` in `Γ₂ghE`. -/
def h_e_ghE : Γ₂ghE.1 ⟶ uHomSeq[1].Tm :=
  (uHomSeq.polyPi 0 1 (by decide) (by decide)).app
    (DiscreteU.substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂ (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh)
      (Category.assoc ..) ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂)
    (DiscreteU.disp EquivAB₂gh ≫ uHomSeq[1].var UaTy₂g)
    (by
      refine (Category.assoc ..).trans <|
        (congrArg (DiscreteU.disp EquivAB₂gh ≫ ·) (uHomSeq[1].var_tp UaTy₂g)).trans ?_
      exact (Category.assoc (DiscreteU.disp EquivAB₂gh) (uHomSeq[1].disp UaTy₂g) _).symm.trans <|
        (congrArg (· ≫ UaTy₂) (Category.assoc (DiscreteU.disp EquivAB₂gh) (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂))).trans <|
          ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp
            (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂ (Category.assoc ..) (DiscreteU.disp EquivAB₂ ≫ IdAB₂)).symm)
    (DiscreteU.var EquivAB₂gh) (DiscreteU.var_tp EquivAB₂gh)

lemma h_e_ghE_tp : h_e_ghE ≫ uHomSeq[1].tp = DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh :=
  ((uHomSeq.polyPi 0 1 (by decide) (by decide)).app_tp ..).trans <|
    (app_const_tp_gen (DiscreteU.disp EquivAB₂gh ≫ σ_gh) (Category.assoc ..) _ _).trans (Category.assoc ..)

/-- `toEquiv₂ (h e)` in `Γ₂ghE`. -/
def tE_h_e_ghE : Γ₂ghE.1 ⟶ DiscreteU.Tm :=
  (uHomSeq.polyPi 1 0 (by decide) (by decide)).app
    (uHomSeq[1].substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) IdAB₂ (DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh)
      (Category.assoc ..) ≫ uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)
    ((DiscreteU.disp EquivAB₂gh ≫ σ_gh) ≫ toEquiv₂)
    ((Category.assoc ..).trans <|
      (congrArg ((DiscreteU.disp EquivAB₂gh ≫ σ_gh) ≫ ·) htE).trans
        ((uHomSeq.polyPi 1 0 (by decide) (by decide)).Pi_comp
          (DiscreteU.disp EquivAB₂gh ≫ σ_gh) IdAB₂ (Category.assoc ..) (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂)).symm)
    h_e_ghE h_e_ghE_tp

lemma tE_h_e_ghE_tp : tE_h_e_ghE toEquiv₂ htE ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh :=
  ((uHomSeq.polyPi 1 0 (by decide) (by decide)).app_tp ..).trans <|
    (app_const_tp_gen (DiscreteU.disp EquivAB₂gh ≫ σ_gh) (Category.assoc ..) _ _).trans (Category.assoc ..)

/-- `isSection₀₁ h toEquiv₂` in `Γ₂gh`. -/
def S2_uv : Γ₂gh.1 ⟶ uHomSeq[0].Ty :=
  discreteMonomorphicPi.Pi (A := EquivAB₂gh)
    (discreteId (tE_h_e_ghE toEquiv₂ htE) (DiscreteU.var EquivAB₂gh)
      (tE_h_e_ghE_tp toEquiv₂ htE) (DiscreteU.var_tp EquivAB₂gh))

def IsEquivInner_gh : Γ₂gh.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polySig 1 0 (by decide) (by decide)).Sig (A := S1_uv toEquiv₂ htE)
    (uHomSeq[1].disp (S1_uv toEquiv₂ htE) ≫ S2_uv toEquiv₂ htE)

def IsEquivMid_g : Γ₂g.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polySig 1 1 (by decide) (by decide)).Sig (A := UaTy₂g) (IsEquivInner_gh toEquiv₂ htE)

def IsEquiv₁₀_₂ : Γ₂.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polySig 1 1 (by decide) (by decide)).Sig (A := UaTy₂) (IsEquivMid_g toEquiv₂ htE)

/-- Closed semantic type of `HoTT0.setUv₀₀` in `SetModel.uHomSeq`. -/
def setUv₀₀T₀ : Γ₀.1 ⟶ uHomSeq[1].Ty :=
  let t4 : Γ₄.1 ⟶ uHomSeq[1].Ty := DiscreteU.disp isSetB₃ ≫ DiscreteU.disp isSetA₂ ≫ IsEquiv₁₀_₂ toEquiv₂ htE
  let t3 : Γ₃.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi (A := isSetB₃) t4
  let t2 : Γ₂.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi (A := isSetA₂) t3
  let t1 : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := U₁) t2
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := U₀) t1

/-- Substitution `Γ₂ ⟶ Γ₂gh` instantiating `g := ua₂, h := ua₂`. -/
def s1_ua : Γ₂.1 ⟶ Γ₂g.1 := uHomSeq[1].sec UaTy₂ ua₂ ua₂_tp

lemma hs1_ua : ua₂ ≫ uHomSeq[1].tp = s1_ua ≫ UaTy₂g :=
  ua₂_tp.trans <|
    (Category.id_comp UaTy₂).symm.trans <|
      (congrArg (· ≫ UaTy₂) (uHomSeq[1].sec_disp UaTy₂ ua₂ ua₂_tp).symm).trans (Category.assoc ..)

def s2_ua : Γ₂.1 ⟶ uHomSeq[1].ext (s1_ua ≫ UaTy₂g) :=
  uHomSeq[1].sec (s1_ua ≫ UaTy₂g) ua₂ hs1_ua

def σ2_ua : Γ₂.1 ⟶ Γ₂gh.1 :=
  s2_ua ≫ uHomSeq[1].substWk s1_ua UaTy₂g (s1_ua ≫ UaTy₂g) rfl

lemma hσ2_ua : σ2_ua ≫ σ_gh = 𝟙 Γ₂.1 :=
  (Category.assoc ..).trans <|
    (congrArg (s2_ua ≫ ·) (substWk_disp_assoc uHomSeq[1] s1_ua UaTy₂g (s1_ua ≫ UaTy₂g) rfl (uHomSeq[1].disp UaTy₂))).trans <|
      (Category.assoc ..).symm.trans <|
        (congrArg (· ≫ s1_ua ≫ uHomSeq[1].disp UaTy₂) (uHomSeq[1].sec_disp ..)).trans <|
          (Category.id_comp _).trans (uHomSeq[1].sec_disp ..)

lemma hσ2_Id : σ2_ua ≫ IdAB₂gh = IdAB₂ :=
  (Category.assoc ..).symm.trans ((congrArg (· ≫ IdAB₂) hσ2_ua).trans (Category.id_comp IdAB₂))

lemma hσ2_Equiv : σ2_ua ≫ EquivAB₂gh = EquivAB₂ :=
  (Category.assoc ..).symm.trans ((congrArg (· ≫ EquivAB₂) hσ2_ua).trans (Category.id_comp EquivAB₂))

lemma hσ2_g : σ2_ua ≫ uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].var UaTy₂ = ua₂ :=
  (Category.assoc ..).trans <|
    (congrArg (s2_ua ≫ ·) (substWk_disp_assoc uHomSeq[1] s1_ua UaTy₂g (s1_ua ≫ UaTy₂g) rfl (uHomSeq[1].var UaTy₂))).trans <|
      (Category.assoc ..).symm.trans <|
        (congrArg (· ≫ s1_ua ≫ uHomSeq[1].var UaTy₂) (uHomSeq[1].sec_disp ..)).trans <|
          (Category.id_comp _).trans (uHomSeq[1].sec_var ..)

lemma hσ2_h : σ2_ua ≫ uHomSeq[1].var UaTy₂g = ua₂ :=
  (Category.assoc ..).trans <|
    (congrArg (s2_ua ≫ ·) (substWk_var uHomSeq[1] s1_ua UaTy₂g (s1_ua ≫ UaTy₂g) rfl)).trans
      (uHomSeq[1].sec_var ..)

lemma id1_congr_all {Δ : Ctx.{4}} {A A' : Δ ⟶ uHomSeq[1].Ty} (hA : A = A')
    {a₀ a₁ a₁' : Δ ⟶ uHomSeq[1].Tm}
    (ha₀ : a₀ ≫ uHomSeq[1].tp = A) (ha₁ : a₁ ≫ uHomSeq[1].tp = A)
    (ha₀' : a₀ ≫ uHomSeq[1].tp = A') (ha₁' : a₁' ≫ uHomSeq[1].tp = A') (h : a₁ = a₁') :
    (uHomSeq.idIntro 1 (by decide)).Id a₀ a₁ ha₀ ha₁ =
      (uHomSeq.idIntro 1 (by decide)).Id a₀ a₁' ha₀' ha₁' := by
  subst hA; subst h; rfl

/-- The `refl`-action hypothesis on `toEquiv₂`: on `(A, A, refl A)`, the underlying function
of `toEquiv₂` is the identity. -/
abbrev SetUvReflHyp : Prop :=
  ∀ (x₁ : Γ₁.1) (a : (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base),
    (unpackEquiv (diagRefl₁.obj x₁).base
      (secOfTm ((uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
          (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE)
        ((uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..)
        (diagRefl₁.obj x₁))).f a =
    (eqToHom (show (toCoreAsSmallEquiv A₂).obj (diagRefl₁.obj x₁).base =
        (toCoreAsSmallEquiv B₂).obj (diagRefl₁.obj x₁).base by
      have hb : (diagRefl₁.obj x₁).base = diag₁.obj x₁ :=
        congrArg (fun F : Γ₁.1 ⟶ Γ₂.1 => F.obj x₁) diagRefl₁_disp
      exact (congrArg (toCoreAsSmallEquiv A₂).obj hb).trans <|
        (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_A₂) x₁).trans <|
          (CategoryTheory.Functor.congr_obj (congrArg toCoreAsSmallEquiv diag₁_B₂) x₁).symm.trans
            (congrArg (toCoreAsSmallEquiv B₂).obj hb.symm)) : _ ⟶ _) a

lemma swP_tE :
    uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id ≫ tE_p_ghP toEquiv₂ htE =
      (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
        (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE := by
  let swP := uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id
  let tE_un := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
    (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE
  have hdisp : swP ≫ uHomSeq[1].disp IdAB₂gh ≫ σ_gh = uHomSeq[1].disp IdAB₂ :=
    (Category.assoc ..).symm.trans <|
      (congrArg (· ≫ σ_gh) (substWk_disp uHomSeq[1] ..)).trans <|
        (Category.assoc ..).trans ((congrArg (uHomSeq[1].disp IdAB₂ ≫ ·) hσ2_ua).trans (Category.comp_id _))
  have hunLam := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_comp
    (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) (Category.assoc ..) toEquiv₂ htE
  let s := uHomSeq[1].sec (uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh) (uHomSeq[1].var IdAB₂gh) (uHomSeq[1].var_tp IdAB₂gh)
  let sw := uHomSeq[1].substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) IdAB₂ (uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh) (Category.assoc ..)
  have hcomp : swP ≫ s ≫ sw = 𝟙 (uHomSeq[1].ext IdAB₂) := by
    apply (uHomSeq[1].disp_pullback IdAB₂).hom_ext
    · exact (Category.assoc ..).trans <|
        (congrArg (swP ≫ ·) ((Category.assoc ..).trans <|
          (congrArg (s ≫ ·) (substWk_var uHomSeq[1] ..)).trans (uHomSeq[1].sec_var ..))).trans <|
        (substWk_var uHomSeq[1] ..).trans (Category.id_comp _).symm
    · exact (Category.assoc ..).trans <|
        (congrArg (swP ≫ ·) ((Category.assoc ..).trans <|
          (congrArg (s ≫ ·) (substWk_disp uHomSeq[1] ..)).trans <|
            (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (uHomSeq[1].sec_disp ..)).trans (Category.id_comp _)))).trans <|
        hdisp.trans (Category.id_comp _).symm
  exact (congrArg (swP ≫ s ≫ ·) hunLam).trans <|
    (congrArg (swP ≫ ·) (Category.assoc s sw tE_un).symm).trans <|
      (Category.assoc swP (s ≫ sw) tE_un).symm.trans <|
        (congrArg (· ≫ tE_un) hcomp).trans (Category.id_comp tE_un)

private lemma swP_hdisp :
    uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id ≫ uHomSeq[1].disp IdAB₂gh ≫ σ_gh =
      uHomSeq[1].disp IdAB₂ :=
  (Category.assoc ..).symm.trans <|
    (congrArg (· ≫ σ_gh) (substWk_disp uHomSeq[1] ..)).trans <|
      (Category.assoc ..).trans ((congrArg (uHomSeq[1].disp IdAB₂ ≫ ·) hσ2_ua).trans (Category.comp_id _))

private lemma swP_hEq_eq :
    uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id ≫ uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh =
      uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ :=
  (Category.assoc ..).symm.trans <|
    (congrArg (· ≫ EquivAB₂gh) (substWk_disp uHomSeq[1] ..)).trans <|
      (Category.assoc ..).trans (congrArg (uHomSeq[1].disp IdAB₂ ≫ ·) hσ2_Equiv)

private lemma swP_g_B_eq :
    DiscreteU.substWk (uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id)
      (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh) (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) swP_hEq_eq ≫
      DiscreteU.substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂ (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh) (Category.assoc ..) ≫
      DiscreteU.disp EquivAB₂ ≫ IdAB₂ =
      DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) rfl ≫
        DiscreteU.disp EquivAB₂ ≫ IdAB₂ := by
  have hsw_comp : DiscreteU.substWk (uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id)
        (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh) (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) swP_hEq_eq ≫
      DiscreteU.substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂ (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh) (Category.assoc ..) =
      DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) rfl := by
    apply (DiscreteU.disp_pullback EquivAB₂).hom_ext
    · exact (Category.assoc ..).trans <|
        (congrArg (_ ≫ ·) (substWk_var DiscreteU ..)).trans <|
          (substWk_var DiscreteU ..).trans (substWk_var DiscreteU ..).symm
    · exact (Category.assoc ..).trans <|
        (congrArg (_ ≫ ·) (substWk_disp DiscreteU ..)).trans <|
          (Category.assoc ..).symm.trans <|
            (congrArg (· ≫ _) (substWk_disp DiscreteU ..)).trans <|
              (Category.assoc ..).trans <|
                (congrArg (DiscreteU.disp _ ≫ ·) swP_hdisp).trans (substWk_disp DiscreteU ..).symm
  exact (Category.assoc ..).symm.trans (congrArg (· ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂) hsw_comp)

private lemma swP_g_aux (hRefl : SetUvReflHyp toEquiv₂ htE)
    (B : DiscreteU.ext (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) ⟶ uHomSeq[1].Ty)
    (hB : B = DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) rfl ≫
      DiscreteU.disp EquivAB₂ ≫ IdAB₂)
    (f : uHomSeq[1].ext IdAB₂ ⟶ uHomSeq[1].Tm) (hf : f = uHomSeq[1].disp IdAB₂ ≫ ua₂)
    (hftp : f ≫ uHomSeq[1].tp = (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi B)
    (a : uHomSeq[1].ext IdAB₂ ⟶ DiscreteU.Tm)
    (ha : a = (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
      (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE)
    (hatp : a ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) :
    (uHomSeq.polyPi 0 1 (by decide) (by decide)).app B f hftp a hatp = uHomSeq[1].var IdAB₂ := by
  subst hB; subst hf; subst ha
  have h1 := ((uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_comp
    (uHomSeq[1].disp IdAB₂) rfl ua₂ ua₂_tp).trans
    (congrArg (DiscreteU.substWk (uHomSeq[1].disp IdAB₂) EquivAB₂ (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) rfl ≫ ·)
      ua₂_unLam)
  exact (congrArg (DiscreteU.sec (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) _ hatp ≫ ·) h1).trans
    (ua₂_comp_toEquiv₂ _ ((uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..) hRefl)

lemma swP_g (hRefl : SetUvReflHyp toEquiv₂ htE) :
    uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id ≫ g_tE_p_ghP toEquiv₂ htE = uHomSeq[1].var IdAB₂ := by
  let swP := uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id
  have hg_eq : swP ≫ uHomSeq[1].disp IdAB₂gh ≫ uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].var UaTy₂ =
      uHomSeq[1].disp IdAB₂ ≫ ua₂ :=
    (Category.assoc ..).symm.trans <|
      (congrArg (· ≫ uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].var UaTy₂) (substWk_disp uHomSeq[1] ..)).trans <|
        (Category.assoc ..).trans (congrArg (uHomSeq[1].disp IdAB₂ ≫ ·) hσ2_g)
  have hcomp_app := (uHomSeq.polyPi 0 1 (by decide) (by decide)).app_comp swP
    (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) swP_hEq_eq
    (DiscreteU.substWk (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂ (uHomSeq[1].disp IdAB₂gh ≫ EquivAB₂gh)
      (Category.assoc ..) ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂)
    (uHomSeq[1].disp IdAB₂gh ≫ uHomSeq[1].disp UaTy₂g ≫ uHomSeq[1].var UaTy₂)
    (by
      refine (Category.assoc ..).trans <|
        (congrArg (uHomSeq[1].disp IdAB₂gh ≫ ·)
          ((Category.assoc ..).trans (congrArg (uHomSeq[1].disp UaTy₂g ≫ ·) (uHomSeq[1].var_tp UaTy₂)))).trans ?_
      refine ((Category.assoc (uHomSeq[1].disp IdAB₂gh) (uHomSeq[1].disp UaTy₂g) _).symm.trans ?_).trans
        ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp
          (uHomSeq[1].disp IdAB₂gh ≫ σ_gh) EquivAB₂ (Category.assoc ..) (DiscreteU.disp EquivAB₂ ≫ IdAB₂)).symm
      exact (Category.assoc (uHomSeq[1].disp IdAB₂gh) (uHomSeq[1].disp UaTy₂g) _).trans
        (congrArg (uHomSeq[1].disp IdAB₂gh ≫ ·)
          (Category.assoc (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂) UaTy₂).symm))
    (tE_p_ghP toEquiv₂ htE) (tE_p_ghP_tp toEquiv₂ htE)
  exact hcomp_app.symm.trans
    (swP_g_aux toEquiv₂ htE hRefl _ swP_g_B_eq _ hg_eq _ _ (swP_tE toEquiv₂ htE) _)

/-- Section witness for `σ2_ua ≫ S1_uv` (retraction `ua ∘ toEquiv = id`). -/
def setUv_wS1 (hRefl : SetUvReflHyp toEquiv₂ htE) : Γ₂.1 ⟶ uHomSeq[1].Tm :=
  let swP := uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id
  have hId_ty_eq : swP ≫ uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh = uHomSeq[1].disp IdAB₂ ≫ IdAB₂ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ IdAB₂gh) (substWk_disp uHomSeq[1] ..)).trans
      ((Category.assoc ..).trans (congrArg (uHomSeq[1].disp IdAB₂ ≫ ·) hσ2_Id)))
  have hS1_tp_lhs : (swP ≫ g_tE_p_ghP toEquiv₂ htE) ≫ uHomSeq[1].tp = uHomSeq[1].disp IdAB₂ ≫ IdAB₂ :=
    (Category.assoc ..).trans <| (congrArg (swP ≫ ·) (g_tE_p_ghP_tp toEquiv₂ htE)).trans hId_ty_eq
  let wS1_body : uHomSeq[1].ext IdAB₂ ⟶ uHomSeq[1].Tm :=
    (uHomSeq.idIntro 1 (by decide)).refl (uHomSeq[1].var IdAB₂) (uHomSeq[1].var_tp IdAB₂)
  have hwS1_body_tp : wS1_body ≫ uHomSeq[1].tp =
      (uHomSeq.idIntro 1 (by decide)).Id (swP ≫ g_tE_p_ghP toEquiv₂ htE) (uHomSeq[1].var IdAB₂)
        hS1_tp_lhs (uHomSeq[1].var_tp IdAB₂) := by
    have aux : ∀ (t : uHomSeq[1].ext IdAB₂ ⟶ uHomSeq[1].Tm) (ht : t = uHomSeq[1].var IdAB₂)
        (htp : t ≫ uHomSeq[1].tp = uHomSeq[1].disp IdAB₂ ≫ IdAB₂),
        wS1_body ≫ uHomSeq[1].tp =
          (uHomSeq.idIntro 1 (by decide)).Id t (uHomSeq[1].var IdAB₂) htp (uHomSeq[1].var_tp IdAB₂) := by
      rintro _ rfl _; exact (uHomSeq.idIntro 1 (by decide)).refl_tp ..
    exact aux _ (swP_g toEquiv₂ htE hRefl) _
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).lam _ wS1_body hwS1_body_tp

lemma setUv_wS1_tp (hRefl : SetUvReflHyp toEquiv₂ htE) :
    setUv_wS1 toEquiv₂ htE hRefl ≫ uHomSeq[1].tp = σ2_ua ≫ S1_uv toEquiv₂ htE := by
  let swP := uHomSeq[1].substWk σ2_ua IdAB₂gh IdAB₂ hσ2_Id
  have hId_ty_eq : swP ≫ uHomSeq[1].disp IdAB₂gh ≫ IdAB₂gh = uHomSeq[1].disp IdAB₂ ≫ IdAB₂ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ IdAB₂gh) (substWk_disp uHomSeq[1] ..)).trans
      ((Category.assoc ..).trans (congrArg (uHomSeq[1].disp IdAB₂ ≫ ·) hσ2_Id)))
  have hS1_tp_lhs : (swP ≫ g_tE_p_ghP toEquiv₂ htE) ≫ uHomSeq[1].tp = uHomSeq[1].disp IdAB₂ ≫ IdAB₂ :=
    (Category.assoc ..).trans <| (congrArg (swP ≫ ·) (g_tE_p_ghP_tp toEquiv₂ htE)).trans hId_ty_eq
  have hS1_eq : σ2_ua ≫ S1_uv toEquiv₂ htE =
      (uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := IdAB₂)
        ((uHomSeq.idIntro 1 (by decide)).Id (swP ≫ g_tE_p_ghP toEquiv₂ htE) (uHomSeq[1].var IdAB₂)
          hS1_tp_lhs (uHomSeq[1].var_tp IdAB₂)) :=
    ((uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi_comp σ2_ua IdAB₂gh hσ2_Id _).symm.trans <|
      congrArg ((uHomSeq.polyPi 1 1 (by decide) (by decide)).Pi (A := IdAB₂)) <|
        ((uHomSeq.idIntro 1 (by decide)).Id_comp swP _ _ _ _).symm.trans <|
          id1_congr_all hId_ty_eq _ _ hS1_tp_lhs (uHomSeq[1].var_tp IdAB₂)
            (substWk_var uHomSeq[1] σ2_ua IdAB₂gh IdAB₂ hσ2_Id)
  exact ((uHomSeq.polyPi 1 1 (by decide) (by decide)).lam_tp ..).trans hS1_eq.symm

/-- Section witness for `σ2_ua ≫ S2_uv` (section `toEquiv ∘ ua = id`). -/
def setUv_wS2 (hRefl : SetUvReflHyp toEquiv₂ htE) : Γ₂.1 ⟶ DiscreteU.Tm :=
  let tE_un := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam
    (uHomSeq[1].disp IdAB₂ ≫ EquivAB₂) toEquiv₂ htE
  have htE_un : tE_un ≫ DiscreteU.tp = uHomSeq[1].disp IdAB₂ ≫ EquivAB₂ :=
    (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_tp ..
  let swE := DiscreteU.substWk σ2_ua EquivAB₂gh EquivAB₂ hσ2_Equiv
  have hEq_ty_eq : swE ≫ DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh = DiscreteU.disp EquivAB₂ ≫ EquivAB₂ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ EquivAB₂gh) (substWk_disp DiscreteU ..)).trans
      ((Category.assoc ..).trans (congrArg (DiscreteU.disp EquivAB₂ ≫ ·) hσ2_Equiv)))
  have hS2_tp_lhs : (swE ≫ tE_h_e_ghE toEquiv₂ htE) ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂ ≫ EquivAB₂ :=
    (Category.assoc ..).trans <| (congrArg (swE ≫ ·) (tE_h_e_ghE_tp toEquiv₂ htE)).trans hEq_ty_eq
  have hswE_h : swE ≫ h_e_ghE = ua₂_body := by
    have hdisp : swE ≫ DiscreteU.disp EquivAB₂gh ≫ σ_gh = DiscreteU.disp EquivAB₂ :=
      (Category.assoc ..).symm.trans <|
        (congrArg (· ≫ σ_gh) (substWk_disp DiscreteU ..)).trans <|
          (Category.assoc ..).trans ((congrArg (DiscreteU.disp EquivAB₂ ≫ ·) hσ2_ua).trans (Category.comp_id _))
    have hh_eq : swE ≫ DiscreteU.disp EquivAB₂gh ≫ uHomSeq[1].var UaTy₂g =
        DiscreteU.disp EquivAB₂ ≫ ua₂ :=
      (Category.assoc ..).symm.trans <|
        (congrArg (· ≫ uHomSeq[1].var UaTy₂g) (substWk_disp DiscreteU ..)).trans <|
          (Category.assoc ..).trans (congrArg (DiscreteU.disp EquivAB₂ ≫ ·) hσ2_h)
    have hcomp_app := (uHomSeq.polyPi 0 1 (by decide) (by decide)).app_comp swE
      (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) hEq_ty_eq
      (DiscreteU.substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂ (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh)
        (Category.assoc ..) ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂)
      (DiscreteU.disp EquivAB₂gh ≫ uHomSeq[1].var UaTy₂g)
      (by
        refine (Category.assoc ..).trans <|
          (congrArg (DiscreteU.disp EquivAB₂gh ≫ ·) (uHomSeq[1].var_tp UaTy₂g)).trans ?_
        exact (Category.assoc (DiscreteU.disp EquivAB₂gh) (uHomSeq[1].disp UaTy₂g) _).symm.trans <|
          (congrArg (· ≫ UaTy₂) (Category.assoc (DiscreteU.disp EquivAB₂gh) (uHomSeq[1].disp UaTy₂g) (uHomSeq[1].disp UaTy₂))).trans <|
            ((uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp
              (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂ (Category.assoc ..) (DiscreteU.disp EquivAB₂ ≫ IdAB₂)).symm)
      (DiscreteU.var EquivAB₂gh) (DiscreteU.var_tp EquivAB₂gh)
    refine hcomp_app.symm.trans ?_
    have hB_eq : DiscreteU.substWk swE (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh) (DiscreteU.disp EquivAB₂ ≫ EquivAB₂)
        hEq_ty_eq ≫
        DiscreteU.substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂ (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh) (Category.assoc ..) ≫
        DiscreteU.disp EquivAB₂ ≫ IdAB₂ =
        DiscreteU.substWk (DiscreteU.disp EquivAB₂) EquivAB₂ (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) rfl ≫
          DiscreteU.disp EquivAB₂ ≫ IdAB₂ := by
      have hsw_comp : DiscreteU.substWk swE (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh) (DiscreteU.disp EquivAB₂ ≫ EquivAB₂)
            hEq_ty_eq ≫
          DiscreteU.substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) EquivAB₂ (DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh) (Category.assoc ..) =
          DiscreteU.substWk (DiscreteU.disp EquivAB₂) EquivAB₂ (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) rfl := by
        apply (DiscreteU.disp_pullback EquivAB₂).hom_ext
        · exact (Category.assoc ..).trans <|
            (congrArg (_ ≫ ·) (substWk_var DiscreteU ..)).trans <|
              (substWk_var DiscreteU ..).trans (substWk_var DiscreteU ..).symm
        · exact (Category.assoc ..).trans <|
            (congrArg (_ ≫ ·) (substWk_disp DiscreteU ..)).trans <|
              (Category.assoc ..).symm.trans <|
                (congrArg (· ≫ _) (substWk_disp DiscreteU ..)).trans <|
                  (Category.assoc ..).trans <|
                    (congrArg (DiscreteU.disp _ ≫ ·) hdisp).trans (substWk_disp DiscreteU ..).symm
      exact (Category.assoc ..).symm.trans (congrArg (· ≫ DiscreteU.disp EquivAB₂ ≫ IdAB₂) hsw_comp)
    have haux : ∀ (B : DiscreteU.ext (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) ⟶ uHomSeq[1].Ty)
        (hB : B = DiscreteU.substWk (DiscreteU.disp EquivAB₂) EquivAB₂ (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) rfl ≫
          DiscreteU.disp EquivAB₂ ≫ IdAB₂)
        (f : DiscreteU.ext EquivAB₂ ⟶ uHomSeq[1].Tm) (hf : f = DiscreteU.disp EquivAB₂ ≫ ua₂)
        (hftp : f ≫ uHomSeq[1].tp = (uHomSeq.polyPi 0 1 (by decide) (by decide)).Pi B)
        (a : DiscreteU.ext EquivAB₂ ⟶ DiscreteU.Tm) (ha : a = DiscreteU.var EquivAB₂)
        (hatp : a ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂ ≫ EquivAB₂),
        (uHomSeq.polyPi 0 1 (by decide) (by decide)).app B f hftp a hatp = ua₂_body := by
      rintro _ rfl _ rfl hftp _ rfl hatp
      have hid : DiscreteU.sec (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) (DiscreteU.var EquivAB₂) hatp ≫
          DiscreteU.substWk (DiscreteU.disp EquivAB₂) EquivAB₂ (DiscreteU.disp EquivAB₂ ≫ EquivAB₂) rfl =
          𝟙 (DiscreteU.ext EquivAB₂) := by
        apply (DiscreteU.disp_pullback EquivAB₂).hom_ext
        · exact (Category.assoc ..).trans <|
            (congrArg (_ ≫ ·) (substWk_var DiscreteU ..)).trans <|
              (DiscreteU.sec_var ..).trans (Category.id_comp _).symm
        · exact (Category.assoc ..).trans <|
            (congrArg (_ ≫ ·) (substWk_disp DiscreteU ..)).trans <|
              (Category.assoc ..).symm.trans <|
                (congrArg (· ≫ _) (DiscreteU.sec_disp ..)).trans <|
                  (Category.id_comp _).trans (Category.id_comp _).symm
      exact (congrArg (DiscreteU.sec .. ≫ ·)
          (((uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_comp (DiscreteU.disp EquivAB₂) rfl ua₂ ua₂_tp).trans
            (congrArg (_ ≫ ·) ((uHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_lam _ ua₂_body ua₂_body_tp)))).trans <|
        (Category.assoc ..).symm.trans ((congrArg (· ≫ ua₂_body) hid).trans (Category.id_comp ua₂_body))
    exact haux _ hB_eq _ hh_eq _ _ (substWk_var DiscreteU σ2_ua EquivAB₂gh EquivAB₂ hσ2_Equiv) _
  have hswE_tE : swE ≫ tE_h_e_ghE toEquiv₂ htE = DiscreteU.var EquivAB₂ := by
    have hdisp : swE ≫ DiscreteU.disp EquivAB₂gh ≫ σ_gh = DiscreteU.disp EquivAB₂ :=
      (Category.assoc ..).symm.trans <|
        (congrArg (· ≫ σ_gh) (substWk_disp DiscreteU ..)).trans <|
          (Category.assoc ..).trans ((congrArg (DiscreteU.disp EquivAB₂ ≫ ·) hσ2_ua).trans (Category.comp_id _))
    have hunLam := (uHomSeq.polyPi 1 0 (by decide) (by decide)).unLam_comp
      (DiscreteU.disp EquivAB₂gh ≫ σ_gh) (Category.assoc ..) toEquiv₂ htE
    let s := uHomSeq[1].sec (DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh) h_e_ghE h_e_ghE_tp
    let sw := uHomSeq[1].substWk (DiscreteU.disp EquivAB₂gh ≫ σ_gh) IdAB₂ (DiscreteU.disp EquivAB₂gh ≫ IdAB₂gh) (Category.assoc ..)
    let s' := uHomSeq[1].sec (DiscreteU.disp EquivAB₂ ≫ IdAB₂) ua₂_body ua₂_body_tp
    let sw' := uHomSeq[1].substWk (DiscreteU.disp EquivAB₂) IdAB₂ (DiscreteU.disp EquivAB₂ ≫ IdAB₂) rfl
    have hsec_eq : swE ≫ s ≫ sw = s' ≫ sw' := by
      apply (uHomSeq[1].disp_pullback IdAB₂).hom_ext
      · exact (Category.assoc ..).trans <|
          (congrArg (swE ≫ ·) ((Category.assoc ..).trans <|
            (congrArg (s ≫ ·) (substWk_var uHomSeq[1] ..)).trans (uHomSeq[1].sec_var ..))).trans <|
          hswE_h.trans <|
            ((Category.assoc ..).trans <|
              (congrArg (s' ≫ ·) (substWk_var uHomSeq[1] ..)).trans (uHomSeq[1].sec_var ..)).symm
      · exact (Category.assoc ..).trans <|
          (congrArg (swE ≫ ·) ((Category.assoc ..).trans <|
            (congrArg (s ≫ ·) (substWk_disp uHomSeq[1] ..)).trans <|
              (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (uHomSeq[1].sec_disp ..)).trans (Category.id_comp _)))).trans <|
          hdisp.trans <|
            ((Category.assoc ..).trans <|
              (congrArg (s' ≫ ·) (substWk_disp uHomSeq[1] ..)).trans <|
                (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (uHomSeq[1].sec_disp ..)).trans (Category.id_comp _))).symm
    exact (congrArg (swE ≫ s ≫ ·) hunLam).trans <|
      (congrArg (swE ≫ ·) (Category.assoc s sw tE_un).symm).trans <|
        (Category.assoc swE (s ≫ sw) tE_un).symm.trans <|
          (congrArg (· ≫ tE_un) hsec_eq).trans <|
            (Category.assoc s' sw' tE_un).trans (toEquiv₂_comp_ua₂ tE_un htE_un hRefl)
  let wS2_body : DiscreteU.ext EquivAB₂ ⟶ DiscreteU.Tm :=
    discreteIdIntro.refl (DiscreteU.var EquivAB₂) (DiscreteU.var_tp EquivAB₂)
  have hwS2_body_tp : wS2_body ≫ DiscreteU.tp =
      discreteId (swE ≫ tE_h_e_ghE toEquiv₂ htE) (DiscreteU.var EquivAB₂)
        hS2_tp_lhs (DiscreteU.var_tp EquivAB₂) := by
    have aux : ∀ (t : DiscreteU.ext EquivAB₂ ⟶ DiscreteU.Tm) (ht : t = DiscreteU.var EquivAB₂)
        (htp : t ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂ ≫ EquivAB₂),
        wS2_body ≫ DiscreteU.tp = discreteId t (DiscreteU.var EquivAB₂) htp (DiscreteU.var_tp EquivAB₂) := by
      rintro _ rfl _; exact discreteIdIntro.refl_tp ..
    exact aux _ hswE_tE _
  discreteMonomorphicPi.lam _ wS2_body hwS2_body_tp

lemma setUv_wS2_tp (hRefl : SetUvReflHyp toEquiv₂ htE) :
    setUv_wS2 toEquiv₂ htE hRefl ≫ DiscreteU.tp =
      uHomSeq[1].sec (σ2_ua ≫ S1_uv toEquiv₂ htE) (setUv_wS1 toEquiv₂ htE hRefl)
        (setUv_wS1_tp toEquiv₂ htE hRefl) ≫
        (uHomSeq[1].substWk σ2_ua (S1_uv toEquiv₂ htE) (σ2_ua ≫ S1_uv toEquiv₂ htE) rfl ≫
          uHomSeq[1].disp (S1_uv toEquiv₂ htE) ≫ S2_uv toEquiv₂ htE) := by
  let swE := DiscreteU.substWk σ2_ua EquivAB₂gh EquivAB₂ hσ2_Equiv
  have hEq_ty_eq : swE ≫ DiscreteU.disp EquivAB₂gh ≫ EquivAB₂gh = DiscreteU.disp EquivAB₂ ≫ EquivAB₂ :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ EquivAB₂gh) (substWk_disp DiscreteU ..)).trans
      ((Category.assoc ..).trans (congrArg (DiscreteU.disp EquivAB₂ ≫ ·) hσ2_Equiv)))
  have hS2_tp_lhs : (swE ≫ tE_h_e_ghE toEquiv₂ htE) ≫ DiscreteU.tp = DiscreteU.disp EquivAB₂ ≫ EquivAB₂ :=
    (Category.assoc ..).trans <| (congrArg (swE ≫ ·) (tE_h_e_ghE_tp toEquiv₂ htE)).trans hEq_ty_eq
  have hS2_eq : σ2_ua ≫ S2_uv toEquiv₂ htE =
      discreteMonomorphicPi.Pi (A := EquivAB₂)
        (discreteId (swE ≫ tE_h_e_ghE toEquiv₂ htE) (DiscreteU.var EquivAB₂)
          hS2_tp_lhs (DiscreteU.var_tp EquivAB₂)) :=
    (discreteMonomorphicPi.Pi_comp σ2_ua EquivAB₂gh hσ2_Equiv _).symm.trans <|
      congrArg (discreteMonomorphicPi.Pi (A := EquivAB₂)) <|
        (discreteIdIntro.Id_comp swE _ _ _ _).symm.trans <|
          FunextEquivCtx.discreteId_congr_all hEq_ty_eq _ _ hS2_tp_lhs (DiscreteU.var_tp EquivAB₂)
            (substWk_var DiscreteU σ2_ua EquivAB₂gh EquivAB₂ hσ2_Equiv)
  exact (discreteMonomorphicPi.lam_tp ..).trans <|
    hS2_eq.symm.trans (app_const_tp_gen σ2_ua rfl (setUv_wS1 toEquiv₂ htE hRefl)
      (setUv_wS1_tp toEquiv₂ htE hRefl)).symm

/-- Closed semantic witness for `HoTT0.setUv₀₀` in `SetModel.uHomSeq`. -/
def setUv₀₀Witness (hRefl : SetUvReflHyp toEquiv₂ htE) : Γ₀.1 ⟶ uHomSeq[1].Tm :=
  let wInner : Γ₂.1 ⟶ uHomSeq[1].Tm :=
    (uHomSeq.polySig 1 0 (by decide) (by decide)).pair
      (uHomSeq[1].substWk σ2_ua (S1_uv toEquiv₂ htE) (σ2_ua ≫ S1_uv toEquiv₂ htE) rfl ≫
        uHomSeq[1].disp (S1_uv toEquiv₂ htE) ≫ S2_uv toEquiv₂ htE)
      (setUv_wS1 toEquiv₂ htE hRefl) (setUv_wS1_tp toEquiv₂ htE hRefl)
      (setUv_wS2 toEquiv₂ htE hRefl) (setUv_wS2_tp toEquiv₂ htE hRefl)
  have hwInner_tp : wInner ≫ uHomSeq[1].tp =
      s2_ua ≫ (uHomSeq[1].substWk s1_ua UaTy₂g (s1_ua ≫ UaTy₂g) rfl ≫ IsEquivInner_gh toEquiv₂ htE) :=
    ((uHomSeq.polySig 1 0 (by decide) (by decide)).pair_tp ..).trans <|
      ((uHomSeq.polySig 1 0 (by decide) (by decide)).Sig_comp σ2_ua (S1_uv toEquiv₂ htE) rfl _).trans
        (Category.assoc ..)
  let wMid : Γ₂.1 ⟶ uHomSeq[1].Tm :=
    (uHomSeq.polySig 1 1 (by decide) (by decide)).pair
      (uHomSeq[1].substWk s1_ua UaTy₂g (s1_ua ≫ UaTy₂g) rfl ≫ IsEquivInner_gh toEquiv₂ htE)
      ua₂ hs1_ua wInner hwInner_tp
  have hwMid_tp : wMid ≫ uHomSeq[1].tp = s1_ua ≫ IsEquivMid_g toEquiv₂ htE :=
    ((uHomSeq.polySig 1 1 (by decide) (by decide)).pair_tp ..).trans
      ((uHomSeq.polySig 1 1 (by decide) (by decide)).Sig_comp s1_ua UaTy₂g rfl _)
  let w₂ : Γ₂.1 ⟶ uHomSeq[1].Tm :=
    (uHomSeq.polySig 1 1 (by decide) (by decide)).pair (IsEquivMid_g toEquiv₂ htE)
      ua₂ ua₂_tp wMid hwMid_tp
  have hw₂_tp : w₂ ≫ uHomSeq[1].tp = IsEquiv₁₀_₂ toEquiv₂ htE :=
    (uHomSeq.polySig 1 1 (by decide) (by decide)).pair_tp ..
  let w₄ : Γ₄.1 ⟶ uHomSeq[1].Tm := DiscreteU.disp isSetB₃ ≫ DiscreteU.disp isSetA₂ ≫ w₂
  have hw₄_tp : w₄ ≫ uHomSeq[1].tp =
      DiscreteU.disp isSetB₃ ≫ DiscreteU.disp isSetA₂ ≫ IsEquiv₁₀_₂ toEquiv₂ htE :=
    (Category.assoc ..).trans (congrArg (DiscreteU.disp isSetB₃ ≫ ·)
      ((Category.assoc ..).trans (congrArg (DiscreteU.disp isSetA₂ ≫ ·) hw₂_tp)))
  let w₃ := (uHomSeq.polyPi 0 1 (by decide) (by decide)).lam (A := isSetB₃) _ w₄ hw₄_tp
  let w₂' := (uHomSeq.polyPi 0 1 (by decide) (by decide)).lam (A := isSetA₂) _ w₃
    ((uHomSeq.polyPi 0 1 (by decide) (by decide)).lam_tp ..)
  let w₁ := (uHomSeq.polyPi 1 1 (by decide) (by decide)).lam (A := U₁) _ w₂'
    ((uHomSeq.polyPi 0 1 (by decide) (by decide)).lam_tp ..)
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).lam (A := U₀) _ w₁
    ((uHomSeq.polyPi 1 1 (by decide) (by decide)).lam_tp ..)

theorem setUv₀₀Witness_tp (hRefl : SetUvReflHyp toEquiv₂ htE) :
    setUv₀₀Witness toEquiv₂ htE hRefl ≫ uHomSeq[1].tp = setUv₀₀T₀ toEquiv₂ htE :=
  (uHomSeq.polyPi 1 1 (by decide) (by decide)).lam_tp ..

end WithToEquiv

end SetUvCtx

end GroupoidModel.SetModel
