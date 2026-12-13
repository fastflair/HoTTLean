module

public import HoTTLean.Groupoids.Truncated

/-!
# Refutation of Set Univalence (`HoTT0.setUv₀₀`) in `GroupoidModel.uHomSeq`

In `GroupoidModel.uHomSeq`, the small universe `uHomSeq.univ 0` is `U.asSmallClosedType.{0, 4}`,
whose fiber over the terminal context is `Core (AsSmall.{1} Grpd.{0, 0})`: small groupoids and
*strict isomorphisms of groupoids* (which induce bijections on objects).

Meanwhile, `isSet₀ A` in `GroupoidModel.uHomSeq` only asserts that `A` is a *thin* groupoid
(every hom-set `x ⟶ y` is a subsingleton). Taking:
* `unitGrpd := Grpd.of (Discrete Unit)` (1 object, thin),
* `intGrpd  := Grpd.of (Codiscrete Bool)` (2 objects, thin),

both satisfy `isSet₀` and are homotopy equivalent (`Σ f : unitGrpd → intGrpd, isEquiv₀₀ f`),
yet `Identity unitGrpd intGrpd` in `uHomSeq[1]` is empty (no bijection `Unit ≃ Bool`).
Consequently, `HoTT0.setUv₀₀` has no semantic witness in `GroupoidModel.uHomSeq`.
-/

@[expose] public section

universe v u

noncomputable section

open CategoryTheory MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Interpretation

namespace FunctorOperation

set_option backward.isDefEq.respectTransparency false in
/-- Any two morphisms `p0, p1 : Γ ⥤ PGrpd` inhabiting `Id A a0 a1` over a *thin* family of
groupoids `A` are strictly equal. -/
theorem eq_of_tp_eq_id_of_thin
    {Γ : Type u} [Groupoid.{u} Γ]
    {A : Γ ⥤ Grpd.{v, v}}
    (hA : ∀ x (a b : A.obj x), Subsingleton (a ⟶ b))
    {a0 a1 : Γ ⥤ PGrpd.{v, v}}
    (a0_tp : a0 ⋙ PGrpd.forgetToGrpd = A)
    (a1_tp : a1 ⋙ PGrpd.forgetToGrpd = A)
    {p0 p1 : Γ ⥤ PGrpd.{v, v}}
    (p0_tp : p0 ⋙ PGrpd.forgetToGrpd = FunctorOperation.Id a0_tp a1_tp)
    (p1_tp : p1 ⋙ PGrpd.forgetToGrpd = FunctorOperation.Id a0_tp a1_tp) :
    p0 = p1 := by
  have hobj : ∀ x : Γ, PGrpd.objFiber' p0_tp x = PGrpd.objFiber' p1_tp x := by
    intro x
    apply Discrete.ext
    exact @Subsingleton.elim _ (hA x _ _) _ _
  apply PGrpd.Functor.hext
  · exact p0_tp.trans p1_tp.symm
  · intro x
    exact (PGrpd.objFiber'_heq p0_tp).symm.trans <|
      (heq_of_eq (hobj x)).trans (PGrpd.objFiber'_heq p1_tp)
  · intro x y f
    refine (PGrpd.mapFiber'_heq p0_tp f).symm.trans ?_
    refine HEq.trans ?_ (PGrpd.mapFiber'_heq p1_tp f)
    apply Discrete.Hom.hext
    · rfl
    · rw [hobj x]
    · rw [hobj y]

end FunctorOperation

namespace GroupoidModel

namespace UId

/-- In `GroupoidModel.U.{v}`, any two semantic terms `p0, p1` inhabiting `Id A a0 a1` over a
thin family `A` are strictly equal. -/
theorem eq_of_tp_eq_id_of_thin
    {Γ : Ctx.{max u (v + 1)}}
    {A : Γ ⟶ U.{v, max u (v + 1)}.Ty}
    (hA : ∀ x (a b : (toCoreAsSmallEquiv A).obj x), Subsingleton (a ⟶ b))
    {a0 a1 : Γ ⟶ U.{v, max u (v + 1)}.Tm}
    (a0_tp : a0 ≫ U.tp = A) (a1_tp : a1 ≫ U.tp = A)
    {p0 p1 : Γ ⟶ U.{v, max u (v + 1)}.Tm}
    (p0_tp : p0 ≫ U.tp = UId.Id a0 a1 a0_tp a1_tp)
    (p1_tp : p1 ≫ U.tp = UId.Id a0 a1 a0_tp a1_tp) :
    p0 = p1 := by
  apply toCoreAsSmallEquiv.injective
  have hp0 : toCoreAsSmallEquiv p0 ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id (pt_tp a0 a0_tp) (pt_tp a1 a1_tp) :=
    (pt_tp p0 p0_tp).trans (by simp [UId.Id])
  have hp1 : toCoreAsSmallEquiv p1 ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id (pt_tp a0 a0_tp) (pt_tp a1 a1_tp) :=
    (pt_tp p1 p1_tp).trans (by simp [UId.Id])
  exact FunctorOperation.eq_of_tp_eq_id_of_thin hA (pt_tp a0 a0_tp) (pt_tp a1 a1_tp) hp0 hp1

end UId

namespace SetUvRefute

/-! ### Generic `isSet₀` type and witness for thin families -/

def Γ₀ : uHomSeq.CObj := uHomSeq.nilCObj

/-- Thinness predicate on a family of small groupoids `A : Γ ⟶ uHomSeq[0].Ty`. -/
def IsThin {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) : Prop :=
  ∀ x (a b : (toCoreAsSmallEquiv A).obj x), Subsingleton (a ⟶ b)

lemma isThin_comp {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) {A : Γ ⟶ uHomSeq[0].Ty} (hA : IsThin A) :
    IsThin (σ ≫ A) := by
  intro x
  have h : (toCoreAsSmallEquiv (σ ≫ A)).obj x = (toCoreAsSmallEquiv A).obj (σ.obj x) := by
    have hcomp : toCoreAsSmallEquiv (σ ≫ A) = σ ⋙ toCoreAsSmallEquiv A :=
      toCoreAsSmallEquiv_apply_comp_left σ A
    exact congrArg (fun F => F.obj x) hcomp
  exact Eq.mp (congrArg (fun G : Grpd.{0, 0} => ∀ a b : G, Subsingleton (a ⟶ b)) h.symm)
    (hA (σ.obj x))

/-- Semantic type `isSet₀ A = ∀ (a b : A) (p q : Id a b), Id p q` over any `Γ`. -/
def isSetIdab {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp A ≫ A) ⟶ uHomSeq[0].Ty :=
  let da := uHomSeq[0].disp A
  let Aa : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty := da ≫ A
  let db := uHomSeq[0].disp Aa
  let Ab : uHomSeq[0].ext Aa ⟶ uHomSeq[0].Ty := db ≫ Aa
  let a_b : uHomSeq[0].ext Aa ⟶ uHomSeq[0].Tm := db ≫ uHomSeq[0].var A
  let b_b : uHomSeq[0].ext Aa ⟶ uHomSeq[0].Tm := uHomSeq[0].var Aa
  let a_b_tp : a_b ≫ uHomSeq[0].tp = Ab := (Category.assoc _ _ _).trans (congrArg (db ≫ ·) (uHomSeq[0].var_tp A))
  let b_b_tp : b_b ≫ uHomSeq[0].tp = Ab := uHomSeq[0].var_tp Aa
  (uHomSeq.idIntro 0).Id a_b b_b a_b_tp b_b_tp

def isSetIdpq {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp (isSetIdab A) ≫ isSetIdab A) ⟶ uHomSeq[0].Ty :=
  let Idab := isSetIdab A
  let dp := uHomSeq[0].disp Idab
  let Idab_p : uHomSeq[0].ext Idab ⟶ uHomSeq[0].Ty := dp ≫ Idab
  let dq := uHomSeq[0].disp Idab_p
  let Idab_q : uHomSeq[0].ext Idab_p ⟶ uHomSeq[0].Ty := dq ≫ Idab_p
  let p_q : uHomSeq[0].ext Idab_p ⟶ uHomSeq[0].Tm := dq ≫ uHomSeq[0].var Idab
  let q_q : uHomSeq[0].ext Idab_p ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idab_p
  let p_q_tp : p_q ≫ uHomSeq[0].tp = Idab_q := (Category.assoc _ _ _).trans (congrArg (dq ≫ ·) (uHomSeq[0].var_tp Idab))
  let q_q_tp : q_q ≫ uHomSeq[0].tp = Idab_q := uHomSeq[0].var_tp Idab_p
  (uHomSeq.idIntro 0).Id p_q q_q p_q_tp q_q_tp

def isSetT₃ {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) : uHomSeq[0].ext (isSetIdab A) ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (isSetIdpq A)

def isSetT₂ {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp A ≫ A) ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (isSetT₃ A)

def isSetT₁ {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (isSetT₂ A)

def isSetTy {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) : Γ ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (isSetT₁ A)

lemma isSet_hpq {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) (hA : IsThin A) :
    uHomSeq[0].disp (uHomSeq[0].disp (isSetIdab A) ≫ isSetIdab A) ≫ uHomSeq[0].var (isSetIdab A) =
      uHomSeq[0].var (uHomSeq[0].disp (isSetIdab A) ≫ isSetIdab A) := by
  let da := U.{0, 4}.disp A
  let Aa : U.{0, 4}.ext A ⟶ U.{0, 4}.Ty := da ≫ A
  let db := U.{0, 4}.disp Aa
  let Ab : U.{0, 4}.ext Aa ⟶ U.{0, 4}.Ty := db ≫ Aa
  let a_b : U.{0, 4}.ext Aa ⟶ U.{0, 4}.Tm := db ≫ U.{0, 4}.var A
  let b_b : U.{0, 4}.ext Aa ⟶ U.{0, 4}.Tm := U.{0, 4}.var Aa
  let a_b_tp : a_b ≫ U.{0, 4}.tp = Ab := (Category.assoc _ _ _).trans (congrArg (db ≫ ·) (U.{0, 4}.var_tp A))
  let b_b_tp : b_b ≫ U.{0, 4}.tp = Ab := U.{0, 4}.var_tp Aa
  let Idab : U.{0, 4}.ext Aa ⟶ U.{0, 4}.Ty := UId.Id a_b b_b a_b_tp b_b_tp
  let dp := U.{0, 4}.disp Idab
  let Idab_p : U.{0, 4}.ext Idab ⟶ U.{0, 4}.Ty := dp ≫ Idab
  let dq := U.{0, 4}.disp Idab_p
  have hAq : IsThin ((dq ≫ dp) ≫ Ab) := isThin_comp (dq ≫ dp) (isThin_comp db (isThin_comp da hA))
  have haq : ((dq ≫ dp) ≫ a_b) ≫ U.{0, 4}.tp = (dq ≫ dp) ≫ Ab :=
    (Category.assoc _ _ _).trans (congrArg ((dq ≫ dp) ≫ ·) a_b_tp)
  have hbq : ((dq ≫ dp) ≫ b_b) ≫ U.{0, 4}.tp = (dq ≫ dp) ≫ Ab :=
    (Category.assoc _ _ _).trans (congrArg ((dq ≫ dp) ≫ ·) b_b_tp)
  have hId_eq : dq ≫ Idab_p = UId.Id ((dq ≫ dp) ≫ a_b) ((dq ≫ dp) ≫ b_b) haq hbq :=
    (Category.assoc dq dp Idab).symm.trans (UPath.polymorphicIdIntro.Id_comp (dq ≫ dp) a_b b_b a_b_tp b_b_tp)
  have hp_tp : (dq ≫ U.{0, 4}.var Idab) ≫ U.{0, 4}.tp = dq ≫ Idab_p :=
    (Category.assoc _ _ _).trans (congrArg (dq ≫ ·) (U.{0, 4}.var_tp Idab))
  exact UId.eq_of_tp_eq_id_of_thin.{0, 4} hAq haq hbq
    (hp_tp.trans hId_eq) ((U.{0, 4}.var_tp Idab_p).trans hId_eq)

lemma id_congr_right {Γ : Ctx.{4}} {A : Γ ⟶ uHomSeq[0].Ty}
    {p q : Γ ⟶ uHomSeq[0].Tm} (hp : p ≫ uHomSeq[0].tp = A) (hq : q ≫ uHomSeq[0].tp = A)
    (h : p = q) : (uHomSeq.idIntro 0).Id p p hp hp = (uHomSeq.idIntro 0).Id p q hp hq := by
  subst h; rfl

/-- Every thin family `A : Γ ⟶ uHomSeq[0].Ty` inhabits `isSetTy A`. -/
def isSetWitness {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) (hA : IsThin A) :
    Γ ⟶ uHomSeq[0].Tm :=
  let Idab := isSetIdab A
  let dp := uHomSeq[0].disp Idab
  let Idab_p : uHomSeq[0].ext Idab ⟶ uHomSeq[0].Ty := dp ≫ Idab
  let dq := uHomSeq[0].disp Idab_p
  let p_q : uHomSeq[0].ext Idab_p ⟶ uHomSeq[0].Tm := dq ≫ uHomSeq[0].var Idab
  let p_q_tp : p_q ≫ uHomSeq[0].tp = dq ≫ Idab_p :=
    (Category.assoc _ _ _).trans (congrArg (dq ≫ ·) (uHomSeq[0].var_tp Idab))
  let w₄ : uHomSeq[0].ext Idab_p ⟶ uHomSeq[0].Tm := (uHomSeq.idIntro 0).refl p_q p_q_tp
  let w₄_tp : w₄ ≫ uHomSeq[0].tp = isSetIdpq A :=
    ((uHomSeq.idIntro 0).refl_tp p_q p_q_tp).trans
      (id_congr_right p_q_tp (uHomSeq[0].var_tp Idab_p) (isSet_hpq A hA))
  let w₃ : uHomSeq[0].ext Idab ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam (isSetIdpq A) w₄ w₄_tp
  let w₂ : uHomSeq[0].ext (uHomSeq[0].disp A ≫ A) ⟶ uHomSeq[0].Tm :=
    (uHomSeq.polyPi 0 0).lam (isSetT₃ A) w₃ ((uHomSeq.polyPi 0 0).lam_tp (isSetIdpq A) w₄ w₄_tp)
  let w₁ : uHomSeq[0].ext A ⟶ uHomSeq[0].Tm :=
    (uHomSeq.polyPi 0 0).lam (isSetT₂ A) w₂ ((uHomSeq.polyPi 0 0).lam_tp (isSetT₃ A) w₃ _)
  (uHomSeq.polyPi 0 0).lam (isSetT₁ A) w₁ ((uHomSeq.polyPi 0 0).lam_tp (isSetT₂ A) w₂ _)

lemma isSetWitness_tp {Γ : Ctx.{4}} (A : Γ ⟶ uHomSeq[0].Ty) (hA : IsThin A) :
    isSetWitness A hA ≫ uHomSeq[0].tp = isSetTy A :=
  (uHomSeq.polyPi 0 0).lam_tp ..

/-! ### Counterexample groupoids `unitGrpd` and `intGrpd` -/

/-- The 1-object discrete groupoid `Discrete Unit`. -/
def unitGrpd : Grpd.{0, 0} := Grpd.of (Discrete _root_.Unit)

/-- The 2-object contractible (codiscrete) groupoid `Codiscrete Bool`. -/
def intGrpd : Grpd.{0, 0} := Grpd.of (Codiscrete Bool)

/-- Constant small type over `Γ₀` with fiber `G`. -/
def constTy (G : Grpd.{0, 0}) : Γ₀.1 ⟶ uHomSeq[0].Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj G)

/-- Code of `constTy G` in `uHomSeq[1].Tm` (inhabiting `uHomSeq.univ 0`). -/
def constCode (G : Grpd.{0, 0}) : Γ₀.1 ⟶ uHomSeq[1].Tm :=
  uHomSeq.code (i := 0) (by decide) (constTy G)

lemma constCode_tp (G : Grpd.{0, 0}) :
    constCode G ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₀.1 :=
  uHomSeq.code_tp (i := 0) (by decide) (constTy G)

lemma el_constCode (G : Grpd.{0, 0}) :
    uHomSeq.el (i := 0) (by decide) (constCode G) (constCode_tp G) = constTy G :=
  uHomSeq.el_code (i := 0) (by decide) (constTy G)

lemma isThin_constTy (G : Grpd.{0, 0}) (hG : ∀ a b : G, Subsingleton (a ⟶ b)) :
    IsThin (constTy G) := by
  intro x
  have h : (toCoreAsSmallEquiv (constTy G)).obj x = G := by
    simp [constTy]
  rw [h]
  exact hG

lemma isThin_unitGrpd : IsThin (constTy unitGrpd) :=
  isThin_constTy unitGrpd (fun _ _ => ⟨fun _ _ => eq_of_heq (by apply Discrete.Hom.hext <;> rfl)⟩)

lemma isThin_intGrpd : IsThin (constTy intGrpd) :=
  isThin_constTy intGrpd (fun _ _ => ⟨fun _ _ => rfl⟩)

/-! ### No path `Identity (constCode unitGrpd) (constCode intGrpd)` in `uHomSeq[1]` -/

set_option backward.isDefEq.respectTransparency false in
/-- In `GroupoidModel.uHomSeq`, there is no closed path `Identity (constCode unitGrpd) (constCode intGrpd)`,
because `Core (AsSmall.{1} Grpd.{0, 0})` has strict groupoid isomorphisms as morphisms, and
`Discrete Unit` (1 object) is not isomorphic to `Codiscrete Bool` (2 objects). -/
theorem no_id_unit_int :
    ¬ ∃ p : Γ₀.1 ⟶ uHomSeq[1].Tm,
      p ≫ uHomSeq[1].tp =
        (uHomSeq.idIntro 1).Id (constCode unitGrpd) (constCode intGrpd)
          (constCode_tp unitGrpd) (constCode_tp intGrpd) := by
  rintro ⟨p, hp⟩
  have hp' : toCoreAsSmallEquiv p ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id (UId.pt_tp (constCode unitGrpd) (constCode_tp unitGrpd))
        (UId.pt_tp (constCode intGrpd) (constCode_tp intGrpd)) :=
    (UId.pt_tp p hp).trans (by
      change toCoreAsSmallEquiv (UId.Id (constCode unitGrpd) (constCode intGrpd)
        (constCode_tp unitGrpd) (constCode_tp intGrpd)) = _
      simp [UId.Id])
  -- Extract the morphism in `Core (AsSmall.{1} Grpd.{0, 0})` at `⟨⟨⟩⟩ : Γ₀.1`
  let x₀ : Γ₀.1 := ⟨⟨⟩⟩
  let m := (PGrpd.objFiber' hp' x₀).as
  -- Compute the endpoints `objFiber' (pt_tp (constCode G) _) x₀`
  have hend (G : Grpd.{0, 0}) :
      PGrpd.objFiber' (UId.pt_tp (constCode G) (constCode_tp G)) x₀ =
        Core.mk (AsSmall.up.obj.{0, 1, 1} G) := rfl
  let isoCore : Core.mk (AsSmall.up.obj.{0, 1, 1} unitGrpd) ⟶
      Core.mk (AsSmall.up.obj.{0, 1, 1} intGrpd) :=
    eqToHom (hend unitGrpd).symm ≫ m ≫ eqToHom (hend intGrpd)
  let e : unitGrpd ≅ intGrpd := AsSmall.down.mapIso isoCore.iso
  have h1 : e.hom.obj (e.inv.obj ⟨Bool.false⟩) = ⟨Bool.false⟩ :=
    congrArg (fun F : intGrpd ⥤ intGrpd => F.obj ⟨Bool.false⟩) e.inv_hom_id
  have h2 : e.hom.obj (e.inv.obj ⟨Bool.true⟩) = ⟨Bool.true⟩ :=
    congrArg (fun F : intGrpd ⥤ intGrpd => F.obj ⟨Bool.true⟩) e.inv_hom_id
  have hsub : e.inv.obj ⟨Bool.false⟩ = e.inv.obj ⟨Bool.true⟩ := Discrete.ext rfl
  rw [hsub] at h1
  have hft : (⟨Bool.false⟩ : Codiscrete Bool) = ⟨Bool.true⟩ := h1.symm.trans h2
  cases congrArg Codiscrete.as hft

/-! ### Homotopy equivalence `unitGrpd ≃ intGrpd` in `U.{0, 4}` -/

/-- Any two terms of a pullback of `constTy unitGrpd` are strictly equal. -/
theorem eq_of_tp_constUnit {Γ : Ctx.{4}} (σ : Γ ⟶ Γ₀.1)
    {t₁ t₂ : Γ ⟶ U.{0, 4}.Tm}
    (ht₁ : t₁ ≫ U.{0, 4}.tp = σ ≫ constTy unitGrpd)
    (ht₂ : t₂ ≫ U.{0, 4}.tp = σ ≫ constTy unitGrpd) : t₁ = t₂ := by
  apply toCoreAsSmallEquiv.injective
  have hbase : toCoreAsSmallEquiv (σ ≫ constTy unitGrpd) = (Functor.const _).obj unitGrpd :=
    (toCoreAsSmallEquiv_apply_comp_left σ (constTy unitGrpd)).trans (by simp [constTy]; rfl)
  have h1 : toCoreAsSmallEquiv t₁ ⋙ PGrpd.forgetToGrpd = (Functor.const _).obj unitGrpd :=
    (UId.pt_tp t₁ ht₁).trans hbase
  have h2 : toCoreAsSmallEquiv t₂ ⋙ PGrpd.forgetToGrpd = (Functor.const _).obj unitGrpd :=
    (UId.pt_tp t₂ ht₂).trans hbase
  have hobj : ∀ x : Γ, PGrpd.objFiber' h1 x = PGrpd.objFiber' h2 x := fun _ => Discrete.ext rfl
  apply PGrpd.Functor.hext
  · exact h1.trans h2.symm
  · intro x
    exact (PGrpd.objFiber'_heq h1).symm.trans ((heq_of_eq (hobj x)).trans (PGrpd.objFiber'_heq h2))
  · intro x y f
    refine (PGrpd.mapFiber'_heq h1 f).symm.trans ?_
    refine HEq.trans ?_ (PGrpd.mapFiber'_heq h2 f)
    apply Discrete.Hom.hext
    · rfl
    · exact heq_of_eq (hobj x)
    · exact heq_of_eq (hobj y)

set_option backward.isDefEq.respectTransparency false in
/-- Helper functor into `PGrpd` witnessing a path between any two terms of `constTy intGrpd`. -/
def pathIntFunctor {Γ : Type 4} [Groupoid.{4} Γ]
    {a0 a1 : Γ ⥤ PGrpd.{0, 0}}
    (h1 : a0 ⋙ PGrpd.forgetToGrpd = (Functor.const Γ).obj intGrpd)
    (h2 : a1 ⋙ PGrpd.forgetToGrpd = (Functor.const Γ).obj intGrpd) :
    Γ ⥤ PGrpd.{0, 0} where
  obj x := ⟨FunctorOperation.IdObj h1 h2 x, Discrete.mk (⟨⟩ : PGrpd.objFiber' h1 x ⟶ PGrpd.objFiber' h2 x)⟩
  map {x y} f := ⟨FunctorOperation.IdMap h1 h2 f, ⟨rfl⟩⟩
  map_id x := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · exact FunctorOperation.IdMap_id h1 h2 x
  map_comp {x y z} f g := by
    apply Functor.Grothendieck.Hom.ext
    · exact (fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) _ _
    · exact FunctorOperation.IdMap_comp h1 h2 f g

set_option backward.isDefEq.respectTransparency false in
/-- Any two terms of a pullback of `constTy intGrpd` are connected by a path in `UId.Id`. -/
def path_of_tp_constInt {Γ : Ctx.{4}} (σ : Γ ⟶ Γ₀.1)
    {t₁ t₂ : Γ ⟶ U.{0, 4}.Tm}
    (ht₁ : t₁ ≫ U.{0, 4}.tp = σ ≫ constTy intGrpd)
    (ht₂ : t₂ ≫ U.{0, 4}.tp = σ ≫ constTy intGrpd) :
    { p : Γ ⟶ U.{0, 4}.Tm // p ≫ U.{0, 4}.tp = UId.Id t₁ t₂ ht₁ ht₂ } := by
  have hbase : toCoreAsSmallEquiv (σ ≫ constTy intGrpd) = (Functor.const _).obj intGrpd :=
    (toCoreAsSmallEquiv_apply_comp_left σ (constTy intGrpd)).trans (by simp [constTy]; rfl)
  have h1 : toCoreAsSmallEquiv t₁ ⋙ PGrpd.forgetToGrpd = (Functor.const _).obj intGrpd :=
    (UId.pt_tp t₁ ht₁).trans hbase
  have h2 : toCoreAsSmallEquiv t₂ ⋙ PGrpd.forgetToGrpd = (Functor.const _).obj intGrpd :=
    (UId.pt_tp t₂ ht₂).trans hbase
  have hId_eq : FunctorOperation.Id (UId.pt_tp t₁ ht₁) (UId.pt_tp t₂ ht₂) =
      FunctorOperation.Id h1 h2 := by
    cases hbase; rfl
  let F := pathIntFunctor h1 h2
  refine ⟨toCoreAsSmallEquiv.symm F, ?_⟩
  apply toCoreAsSmallEquiv.injective
  have htp : toCoreAsSmallEquiv (toCoreAsSmallEquiv.symm F ≫ U.{0, 4}.tp) = F ⋙ PGrpd.forgetToGrpd :=
    (UId.pt_tp.{0, 4} (toCoreAsSmallEquiv.symm F) rfl).symm.trans (by simp [F])
  rw [htp, UId.Id, Equiv.apply_symm_apply, hId_eq]
  apply CategoryTheory.Functor.ext
  · intro X Y f; simp [F, pathIntFunctor, FunctorOperation.Id]
  · intro X; rfl

/-! ### `Equiv₀₀ A B` type and closed witness `equivUnitInt : Equiv₀₀ unitGrpd intGrpd` -/

/-- Non-dependent function type `A → B` in `uHomSeq[0]`. -/
def arrTy {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) : Γ ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (uHomSeq[0].disp A ≫ B)

lemma arrTy_comp {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (A B : Γ ⟶ uHomSeq[0].Ty) :
    σ ≫ arrTy A B = arrTy (σ ≫ A) (σ ≫ B) := by
  dsimp only [arrTy]
  refine ((uHomSeq.polyPi 0 0).Pi_comp σ A rfl (uHomSeq[0].disp A ≫ B)).symm.trans ?_
  congr 1
  rw [← Category.assoc, substWk_disp, Category.assoc]

/-- Non-dependent application `f a` for `f : Γ ⟶ uHomSeq[0].Tm` of type `arrTy A B` and `a : Γ ⟶ uHomSeq[0].Tm` of type `A`. -/
def arrApp {Γ : Ctx.{4}} {A B : Γ ⟶ uHomSeq[0].Ty}
    (f : Γ ⟶ uHomSeq[0].Tm) (hf : f ≫ uHomSeq[0].tp = arrTy A B)
    (a : Γ ⟶ uHomSeq[0].Tm) (ha : a ≫ uHomSeq[0].tp = A) : Γ ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app (uHomSeq[0].disp A ≫ B) f hf a ha

lemma arrApp_tp {Γ : Ctx.{4}} {A B : Γ ⟶ uHomSeq[0].Ty}
    (f : Γ ⟶ uHomSeq[0].Tm) (hf : f ≫ uHomSeq[0].tp = arrTy A B)
    (a : Γ ⟶ uHomSeq[0].Tm) (ha : a ≫ uHomSeq[0].tp = A) :
    arrApp f hf a ha ≫ uHomSeq[0].tp = B := by
  refine ((uHomSeq.polyPi 0 0).app_tp (uHomSeq[0].disp A ≫ B) f hf a ha).trans ?_
  rw [← Category.assoc, sec_disp, Category.id_comp]

/-- `isSection₀₀ f g = ∀ (a : A), Id (g (f a)) a` over `Γ`. -/
def isSecTy {Γ : Ctx.{4}} {A B : Γ ⟶ uHomSeq[0].Ty}
    (f : Γ ⟶ uHomSeq[0].Tm) (hf : f ≫ uHomSeq[0].tp = arrTy A B)
    (g : Γ ⟶ uHomSeq[0].Tm) (hg : g ≫ uHomSeq[0].tp = arrTy B A) : Γ ⟶ uHomSeq[0].Ty :=
  let da := uHomSeq[0].disp A
  let Aa := da ≫ A
  let Ba := da ≫ B
  let fa := arrApp (da ≫ f) ((Category.assoc _ _ _).trans ((congrArg (da ≫ ·) hf).trans (arrTy_comp da A B)))
    (uHomSeq[0].var A) (uHomSeq[0].var_tp A)
  let fa_tp : fa ≫ uHomSeq[0].tp = Ba := arrApp_tp ..
  let gfa := arrApp (da ≫ g) ((Category.assoc _ _ _).trans ((congrArg (da ≫ ·) hg).trans (arrTy_comp da B A)))
    fa fa_tp
  let gfa_tp : gfa ≫ uHomSeq[0].tp = Aa := arrApp_tp ..
  (uHomSeq.polyPi 0 0).Pi ((uHomSeq.idIntro 0).Id gfa (uHomSeq[0].var A) gfa_tp (uHomSeq[0].var_tp A))

/-- `Equiv₀₀ A B = Σ (f : A → B) (g : B → A) (h : B → A) (_ : isSection₀₀ f g), isSection₀₀ h f`. -/
def equivS₁ {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp (uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ≫
      uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ⟶ uHomSeq[0].Ty :=
  let AB := arrTy A B
  let BA := arrTy B A
  let df := uHomSeq[0].disp AB
  let BAf := df ≫ BA
  let dg := uHomSeq[0].disp BAf
  let BAg := dg ≫ BAf
  let dh := uHomSeq[0].disp BAg
  let σh := dh ≫ dg ≫ df
  let f_h := (dh ≫ dg) ≫ uHomSeq[0].var AB
  let g_h := dh ≫ uHomSeq[0].var BAf
  let f_h_tp : f_h ≫ uHomSeq[0].tp = arrTy (σh ≫ A) (σh ≫ B) :=
    (Category.assoc _ _ _).trans
      ((congrArg ((dh ≫ dg) ≫ ·) (uHomSeq[0].var_tp AB)).trans
        ((Category.assoc (dh ≫ dg) df AB).symm.trans
          ((congrArg (· ≫ AB) (Category.assoc dh dg df)).trans (arrTy_comp σh A B))))
  let g_h_tp : g_h ≫ uHomSeq[0].tp = arrTy (σh ≫ B) (σh ≫ A) :=
    (Category.assoc _ _ _).trans
      ((congrArg (dh ≫ ·) (uHomSeq[0].var_tp BAf)).trans
        ((Category.assoc dh dg BAf).symm.trans
          ((Category.assoc (dh ≫ dg) df BA).symm.trans
            ((congrArg (· ≫ BA) (Category.assoc dh dg df)).trans (arrTy_comp σh B A)))))
  isSecTy f_h f_h_tp g_h g_h_tp

def equivS₂ {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp (uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ≫
      uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ⟶ uHomSeq[0].Ty :=
  let AB := arrTy A B
  let BA := arrTy B A
  let df := uHomSeq[0].disp AB
  let BAf := df ≫ BA
  let dg := uHomSeq[0].disp BAf
  let BAg := dg ≫ BAf
  let dh := uHomSeq[0].disp BAg
  let σh := dh ≫ dg ≫ df
  let f_h := (dh ≫ dg) ≫ uHomSeq[0].var AB
  let h_h := uHomSeq[0].var BAg
  let f_h_tp : f_h ≫ uHomSeq[0].tp = arrTy (σh ≫ A) (σh ≫ B) :=
    (Category.assoc _ _ _).trans
      ((congrArg ((dh ≫ dg) ≫ ·) (uHomSeq[0].var_tp AB)).trans
        ((Category.assoc (dh ≫ dg) df AB).symm.trans
          ((congrArg (· ≫ AB) (Category.assoc dh dg df)).trans (arrTy_comp σh A B))))
  let h_h_tp : h_h ≫ uHomSeq[0].tp = arrTy (σh ≫ B) (σh ≫ A) :=
    (uHomSeq[0].var_tp BAg).trans
      ((Category.assoc dh dg BAf).symm.trans
        ((Category.assoc (dh ≫ dg) df BA).symm.trans
          ((congrArg (· ≫ BA) (Category.assoc dh dg df)).trans (arrTy_comp σh B A))))
  isSecTy h_h h_h_tp f_h f_h_tp

def equivSig₃ {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp (uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ≫
      uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (uHomSeq[0].disp (equivS₁ A B) ≫ equivS₂ A B)

def equivSig₂ {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (uHomSeq[0].disp (arrTy A B) ≫ arrTy B A) ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (equivSig₃ A B)

def equivSig₁ {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) :
    uHomSeq[0].ext (arrTy A B) ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (equivSig₂ A B)

def equivTy {Γ : Ctx.{4}} (A B : Γ ⟶ uHomSeq[0].Ty) : Γ ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (equivSig₁ A B)

/-- Constant functor `unitGrpd ⥤ intGrpd` sending `()` to `false`, as a term of `arrTy (constTy unitGrpd) (constTy intGrpd)`. -/
def fUnitInt : Γ₀.1 ⟶ uHomSeq[0].Tm :=
  let F : U.{0, 4}.ext (constTy unitGrpd) ⥤ PGrpd.{0, 0} :=
    { obj := fun _ => ⟨intGrpd, ⟨Bool.false⟩⟩
      map := fun _ => ⟨𝟙 intGrpd, ⟨⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let body : uHomSeq[0].ext (constTy unitGrpd) ⟶ uHomSeq[0].Tm := toCoreAsSmallEquiv.symm F
  have hbody : body ≫ uHomSeq[0].tp = uHomSeq[0].disp (constTy unitGrpd) ≫ constTy intGrpd := by
    apply toCoreAsSmallEquiv.injective
    have hl : toCoreAsSmallEquiv (body ≫ uHomSeq[0].tp) = (Functor.const _).obj intGrpd :=
      (UId.pt_tp.{0, 4} body rfl).symm.trans (by simp [body, F]; rfl)
    have hr : toCoreAsSmallEquiv (uHomSeq[0].disp (constTy unitGrpd) ≫ constTy intGrpd) =
        (Functor.const _).obj intGrpd :=
      (toCoreAsSmallEquiv_apply_comp_left _ _).trans (by simp [constTy]; rfl)
    exact hl.trans hr.symm
  (uHomSeq.polyPi 0 0).lam (uHomSeq[0].disp (constTy unitGrpd) ≫ constTy intGrpd) body hbody

lemma fUnitInt_tp : fUnitInt ≫ uHomSeq[0].tp = arrTy (constTy unitGrpd) (constTy intGrpd) :=
  (uHomSeq.polyPi 0 0).lam_tp ..

/-- Constant functor `intGrpd ⥤ unitGrpd` sending every `b` to `()`, as a term of `arrTy (constTy intGrpd) (constTy unitGrpd)`. -/
def gIntUnit : Γ₀.1 ⟶ uHomSeq[0].Tm :=
  let F : U.{0, 4}.ext (constTy intGrpd) ⥤ PGrpd.{0, 0} :=
    { obj := fun _ => ⟨unitGrpd, Discrete.mk ()⟩
      map := fun _ => ⟨𝟙 unitGrpd, 𝟙 _⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let body : uHomSeq[0].ext (constTy intGrpd) ⟶ uHomSeq[0].Tm := toCoreAsSmallEquiv.symm F
  have hbody : body ≫ uHomSeq[0].tp = uHomSeq[0].disp (constTy intGrpd) ≫ constTy unitGrpd := by
    apply toCoreAsSmallEquiv.injective
    have hl : toCoreAsSmallEquiv (body ≫ uHomSeq[0].tp) = (Functor.const _).obj unitGrpd :=
      (UId.pt_tp.{0, 4} body rfl).symm.trans (by simp [body, F]; rfl)
    have hr : toCoreAsSmallEquiv (uHomSeq[0].disp (constTy intGrpd) ≫ constTy unitGrpd) =
        (Functor.const _).obj unitGrpd :=
      (toCoreAsSmallEquiv_apply_comp_left _ _).trans (by simp [constTy]; rfl)
    exact hl.trans hr.symm
  (uHomSeq.polyPi 0 0).lam (uHomSeq[0].disp (constTy intGrpd) ≫ constTy unitGrpd) body hbody

lemma gIntUnit_tp : gIntUnit ≫ uHomSeq[0].tp = arrTy (constTy intGrpd) (constTy unitGrpd) :=
  (uHomSeq.polyPi 0 0).lam_tp ..

/-- Closed witness of `isSecTy fUnitInt gIntUnit` (`∀ a : unitGrpd, Id (g (f a)) a`). -/
def secUnitInt : Γ₀.1 ⟶ uHomSeq[0].Tm :=
  let A := constTy unitGrpd
  let B := constTy intGrpd
  let da := uHomSeq[0].disp A
  let fa := arrApp (da ≫ fUnitInt)
    ((Category.assoc _ _ _).trans ((congrArg (da ≫ ·) fUnitInt_tp).trans (arrTy_comp da A B)))
    (uHomSeq[0].var A) (uHomSeq[0].var_tp A)
  let gfa := arrApp (da ≫ gIntUnit)
    ((Category.assoc _ _ _).trans ((congrArg (da ≫ ·) gIntUnit_tp).trans (arrTy_comp da B A)))
    fa (arrApp_tp ..)
  let gfa_tp : gfa ≫ uHomSeq[0].tp = da ≫ A := arrApp_tp ..
  let heq : gfa = uHomSeq[0].var A := eq_of_tp_constUnit da gfa_tp (uHomSeq[0].var_tp A)
  let body := (uHomSeq.idIntro 0).refl gfa gfa_tp
  let hbody : body ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id gfa (uHomSeq[0].var A) gfa_tp (uHomSeq[0].var_tp A) :=
    ((uHomSeq.idIntro 0).refl_tp gfa gfa_tp).trans (id_congr_right gfa_tp (uHomSeq[0].var_tp A) heq)
  (uHomSeq.polyPi 0 0).lam _ body hbody

lemma secUnitInt_tp : secUnitInt ≫ uHomSeq[0].tp = isSecTy fUnitInt fUnitInt_tp gIntUnit gIntUnit_tp :=
  (uHomSeq.polyPi 0 0).lam_tp ..

/-- Closed witness of `isSecTy gIntUnit fUnitInt` (`∀ b : intGrpd, Id (f (g b)) b`). -/
def secIntUnit : Γ₀.1 ⟶ uHomSeq[0].Tm :=
  let A := constTy unitGrpd
  let B := constTy intGrpd
  let db := uHomSeq[0].disp B
  let gb := arrApp (db ≫ gIntUnit)
    ((Category.assoc _ _ _).trans ((congrArg (db ≫ ·) gIntUnit_tp).trans (arrTy_comp db B A)))
    (uHomSeq[0].var B) (uHomSeq[0].var_tp B)
  let fgb := arrApp (db ≫ fUnitInt)
    ((Category.assoc _ _ _).trans ((congrArg (db ≫ ·) fUnitInt_tp).trans (arrTy_comp db A B)))
    gb (arrApp_tp ..)
  let fgb_tp : fgb ≫ uHomSeq[0].tp = db ≫ B := arrApp_tp ..
  let p := path_of_tp_constInt db fgb_tp (uHomSeq[0].var_tp B)
  (uHomSeq.polyPi 0 0).lam _ p.1 p.2

lemma secIntUnit_tp : secIntUnit ≫ uHomSeq[0].tp = isSecTy gIntUnit gIntUnit_tp fUnitInt fUnitInt_tp :=
  (uHomSeq.polyPi 0 0).lam_tp ..

/-! ### Syntactic expressions and `Interpretation.ofType` bridge -/

def isSetExpr {χ : Type*} (eA : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let eA₁ := eA.subst wk
  let eA₂ := eA₁.subst wk
  let eId := SynthLean.Expr.Id eA₂ (.bvar 1) (.bvar 0)
  let eId₁ := eId.subst wk
  let eId₂ := eId₁.subst wk
  .pi 0 0 eA (.pi 0 0 eA₁ (.pi 0 0 eId (.pi 0 0 eId₁ (.Id eId₂ (.bvar 1) (.bvar 0)))))

def arrExpr {χ : Type*} (eA eB : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 0 0 eA (eB.subst SynthLean.Expr.wk)

def isSecExpr {χ : Type*} (eA eB ef eg : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let eA₁ := eA.subst wk
  let eB₁ := eB.subst wk
  let efa := SynthLean.Expr.app 0 (eB₁.subst wk) (ef.subst wk) (.bvar 0)
  let egfa := SynthLean.Expr.app 0 (eA₁.subst wk) (eg.subst wk) efa
  .pi 0 0 eA (.Id eA₁ egfa (.bvar 0))

def equivExpr {χ : Type*} (eA eB : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let eAB := arrExpr eA eB
  let eBA := arrExpr eB eA
  let eBA₁ := eBA.subst wk
  let eBA₂ := eBA₁.subst wk
  let eA₃ := ((eA.subst wk).subst wk).subst wk
  let eB₃ := ((eB.subst wk).subst wk).subst wk
  let eS₁ := isSecExpr eA₃ eB₃ (.bvar 2) (.bvar 1)
  let eS₂ := isSecExpr eB₃ eA₃ (.bvar 0) (.bvar 2)
  .sigma 0 0 eAB (.sigma 0 0 eBA₁ (.sigma 0 0 eBA₂ (.sigma 0 0 eS₁ (eS₂.subst wk))))

def setUvInvExpr (χ : Type*) : SynthLean.Expr χ :=
  let eA : SynthLean.Expr χ := .el (.bvar 1)
  let eB : SynthLean.Expr χ := .el (.bvar 0)
  let eSetA := isSetExpr eA
  let eSetB := (isSetExpr eB).subst SynthLean.Expr.wk
  let eEq := ((equivExpr eA eB).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk
  let eId := SynthLean.Expr.Id (.univ 0) (.bvar 4) (.bvar 3)
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0)
    (.pi 0 1 eSetA (.pi 0 1 eSetB (.pi 0 1 eEq eId))))

lemma bvar_zero_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {l : Nat} (llen : l < uHomSeq.length + 1) {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
  exact ⟨⟨rfl, trivial⟩, rfl⟩

lemma bvar_succ_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) {l'len : l' < uHomSeq.length + 1}
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) {i : Nat} {t : Γ.1 ⟶ uHomSeq[l'].Tm}
    (ht : t ∈ I.ofTerm Γ l' (.bvar i) l'len) :
    uHomSeq[l].disp A ≫ t ∈ I.ofTerm (Γ.snoc llen A) l' (.bvar (i + 1)) l'len :=
  I.mem_ofTerm_wk llen (X := A) ht

lemma isSetTy_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[0].Ty} {eA : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) :
    isSetTy A ∈ I.ofType Γ 0 (isSetExpr eA) := by
  let Γa := Γ.snoc (by get_elem_tactic) A
  let da := uHomSeq[0].disp A
  let Aa : Γa.1 ⟶ uHomSeq[0].Ty := da ≫ A
  let Γb := Γa.snoc (by get_elem_tactic) Aa
  let db := uHomSeq[0].disp Aa
  let Ab : Γb.1 ⟶ uHomSeq[0].Ty := db ≫ Aa
  let a_b : Γb.1 ⟶ uHomSeq[0].Tm := db ≫ uHomSeq[0].var A
  let b_b : Γb.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Aa
  let a_b_tp : a_b ≫ uHomSeq[0].tp = Ab := (Category.assoc _ _ _).trans (congrArg (db ≫ ·) (uHomSeq[0].var_tp A))
  let b_b_tp : b_b ≫ uHomSeq[0].tp = Ab := uHomSeq[0].var_tp Aa
  let Idab : Γb.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id a_b b_b a_b_tp b_b_tp
  let Γp := Γb.snoc (by get_elem_tactic) Idab
  let dp := uHomSeq[0].disp Idab
  let Idab_p : Γp.1 ⟶ uHomSeq[0].Ty := dp ≫ Idab
  let Γq := Γp.snoc (by get_elem_tactic) Idab_p
  let dq := uHomSeq[0].disp Idab_p
  let Idab_q : Γq.1 ⟶ uHomSeq[0].Ty := dq ≫ Idab_p
  let p_q : Γq.1 ⟶ uHomSeq[0].Tm := dq ≫ uHomSeq[0].var Idab
  let q_q : Γq.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idab_p
  let p_q_tp : p_q ≫ uHomSeq[0].tp = Idab_q := (Category.assoc _ _ _).trans (congrArg (dq ≫ ·) (uHomSeq[0].var_tp Idab))
  let q_q_tp : q_q ≫ uHomSeq[0].tp = Idab_q := uHomSeq[0].var_tp Idab_p
  let Idpq : Γq.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id p_q q_q p_q_tp q_q_tp
  have hAa := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := A) hA
  have hAb := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Aa) hAa
  have ha := bvar_succ_mem I (by get_elem_tactic) Aa (bvar_zero_mem I (by get_elem_tactic) A)
  have hb := bvar_zero_mem I (by get_elem_tactic) Aa
  have hIdab : Idab ∈ I.ofType Γb 0 (.Id ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 1) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨Ab, hAb, a_b, ha, b_b, hb, a_b_tp, b_b_tp, rfl⟩
  have hIdab_p := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idab) hIdab
  have hIdab_q := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idab_p) hIdab_p
  have hp := bvar_succ_mem I (by get_elem_tactic) Idab_p (bvar_zero_mem I (by get_elem_tactic) Idab)
  have hq := bvar_zero_mem I (by get_elem_tactic) Idab_p
  have hIdpq : Idpq ∈ I.ofType Γq 0 _ :=
    I.mem_ofType_Id.2 ⟨Idab_q, hIdab_q, p_q, hp, q_q, hq, p_q_tp, q_q_tp, rfl⟩
  have hT₃ : (uHomSeq.polyPi 0 0).Pi Idpq ∈ I.ofType Γp 0 _ :=
    I.mem_ofType_pi.2 ⟨rfl, Idab_p, hIdab_p, Idpq, hIdpq, rfl⟩
  have hT₂ : (uHomSeq.polyPi 0 0).Pi ((uHomSeq.polyPi 0 0).Pi Idpq) ∈ I.ofType Γb 0 _ :=
    I.mem_ofType_pi.2 ⟨rfl, Idab, hIdab, _, hT₃, rfl⟩
  have hT₁ : (uHomSeq.polyPi 0 0).Pi ((uHomSeq.polyPi 0 0).Pi ((uHomSeq.polyPi 0 0).Pi Idpq)) ∈ I.ofType Γa 0 _ :=
    I.mem_ofType_pi.2 ⟨rfl, Aa, hAa, _, hT₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A, hA, _, hT₁, rfl⟩

lemma arrTy_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eA eB : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) (hB : B ∈ I.ofType Γ 0 eB) :
    arrTy A B ∈ I.ofType Γ 0 (arrExpr eA eB) :=
  I.mem_ofType_pi.2 ⟨rfl, A, hA, uHomSeq[0].disp A ≫ B,
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := A) hB, rfl⟩

lemma arrApp_mem_ofTerm {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eB ef ea : SynthLean.Expr χ}
    {f a : Γ.1 ⟶ uHomSeq[0].Tm}
    (hf_tp : f ≫ uHomSeq[0].tp = arrTy A B) (ha_tp : a ≫ uHomSeq[0].tp = A)
    (hB : B ∈ I.ofType Γ 0 eB) (hf : f ∈ I.ofTerm Γ 0 ef) (ha : a ∈ I.ofTerm Γ 0 ea) :
    arrApp f hf_tp a ha_tp ∈ I.ofTerm Γ 0 (.app 0 (eB.subst SynthLean.Expr.wk) ef ea) :=
  I.mem_ofTerm_app.2 ⟨by get_elem_tactic, f, hf, a, ha, A, ha_tp, uHomSeq[0].disp A ≫ B,
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := A) hB, hf_tp, rfl⟩

lemma isSecTy_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eA eB ef eg : SynthLean.Expr χ}
    {f g : Γ.1 ⟶ uHomSeq[0].Tm}
    (hf_tp : f ≫ uHomSeq[0].tp = arrTy A B) (hg_tp : g ≫ uHomSeq[0].tp = arrTy B A)
    (hA : A ∈ I.ofType Γ 0 eA) (hB : B ∈ I.ofType Γ 0 eB)
    (hf : f ∈ I.ofTerm Γ 0 ef) (hg : g ∈ I.ofTerm Γ 0 eg) :
    isSecTy f hf_tp g hg_tp ∈ I.ofType Γ 0 (isSecExpr eA eB ef eg) := by
  let Γa := Γ.snoc (by get_elem_tactic) A
  let da := uHomSeq[0].disp A
  have hAa := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := A) hA
  have hBa := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := A) hB
  have hfa_f := I.mem_ofTerm_wk (l' := 0) (by get_elem_tactic) (X := A) hf
  have hga_g := I.mem_ofTerm_wk (l' := 0) (by get_elem_tactic) (X := A) hg
  have hva := bvar_zero_mem I (by get_elem_tactic) A
  have hfa := arrApp_mem_ofTerm I (eB := eB.subst SynthLean.Expr.wk)
    ((Category.assoc _ _ _).trans ((congrArg (da ≫ ·) hf_tp).trans (arrTy_comp da A B)))
    (uHomSeq[0].var_tp A) hBa hfa_f hva
  have hgfa := arrApp_mem_ofTerm I (eB := eA.subst SynthLean.Expr.wk)
    ((Category.assoc _ _ _).trans ((congrArg (da ≫ ·) hg_tp).trans (arrTy_comp da B A)))
    (arrApp_tp ..) hAa hga_g hfa
  exact I.mem_ofType_pi.2 ⟨rfl, A, hA, _,
    I.mem_ofType_Id.2 ⟨da ≫ A, hAa, _, hgfa, uHomSeq[0].var A, hva, arrApp_tp .., uHomSeq[0].var_tp A, rfl⟩, rfl⟩

lemma equivS₁_S₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eA eB : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) (hB : B ∈ I.ofType Γ 0 eB) :
    let AB := arrTy A B
    let BA := arrTy B A
    let Γf := Γ.snoc (by get_elem_tactic) AB
    let BAf : Γf.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp AB ≫ BA
    let Γg := Γf.snoc (by get_elem_tactic) BAf
    let BAg : Γg.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp BAf ≫ BAf
    let Γh := Γg.snoc (by get_elem_tactic) BAg
    let eA3 := ((eA.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk
    let eB3 := ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk
    equivS₁ A B ∈ I.ofType Γh 0 (isSecExpr eA3 eB3 (.bvar 2) (.bvar 1)) ∧
    equivS₂ A B ∈ I.ofType Γh 0 (isSecExpr eB3 eA3 (.bvar 0) (.bvar 2)) := by
  intro AB BA Γf BAf Γg BAg Γh eA3 eB3
  let df := uHomSeq[0].disp AB
  let dg := uHomSeq[0].disp BAf
  let dh := uHomSeq[0].disp BAg
  let σh := dh ≫ dg ≫ df
  have hAf := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := AB) hA
  have hAg := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := BAf) hAf
  have hAh : σh ≫ A ∈ I.ofType Γh 0 eA3 := by
    have heq : σh ≫ A = dh ≫ dg ≫ df ≫ A :=
      (Category.assoc dh (dg ≫ df) A).trans (congrArg (dh ≫ ·) (Category.assoc dg df A))
    rw [heq]
    exact I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := BAg) hAg
  have hBf := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := AB) hB
  have hBg := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := BAf) hBf
  have hBh : σh ≫ B ∈ I.ofType Γh 0 eB3 := by
    have heq : σh ≫ B = dh ≫ dg ≫ df ≫ B :=
      (Category.assoc dh (dg ≫ df) B).trans (congrArg (dh ≫ ·) (Category.assoc dg df B))
    rw [heq]
    exact I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := BAg) hBg
  have hf_f := bvar_zero_mem I (by get_elem_tactic) AB
  have hf_g := bvar_succ_mem I (by get_elem_tactic) BAf hf_f
  have hf_h : (dh ≫ dg) ≫ uHomSeq[0].var AB ∈ I.ofTerm Γh 0 (.bvar 2) := by
    have heq : (dh ≫ dg) ≫ uHomSeq[0].var AB = dh ≫ dg ≫ uHomSeq[0].var AB := Category.assoc dh dg _
    rw [heq]
    exact bvar_succ_mem I (by get_elem_tactic) BAg hf_g
  have hg_h : dh ≫ uHomSeq[0].var BAf ∈ I.ofTerm Γh 0 (.bvar 1) :=
    bvar_succ_mem I (by get_elem_tactic) BAg (bvar_zero_mem I (by get_elem_tactic) BAf)
  have hh_h : uHomSeq[0].var BAg ∈ I.ofTerm Γh 0 (.bvar 0) :=
    bvar_zero_mem I (by get_elem_tactic) BAg
  let f_h_tp : ((dh ≫ dg) ≫ uHomSeq[0].var AB) ≫ uHomSeq[0].tp = arrTy (σh ≫ A) (σh ≫ B) :=
    (Category.assoc _ _ _).trans
      ((congrArg ((dh ≫ dg) ≫ ·) (uHomSeq[0].var_tp AB)).trans
        ((Category.assoc (dh ≫ dg) df AB).symm.trans
          ((congrArg (· ≫ AB) (Category.assoc dh dg df)).trans (arrTy_comp σh A B))))
  let g_h_tp : (dh ≫ uHomSeq[0].var BAf) ≫ uHomSeq[0].tp = arrTy (σh ≫ B) (σh ≫ A) :=
    (Category.assoc _ _ _).trans
      ((congrArg (dh ≫ ·) (uHomSeq[0].var_tp BAf)).trans
        ((Category.assoc dh dg BAf).symm.trans
          ((Category.assoc (dh ≫ dg) df BA).symm.trans
            ((congrArg (· ≫ BA) (Category.assoc dh dg df)).trans (arrTy_comp σh B A)))))
  let h_h_tp : uHomSeq[0].var BAg ≫ uHomSeq[0].tp = arrTy (σh ≫ B) (σh ≫ A) :=
    (uHomSeq[0].var_tp BAg).trans
      ((Category.assoc dh dg BAf).symm.trans
        ((Category.assoc (dh ≫ dg) df BA).symm.trans
          ((congrArg (· ≫ BA) (Category.assoc dh dg df)).trans (arrTy_comp σh B A))))
  exact ⟨isSecTy_mem_ofType I f_h_tp g_h_tp hAh hBh hf_h hg_h,
         isSecTy_mem_ofType I h_h_tp f_h_tp hBh hAh hh_h hf_h⟩

lemma equivTy_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {A B : Γ.1 ⟶ uHomSeq[0].Ty} {eA eB : SynthLean.Expr χ}
    (hA : A ∈ I.ofType Γ 0 eA) (hB : B ∈ I.ofType Γ 0 eB) :
    equivTy A B ∈ I.ofType Γ 0 (equivExpr eA eB) := by
  let AB := arrTy A B
  let BA := arrTy B A
  let Γf := Γ.snoc (by get_elem_tactic) AB
  let BAf : Γf.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp AB ≫ BA
  let Γg := Γf.snoc (by get_elem_tactic) BAf
  let BAg : Γg.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp BAf ≫ BAf
  have hAB := arrTy_mem_ofType I hA hB
  have hBA := arrTy_mem_ofType I hB hA
  have hBAf := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := AB) hBA
  have hBAg := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := BAf) hBAf
  obtain ⟨hS₁, hS₂⟩ := equivS₁_S₂_mem_ofType I hA hB
  have hS₂' := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := equivS₁ A B) hS₂
  refine I.mem_ofType_sigma.2 ⟨rfl, AB, hAB, equivSig₁ A B, ?_, rfl⟩
  refine I.mem_ofType_sigma.2 ⟨rfl, BAf, hBAf, equivSig₂ A B, ?_, rfl⟩
  refine I.mem_ofType_sigma.2 ⟨rfl, BAg, hBAg, equivSig₃ A B, ?_, rfl⟩
  exact I.mem_ofType_sigma.2 ⟨rfl, equivS₁ A B, hS₁, uHomSeq[0].disp (equivS₁ A B) ≫ equivS₂ A B, hS₂', rfl⟩

/-! ### Semantic type `SetUvInvT₀` and refutation `no_setUvInv_witness` -/

def U₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₀.1
def Γ₁ : uHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) U₀
def d₁ : Γ₁.1 ⟶ Γ₀.1 := uHomSeq[1].disp U₀
def U₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := d₁ ≫ U₀
def Γ₂ : uHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) U₁
def d₂ : Γ₂.1 ⟶ Γ₁.1 := uHomSeq[1].disp U₁
def vA₂ : Γ₂.1 ⟶ uHomSeq[1].Tm := d₂ ≫ uHomSeq[1].var U₀
def vB₂ : Γ₂.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var U₁

lemma comp_wkU {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ (uHomSeq.homSucc 0).wkU Γ = (uHomSeq.homSucc 0).wkU Δ := by
  dsimp only [UHom.wkU]
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (isTerminal.hom_ext _ _)

lemma vA₂_tp : vA₂ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₂.1 :=
  (Category.assoc _ _ _).trans
    ((congrArg (d₂ ≫ ·) (uHomSeq[1].var_tp U₀)).trans
      ((Category.assoc d₂ d₁ U₀).symm.trans (comp_wkU (d₂ ≫ d₁))))

lemma vB₂_tp : vB₂ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₂.1 :=
  (uHomSeq[1].var_tp U₁).trans
    ((Category.assoc d₂ d₁ U₀).symm.trans (comp_wkU (d₂ ≫ d₁)))

def A₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (i := 0) (by decide) vA₂ vA₂_tp
def B₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (i := 0) (by decide) vB₂ vB₂_tp
def isSetA₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := isSetTy A₂
def Γ₃ : uHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) isSetA₂
def d₃ : Γ₃.1 ⟶ Γ₂.1 := uHomSeq[0].disp isSetA₂
def isSetB₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := d₃ ≫ isSetTy B₂
def Γ₄ : uHomSeq.CObj := Γ₃.snoc (by get_elem_tactic) isSetB₃
def d₄ : Γ₄.1 ⟶ Γ₃.1 := uHomSeq[0].disp isSetB₃
def equiv₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := d₄ ≫ d₃ ≫ equivTy A₂ B₂
def Γ₅ : uHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) equiv₄
def d₅ : Γ₅.1 ⟶ Γ₄.1 := uHomSeq[0].disp equiv₄

lemma vA₅_tp : (d₅ ≫ d₄ ≫ d₃ ≫ vA₂) ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₅.1 :=
  (Category.assoc _ _ _).trans ((congrArg (d₅ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (d₄ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (d₃ ≫ ·) vA₂_tp).trans (comp_wkU d₃)))).trans
      (comp_wkU d₄)))).trans (comp_wkU d₅))

lemma vB₅_tp : (d₅ ≫ d₄ ≫ d₃ ≫ vB₂) ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₅.1 :=
  (Category.assoc _ _ _).trans ((congrArg (d₅ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (d₄ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (d₃ ≫ ·) vB₂_tp).trans (comp_wkU d₃)))).trans
      (comp_wkU d₄)))).trans (comp_wkU d₅))

def IdAB₅ : Γ₅.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.idIntro 1).Id (d₅ ≫ d₄ ≫ d₃ ≫ vA₂) (d₅ ≫ d₄ ≫ d₃ ≫ vB₂) vA₅_tp vB₅_tp

def SetUvInvT₄ : Γ₄.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 0 1).Pi IdAB₅
def SetUvInvT₃ : Γ₃.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 0 1).Pi SetUvInvT₄
def SetUvInvT₂ : Γ₂.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 0 1).Pi SetUvInvT₃
def SetUvInvT₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 1).Pi SetUvInvT₂
def SetUvInvT₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 1).Pi SetUvInvT₁

theorem SetUvInvT₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    SetUvInvT₀ ∈ I.ofType Γ₀ 1 (setUvInvExpr χ) := by
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hU₁ : U₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨by decide, (comp_wkU d₁).symm⟩
  have hvA₁ : uHomSeq[1].var U₀ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := bvar_zero_mem I (by get_elem_tactic) U₀
  have hvA₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := bvar_succ_mem I (by get_elem_tactic) U₁ hvA₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := bvar_zero_mem I (by get_elem_tactic) U₁
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := I.mem_ofType_el.2 ⟨by decide, vA₂, hvA₂, vA₂_tp, rfl⟩
  have hB₂ : B₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 0)) := I.mem_ofType_el.2 ⟨by decide, vB₂, hvB₂, vB₂_tp, rfl⟩
  have hSetA₂ : isSetA₂ ∈ I.ofType Γ₂ 0 (isSetExpr (.el (.bvar 1))) := isSetTy_mem_ofType I hA₂
  have hSetB₂ : isSetTy B₂ ∈ I.ofType Γ₂ 0 (isSetExpr (.el (.bvar 0))) := isSetTy_mem_ofType I hB₂
  have hSetB₃ : isSetB₃ ∈ I.ofType Γ₃ 0 ((isSetExpr (.el (.bvar 0))).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := isSetA₂) hSetB₂
  have hEq₂ : equivTy A₂ B₂ ∈ I.ofType Γ₂ 0 (equivExpr (.el (.bvar 1)) (.el (.bvar 0))) :=
    equivTy_mem_ofType I hA₂ hB₂
  have hEq₃ := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := isSetA₂) hEq₂
  have hEq₄ : equiv₄ ∈ I.ofType Γ₄ 0 (((equivExpr (.el (.bvar 1)) (.el (.bvar 0))).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := isSetB₃) hEq₃
  have hvA₅ : d₅ ≫ d₄ ≫ d₃ ≫ vA₂ ∈ I.ofTerm Γ₅ 1 (.bvar 4) :=
    bvar_succ_mem I (by get_elem_tactic) equiv₄
      (bvar_succ_mem I (by get_elem_tactic) isSetB₃
        (bvar_succ_mem I (by get_elem_tactic) isSetA₂ hvA₂))
  have hvB₅ : d₅ ≫ d₄ ≫ d₃ ≫ vB₂ ∈ I.ofTerm Γ₅ 1 (.bvar 3) :=
    bvar_succ_mem I (by get_elem_tactic) equiv₄
      (bvar_succ_mem I (by get_elem_tactic) isSetB₃
        (bvar_succ_mem I (by get_elem_tactic) isSetA₂ hvB₂))
  have hU₅ : (uHomSeq.homSucc 0).wkU Γ₅.1 ∈ I.ofType Γ₅ 1 (.univ 0) :=
    I.mem_ofType_univ.2 ⟨by decide, rfl⟩
  have hId₅ : IdAB₅ ∈ I.ofType Γ₅ 1 (.Id (.univ 0) (.bvar 4) (.bvar 3)) :=
    I.mem_ofType_Id.2 ⟨_, hU₅, _, hvA₅, _, hvB₅, vA₅_tp, vB₅_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, SetUvInvT₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, SetUvInvT₂, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, isSetA₂, hSetA₂, SetUvInvT₃, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, isSetB₃, hSetB₃, SetUvInvT₄, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, equiv₄, hEq₄, IdAB₅, hId₅, rfl⟩

/-- Auxiliary interpretation with 4 axioms (`unitGrpd`, `intGrpd`, `fUnitInt`, `gIntUnit`)
used to compute semantic substitutions via `Interpretation.mem_ofType_ofTerm_subst`. -/
def refuteInterp : Interpretation Nat uHomSeq where
  ax := fun
    | 0, 1, _ => some (constCode unitGrpd)
    | 1, 1, _ => some (constCode intGrpd)
    | 2, 0, _ => some fUnitInt
    | 3, 0, _ => some gIntUnit
    | _, _, _ => none

lemma ax_mem_refute {c l} (llen : l < uHomSeq.length + 1) {A : SynthLean.Expr Nat}
    {t : Γ₀.1 ⟶ uHomSeq[l].Tm} (h : refuteInterp.ax c l = some t) :
    t ∈ refuteInterp.ofTerm Γ₀ l (.ax c A) llen :=
  refuteInterp.mem_ofTerm_ax.2 ⟨t, h, by
    have ht : isTerminal.from Γ₀.1 = 𝟙 Γ₀.1 := isTerminal.hom_ext _ _
    exact (Category.id_comp t).symm.trans (congrArg (· ≫ t) ht.symm)⟩

def CSb_sec_of_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {l : Nat} (llen : l < uHomSeq.length + 1)
    (A : Γ.1 ⟶ uHomSeq[l].Ty) (t : Γ.1 ⟶ uHomSeq[l].Tm) (ht : t ≫ uHomSeq[l].tp = A)
    (e : SynthLean.Expr χ) (hm : t ∈ I.ofTerm Γ l e llen) :
    Σ' h : I.CSb Γ (Γ.snoc llen A) (uHomSeq[l].sec A t ht) true,
      h.toSb = SynthLean.Expr.snoc SynthLean.Expr.bvar e := by
  let h := Interpretation.CSb.snoc (Interpretation.CSb.id (I := I) Γ true)
    llen A e (ht.trans (Category.id_comp _).symm) hm
  have heq : uHomSeq[l].substCons (𝟙 Γ.1) A t (ht.trans (Category.id_comp _).symm) = uHomSeq[l].sec A t ht := by
    apply (uHomSeq[l].disp_pullback A).hom_ext
    · exact (substCons_var uHomSeq[l] (𝟙 Γ.1) A t _).trans (sec_var uHomSeq[l] A t ht).symm
    · exact (substCons_disp uHomSeq[l] (𝟙 Γ.1) A t _).trans (sec_disp uHomSeq[l] A t ht).symm
  exact ⟨heq ▸ h, by cases heq; rfl⟩

lemma substCons_eq_sec_comp_substWk {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ uHomSeq[0].Ty) (t : Δ ⟶ uHomSeq[0].Tm) (ht : t ≫ uHomSeq[0].tp = σ ≫ A) :
    uHomSeq[0].substCons σ A t ht =
      uHomSeq[0].sec (σ ≫ A) t ht ≫ uHomSeq[0].substWk σ A (σ ≫ A) rfl := by
  apply (uHomSeq[0].disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, substCons_var]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp, substCons_disp]

lemma sec_comp_substWk_disp {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ uHomSeq[0].Ty) (t : Δ ⟶ uHomSeq[0].Tm) (ht : t ≫ uHomSeq[0].tp = σ ≫ A)
    (B : Γ ⟶ uHomSeq[0].Ty) :
    σ ≫ B = uHomSeq[0].sec (σ ≫ A) t ht ≫ (uHomSeq[0].substWk σ A (σ ≫ A) rfl ≫ (uHomSeq[0].disp A ≫ B)) := by
  rw [← Category.assoc, ← Category.assoc, Category.assoc (uHomSeq[0].sec ..), substWk_disp,
    ← Category.assoc, sec_disp, Category.id_comp]

/-- Closed witness of `equivTy (constTy unitGrpd) (constTy intGrpd)`. -/
def equivUnitInt : Γ₀.1 ⟶ U.{0, 4}.Tm := by
  let A := constTy unitGrpd
  let B := constTy intGrpd
  let AB := arrTy A B
  let BA := arrTy B A
  let Γf := Γ₀.snoc (by get_elem_tactic) AB
  let df := uHomSeq[0].disp AB
  let BAf : Γf.1 ⟶ uHomSeq[0].Ty := df ≫ BA
  let Γg := Γf.snoc (by get_elem_tactic) BAf
  let dg := uHomSeq[0].disp BAf
  let BAg : Γg.1 ⟶ uHomSeq[0].Ty := dg ≫ BAf
  let Γh := Γg.snoc (by get_elem_tactic) BAg
  let S₁ := equivS₁ A B
  let S₂ := equivS₂ A B
  let Sig₃ := equivSig₃ A B
  let Sig₂ := equivSig₂ A B
  let Sig₁ := equivSig₁ A B
  -- Build section `σfgh : Γ₀ ⟶ Γh` picking `(fUnitInt, gIntUnit, gIntUnit)`
  let secF : Γ₀.1 ⟶ Γf.1 := uHomSeq[0].sec AB fUnitInt fUnitInt_tp
  have hgf_tp : gIntUnit ≫ uHomSeq[0].tp = secF ≫ BAf :=
    gIntUnit_tp.trans ((Category.id_comp BA).symm.trans
      ((congrArg (· ≫ BA) (sec_disp uHomSeq[0] AB fUnitInt fUnitInt_tp).symm).trans (Category.assoc _ _ _)))
  let secG : Γ₀.1 ⟶ Γg.1 := uHomSeq[0].substCons secF BAf gIntUnit hgf_tp
  have hhg_tp : gIntUnit ≫ uHomSeq[0].tp = secG ≫ BAg :=
    hgf_tp.trans ((congrArg (· ≫ BAf) (substCons_disp uHomSeq[0] secF BAf gIntUnit hgf_tp).symm).trans
      (Category.assoc _ _ _))
  let secH : Γ₀.1 ⟶ Γh.1 := uHomSeq[0].substCons secG BAg gIntUnit hhg_tp
  -- Use `refuteInterp` + `CSb.snoc` to identify `secH ≫ S₁` and `secH ≫ S₂`
  let eU : SynthLean.Expr Nat := .el (.ax 0 (.univ 0))
  let eI : SynthLean.Expr Nat := .el (.ax 1 (.univ 0))
  let eF : SynthLean.Expr Nat := .ax 2 (arrExpr eU eI)
  let eG : SynthLean.Expr Nat := .ax 3 (arrExpr eI eU)
  have hU_mem : constCode unitGrpd ∈ refuteInterp.ofTerm Γ₀ 1 (.ax 0 (.univ 0)) :=
    ax_mem_refute (by get_elem_tactic) rfl
  have hI_mem : constCode intGrpd ∈ refuteInterp.ofTerm Γ₀ 1 (.ax 1 (.univ 0)) :=
    ax_mem_refute (by get_elem_tactic) rfl
  have hA_mem : A ∈ refuteInterp.ofType Γ₀ 0 eU :=
    refuteInterp.mem_ofType_el.2 ⟨by decide, constCode unitGrpd, hU_mem, constCode_tp unitGrpd, (el_constCode unitGrpd).symm⟩
  have hB_mem : B ∈ refuteInterp.ofType Γ₀ 0 eI :=
    refuteInterp.mem_ofType_el.2 ⟨by decide, constCode intGrpd, hI_mem, constCode_tp intGrpd, (el_constCode intGrpd).symm⟩
  have hF_mem : fUnitInt ∈ refuteInterp.ofTerm Γ₀ 0 eF :=
    ax_mem_refute (by get_elem_tactic) rfl
  have hG_mem : gIntUnit ∈ refuteInterp.ofTerm Γ₀ 0 eG :=
    ax_mem_refute (by get_elem_tactic) rfl
  let hcsbF_pair := CSb_sec_of_mem refuteInterp (l := 0) (by decide) AB fUnitInt fUnitInt_tp eF hF_mem
  let hcsbG : refuteInterp.CSb Γ₀ Γg secG true :=
    Interpretation.CSb.snoc hcsbF_pair.1 (by get_elem_tactic) BAf eG hgf_tp hG_mem
  let hcsbH : refuteInterp.CSb Γ₀ Γh secH true :=
    Interpretation.CSb.snoc hcsbG (by get_elem_tactic) BAg eG hhg_tp hG_mem
  have hcsbH_toSb : hcsbH.toSb = SynthLean.Expr.snoc (SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar eF) eG) eG :=
    (Interpretation.CSb.snoc_toSb ..).trans
      (congrArg (fun σ => SynthLean.Expr.snoc σ eG)
        ((Interpretation.CSb.snoc_toSb ..).trans
          (congrArg (fun σ => SynthLean.Expr.snoc σ eG) hcsbF_pair.2)))
  -- `S₁` and `S₂` membership over `Γh`
  obtain ⟨hS₁_h, hS₂_h⟩ := equivS₁_S₂_mem_ofType refuteInterp hA_mem hB_mem
  have hS₁_eq : secH ≫ S₁ = isSecTy fUnitInt fUnitInt_tp gIntUnit gIntUnit_tp := by
    have h1 := (refuteInterp.mem_ofType_ofTerm_subst (by get_elem_tactic) hcsbH hcsbH_toSb).1 hS₁_h
    have h2 := isSecTy_mem_ofType refuteInterp fUnitInt_tp gIntUnit_tp hA_mem hB_mem hF_mem hG_mem
    have he : (isSecExpr (((eU.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (((eI.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (.bvar 2) (.bvar 1)).subst (SynthLean.Expr.snoc (SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar eF) eG) eG) =
        isSecExpr eU eI eF eG := by
      simp only [isSecExpr, arrExpr, eU, eI, eF, eG,
        SynthLean.Expr.subst, SynthLean.Expr.up_eq_snoc, SynthLean.Expr.wk, SynthLean.Expr.snoc,
        SynthLean.Expr.ofRen, SynthLean.Expr.comp, Function.comp_apply]
    exact Part.mem_unique (he ▸ h1) h2
  have hS₂_eq : secH ≫ S₂ = isSecTy gIntUnit gIntUnit_tp fUnitInt fUnitInt_tp := by
    have h1 := (refuteInterp.mem_ofType_ofTerm_subst (by get_elem_tactic) hcsbH hcsbH_toSb).1 hS₂_h
    have h2 := isSecTy_mem_ofType refuteInterp gIntUnit_tp fUnitInt_tp hB_mem hA_mem hG_mem hF_mem
    have he : (isSecExpr (((eI.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (((eU.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (.bvar 0) (.bvar 2)).subst (SynthLean.Expr.snoc (SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar eF) eG) eG) =
        isSecExpr eI eU eG eF := by
      simp only [isSecExpr, arrExpr, eU, eI, eF, eG,
        SynthLean.Expr.subst, SynthLean.Expr.up_eq_snoc, SynthLean.Expr.wk, SynthLean.Expr.snoc,
        SynthLean.Expr.ofRen, SynthLean.Expr.comp, Function.comp_apply]
    exact Part.mem_unique (he ▸ h1) h2
  -- Pack `(secUnitInt, secIntUnit)` into `secH ≫ Sig₃`, then pack `gIntUnit`, `gIntUnit`, `fUnitInt`
  have hs1_tp : secUnitInt ≫ uHomSeq[0].tp = secH ≫ S₁ := secUnitInt_tp.trans hS₁_eq.symm
  have hs2_tp : secIntUnit ≫ uHomSeq[0].tp =
      uHomSeq[0].sec (secH ≫ S₁) secUnitInt hs1_tp ≫
        (uHomSeq[0].substWk secH S₁ (secH ≫ S₁) rfl ≫ (uHomSeq[0].disp S₁ ≫ S₂)) :=
    secIntUnit_tp.trans (hS₂_eq.symm.trans (sec_comp_substWk_disp secH S₁ secUnitInt hs1_tp S₂))
  let pSig := uHomSeq.polySig 0 0 (by decide) (by decide)
  let p₃ := pSig.pair (uHomSeq[0].substWk secH S₁ (secH ≫ S₁) rfl ≫ (uHomSeq[0].disp S₁ ≫ S₂))
    secUnitInt hs1_tp secIntUnit hs2_tp
  have hp₃_tp : p₃ ≫ uHomSeq[0].tp = secH ≫ Sig₃ :=
    (pSig.pair_tp ..).trans (pSig.Sig_comp secH S₁ rfl _)
  have hp₃_tp' : p₃ ≫ uHomSeq[0].tp =
      uHomSeq[0].sec (secG ≫ BAg) gIntUnit hhg_tp ≫ (uHomSeq[0].substWk secG BAg (secG ≫ BAg) rfl ≫ Sig₃) :=
    hp₃_tp.trans ((congrArg (· ≫ Sig₃) (substCons_eq_sec_comp_substWk secG BAg gIntUnit hhg_tp)).trans
      (Category.assoc _ _ _))
  let p₂ := pSig.pair (uHomSeq[0].substWk secG BAg (secG ≫ BAg) rfl ≫ Sig₃)
    gIntUnit hhg_tp p₃ hp₃_tp'
  have hp₂_tp : p₂ ≫ uHomSeq[0].tp = secG ≫ Sig₂ :=
    (pSig.pair_tp ..).trans (pSig.Sig_comp secG BAg rfl Sig₃)
  have hp₂_tp' : p₂ ≫ uHomSeq[0].tp =
      uHomSeq[0].sec (secF ≫ BAf) gIntUnit hgf_tp ≫ (uHomSeq[0].substWk secF BAf (secF ≫ BAf) rfl ≫ Sig₂) :=
    hp₂_tp.trans ((congrArg (· ≫ Sig₂) (substCons_eq_sec_comp_substWk secF BAf gIntUnit hgf_tp)).trans
      (Category.assoc _ _ _))
  let p₁ := pSig.pair (uHomSeq[0].substWk secF BAf (secF ≫ BAf) rfl ≫ Sig₂)
    gIntUnit hgf_tp p₂ hp₂_tp'
  have hp₁_tp : p₁ ≫ uHomSeq[0].tp = secF ≫ Sig₁ :=
    (pSig.pair_tp ..).trans (pSig.Sig_comp secF BAf rfl Sig₂)
  exact pSig.pair Sig₁ fUnitInt fUnitInt_tp p₁ hp₁_tp

lemma equivUnitInt_tp :
    equivUnitInt ≫ uHomSeq[0].tp = equivTy (constTy unitGrpd) (constTy intGrpd) :=
  (uHomSeq.polySig 0 0).pair_tp ..

private lemma id1_congr {Γ : Ctx.{4}} {A : Γ ⟶ uHomSeq[1].Ty}
    {a₁ a₂ b₁ b₂ : Γ ⟶ uHomSeq[1].Tm}
    (ha₁ : a₁ ≫ uHomSeq[1].tp = A) (ha₂ : a₂ ≫ uHomSeq[1].tp = A)
    (hb₁ : b₁ ≫ uHomSeq[1].tp = A) (hb₂ : b₂ ≫ uHomSeq[1].tp = A)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (uHomSeq.idIntro 1).Id a₁ b₁ ha₁ hb₁ = (uHomSeq.idIntro 1).Id a₂ b₂ ha₂ hb₂ := by
  subst ha; subst hb; rfl

/-- There is no closed semantic witness of `SetUvInvT₀` in `GroupoidModel.uHomSeq`. -/
theorem no_setUvInv_witness :
    ¬ ∃ w : Γ₀.1 ⟶ uHomSeq[1].Tm, w ≫ uHomSeq[1].tp = SetUvInvT₀ := by
  rintro ⟨w, hw⟩
  -- Un-lambda `w` twice and evaluate at `(constCode unitGrpd, constCode intGrpd)`
  let secA : Γ₀.1 ⟶ Γ₁.1 := uHomSeq[1].sec U₀ (constCode unitGrpd) (constCode_tp unitGrpd)
  have hB_tp : constCode intGrpd ≫ uHomSeq[1].tp = secA ≫ U₁ :=
    (constCode_tp intGrpd).trans ((Category.id_comp U₀).symm.trans
      ((congrArg (· ≫ U₀) (sec_disp uHomSeq[1] U₀ (constCode unitGrpd) (constCode_tp unitGrpd)).symm).trans
        (Category.assoc _ _ _)))
  let σUI : Γ₀.1 ⟶ Γ₂.1 := uHomSeq[1].substCons secA U₁ (constCode intGrpd) hB_tp
  -- Build `CSb` for `σUI` in `refuteInterp` to get `σUI ≫ isSetA₂`, `σUI ≫ isSetTy B₂`, `σUI ≫ equivTy A₂ B₂`
  let eU : SynthLean.Expr Nat := .el (.ax 0 (.univ 0))
  let eI : SynthLean.Expr Nat := .el (.ax 1 (.univ 0))
  have hU_mem : constCode unitGrpd ∈ refuteInterp.ofTerm Γ₀ 1 (.ax 0 (.univ 0)) :=
    ax_mem_refute (by get_elem_tactic) rfl
  have hI_mem : constCode intGrpd ∈ refuteInterp.ofTerm Γ₀ 1 (.ax 1 (.univ 0)) :=
    ax_mem_refute (by get_elem_tactic) rfl
  let ⟨hcsbA, hcsbA_toSb⟩ := CSb_sec_of_mem refuteInterp (l := 1) (by decide) U₀ (constCode unitGrpd) (constCode_tp unitGrpd) (.ax 0 (.univ 0)) hU_mem
  let hcsbUI : refuteInterp.CSb Γ₀ Γ₂ σUI true :=
    Interpretation.CSb.snoc hcsbA (by get_elem_tactic) U₁ (.ax 1 (.univ 0)) hB_tp hI_mem
  have hcsbUI_toSb : hcsbUI.toSb =
      SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar (.ax 0 (.univ 0))) (.ax 1 (.univ 0)) :=
    (Interpretation.CSb.snoc_toSb ..).trans
      (congrArg (fun σ => SynthLean.Expr.snoc σ (.ax 1 (.univ 0))) hcsbA_toSb)
  have hA_mem : constTy unitGrpd ∈ refuteInterp.ofType Γ₀ 0 eU :=
    refuteInterp.mem_ofType_el.2 ⟨by decide, constCode unitGrpd, hU_mem, constCode_tp unitGrpd, (el_constCode unitGrpd).symm⟩
  have hB_mem : constTy intGrpd ∈ refuteInterp.ofType Γ₀ 0 eI :=
    refuteInterp.mem_ofType_el.2 ⟨by decide, constCode intGrpd, hI_mem, constCode_tp intGrpd, (el_constCode intGrpd).symm⟩
  have hvA₂_mem : vA₂ ∈ refuteInterp.ofTerm Γ₂ 1 (.bvar 1) :=
    bvar_succ_mem refuteInterp (by get_elem_tactic) U₁ (bvar_zero_mem refuteInterp (by get_elem_tactic) U₀)
  have hvB₂_mem : vB₂ ∈ refuteInterp.ofTerm Γ₂ 1 (.bvar 0) :=
    bvar_zero_mem refuteInterp (by get_elem_tactic) U₁
  have hA₂_mem : A₂ ∈ refuteInterp.ofType Γ₂ 0 (.el (.bvar 1)) :=
    refuteInterp.mem_ofType_el.2 ⟨by decide, vA₂, hvA₂_mem, vA₂_tp, rfl⟩
  have hB₂_mem : B₂ ∈ refuteInterp.ofType Γ₂ 0 (.el (.bvar 0)) :=
    refuteInterp.mem_ofType_el.2 ⟨by decide, vB₂, hvB₂_mem, vB₂_tp, rfl⟩
  have hσ_setA : σUI ≫ isSetA₂ = isSetTy (constTy unitGrpd) := by
    have h1 := (refuteInterp.mem_ofType_ofTerm_subst (by get_elem_tactic) hcsbUI hcsbUI_toSb).1 (isSetTy_mem_ofType refuteInterp hA₂_mem)
    have h2 := isSetTy_mem_ofType refuteInterp hA_mem
    have he : (isSetExpr (.el (.bvar 1))).subst
        (SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar (.ax 0 (.univ 0))) (.ax 1 (.univ 0))) =
        isSetExpr eU := by
      simp only [isSetExpr, eU, SynthLean.Expr.subst, SynthLean.Expr.up_eq_snoc,
        SynthLean.Expr.wk, SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.comp,
        Function.comp_apply]
    exact Part.mem_unique (he ▸ h1) h2
  have hσ_setB : σUI ≫ isSetTy B₂ = isSetTy (constTy intGrpd) := by
    have h1 := (refuteInterp.mem_ofType_ofTerm_subst (by get_elem_tactic) hcsbUI hcsbUI_toSb).1 (isSetTy_mem_ofType refuteInterp hB₂_mem)
    have h2 := isSetTy_mem_ofType refuteInterp hB_mem
    have he : (isSetExpr (.el (.bvar 0))).subst
        (SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar (.ax 0 (.univ 0))) (.ax 1 (.univ 0))) =
        isSetExpr eI := by
      simp only [isSetExpr, eI, SynthLean.Expr.subst, SynthLean.Expr.up_eq_snoc,
        SynthLean.Expr.wk, SynthLean.Expr.snoc, SynthLean.Expr.ofRen, SynthLean.Expr.comp,
        Function.comp_apply]
    exact Part.mem_unique (he ▸ h1) h2
  have hσ_eq : σUI ≫ equivTy A₂ B₂ = equivTy (constTy unitGrpd) (constTy intGrpd) := by
    have h1 := (refuteInterp.mem_ofType_ofTerm_subst (by get_elem_tactic) hcsbUI hcsbUI_toSb).1 (equivTy_mem_ofType refuteInterp hA₂_mem hB₂_mem)
    have h2 := equivTy_mem_ofType refuteInterp hA_mem hB_mem
    have he : (equivExpr (.el (.bvar 1)) (.el (.bvar 0))).subst
        (SynthLean.Expr.snoc (SynthLean.Expr.snoc SynthLean.Expr.bvar (.ax 0 (.univ 0))) (.ax 1 (.univ 0))) =
        equivExpr eU eI := by
      simp only [equivExpr, isSecExpr, arrExpr, eU, eI, SynthLean.Expr.subst,
        SynthLean.Expr.up_eq_snoc, SynthLean.Expr.wk, SynthLean.Expr.snoc, SynthLean.Expr.ofRen,
        SynthLean.Expr.comp, Function.comp_apply]
    exact Part.mem_unique (he ▸ h1) h2
  -- Extend `σUI` with `(isSetWitness unitGrpd, isSetWitness intGrpd, equivUnitInt)` to `σ₅ : Γ₀ ⟶ Γ₅`
  let wSetA := isSetWitness (constTy unitGrpd) isThin_unitGrpd
  let wSetB := isSetWitness (constTy intGrpd) isThin_intGrpd
  have hwSetA_tp : wSetA ≫ uHomSeq[0].tp = σUI ≫ isSetA₂ := (isSetWitness_tp _ _).trans hσ_setA.symm
  let σ₃ : Γ₀.1 ⟶ Γ₃.1 := uHomSeq[0].substCons σUI isSetA₂ wSetA hwSetA_tp
  have hwSetB_tp : wSetB ≫ uHomSeq[0].tp = σ₃ ≫ isSetB₃ :=
    (isSetWitness_tp _ _).trans (hσ_setB.symm.trans
      ((congrArg (· ≫ isSetTy B₂) (substCons_disp uHomSeq[0] σUI isSetA₂ wSetA hwSetA_tp).symm).trans
        (Category.assoc _ _ _)))
  let σ₄ : Γ₀.1 ⟶ Γ₄.1 := uHomSeq[0].substCons σ₃ isSetB₃ wSetB hwSetB_tp
  have heq_tp : equivUnitInt ≫ uHomSeq[0].tp = σ₄ ≫ equiv₄ :=
    equivUnitInt_tp.trans (hσ_eq.symm.trans
      ((congrArg (· ≫ equivTy A₂ B₂)
        ((substCons_disp uHomSeq[0] σUI isSetA₂ wSetA hwSetA_tp).symm.trans
          ((congrArg (· ≫ d₃) (substCons_disp uHomSeq[0] σ₃ isSetB₃ wSetB hwSetB_tp).symm).trans
            (Category.assoc _ _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (σ₄ ≫ ·) (Category.assoc _ _ _)))))
  let σ₅ : Γ₀.1 ⟶ Γ₅.1 := uHomSeq[0].substCons σ₄ equiv₄ equivUnitInt heq_tp
  -- Un-lambda `w` five times to `Γ₅` and pull back along `σ₅`
  let w₁ := (uHomSeq.polyPi 1 1).unLam SetUvInvT₁ w hw
  let w₂ := (uHomSeq.polyPi 1 1).unLam SetUvInvT₂ w₁ ((uHomSeq.polyPi 1 1).unLam_tp ..)
  let w₃ := (uHomSeq.polyPi 0 1).unLam SetUvInvT₃ w₂ ((uHomSeq.polyPi 1 1).unLam_tp ..)
  let w₄ := (uHomSeq.polyPi 0 1).unLam SetUvInvT₄ w₃ ((uHomSeq.polyPi 0 1).unLam_tp ..)
  let w₅ := (uHomSeq.polyPi 0 1).unLam IdAB₅ w₄ ((uHomSeq.polyPi 0 1).unLam_tp ..)
  let p : Γ₀.1 ⟶ uHomSeq[1].Tm := σ₅ ≫ w₅
  have hσ₅_disp : σ₅ ≫ d₅ ≫ d₄ ≫ d₃ = σUI :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d₄ ≫ d₃) (substCons_disp uHomSeq[0] σ₄ equiv₄ equivUnitInt heq_tp)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ d₃) (substCons_disp uHomSeq[0] σ₃ isSetB₃ wSetB hwSetB_tp)).trans
            (substCons_disp uHomSeq[0] σUI isSetA₂ wSetA hwSetA_tp))))
  have hp_tp : p ≫ uHomSeq[1].tp =
      (uHomSeq.idIntro 1).Id (constCode unitGrpd) (constCode intGrpd)
        (constCode_tp unitGrpd) (constCode_tp intGrpd) := by
    refine (Category.assoc _ _ _).trans ((congrArg (σ₅ ≫ ·) ((uHomSeq.polyPi 0 1).unLam_tp ..)).trans ?_)
    refine ((uHomSeq.idIntro 1).Id_comp σ₅ _ _ _ _).symm.trans ?_
    have hA₅ : σ₅ ≫ d₅ ≫ d₄ ≫ d₃ ≫ vA₂ = constCode unitGrpd :=
      (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ vA₂)
              ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hσ₅_disp))).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ uHomSeq[1].var U₀) (substCons_disp uHomSeq[1] secA U₁ (constCode intGrpd) hB_tp)).trans
                  (sec_var uHomSeq[1] U₀ (constCode unitGrpd) (constCode_tp unitGrpd)))))))
    have hB₅ : σ₅ ≫ d₅ ≫ d₄ ≫ d₃ ≫ vB₂ = constCode intGrpd :=
      (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ vB₂)
              ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hσ₅_disp))).trans
              (substCons_var uHomSeq[1] secA U₁ (constCode intGrpd) hB_tp))))
    exact id1_congr _ (constCode_tp unitGrpd) _ (constCode_tp intGrpd) hA₅ hB₅
  exact no_id_unit_int ⟨p, hp_tp⟩

end SetUvRefute

end GroupoidModel
