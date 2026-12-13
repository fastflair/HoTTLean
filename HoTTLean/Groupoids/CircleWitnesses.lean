module

public import HoTTLean.Groupoids.CircleInd
public import HoTTLean.Groupoids.SetModel

/-!
# Zero-Unfolding `jElim` Witnesses for `S1.rec₁_loop` and `S1.ind₁`

Using `UPath.substConnection` (`Hurewicz.lean`) and `UPath.unpath` (`Id.lean`), this module
constructs:

1. `idRecHomotopy`: the canonical cylinder homotopy `cylinder.I.obj Γ ⟶ I1.motiveCtx a a_tp`
   from `I1.reflInst a a_tp` (at `δ0`) to `I1.motiveInst a a_tp b b_tp h h_tp` (at `δ1`).
2. `idRecHomotopy_var_eq_unpath`: by commutativity of the square `Interval × Interval` applied to
   `UPath.connection`, the right edge `idRecHomotopy ≫ disp ≫ var A` equals `UPath.unpath h`!
3. `idRecHomotopy_loop_base`: proves `(idRecHomotopy ... circleLoop ≫ disp).map (cylFT x)`
   equals `loopMor (secBase.obj x)` (up to `eqToHom`).
4. `circleIndDataOfLoop`: constructs `CircleIndData P b hb` from any `l : Id (transport₁ P loop b) b`,
   giving the full dependent circle eliminator with strict computation on `S1.base`.
5. `idRec_discrete_eq`, `ap₁_circleRec_loop`, and `trans₁_refl_left`: strict equalities in the
   discrete `Id` groupoid showing `ap₁ (circleRecTm A b hb l hl) circleLoop = l` and
   `trans₁ (refl b) l = l`, so `S1.rec₁_loop` is literally `refl l`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Model Model.UnstructuredUniverse

set_option backward.isDefEq.respectTransparency false

namespace GroupoidModel.Circle

open UId

abbrev U1 : UnstructuredUniverse Ctx.{4} := U.{1, 4}
abbrev I1 : U1.PolymorphicIdIntro U1 := UPath.{1, 4}.polymorphicIdIntro

/-! ## Interval morphisms `cylFF`, `cylTT`, `cylFT` in `cylinder.I.obj Γ` -/

abbrev cylFF {Γ : Ctx.{4}} (x : Γ) : cylinder.I.obj Γ :=
  (cylinder.δ0.app Γ).obj x

abbrev cylTT {Γ : Ctx.{4}} (x : Γ) : cylinder.I.obj Γ :=
  (cylinder.δ1.app Γ).obj x

def cylFT {Γ : Ctx.{4}} (x : Γ) : cylFF x ⟶ cylTT x :=
  (⟨⟨⟩⟩, 𝟙 x)

lemma cylFT_natural {Γ : Ctx.{4}} {x y : Γ} (g : x ⟶ y) :
    cylFT x ≫ (cylinder.δ1.app Γ).map g =
      (cylinder.δ0.app Γ).map g ≫ cylFT y := by
  apply Prod.ext
  · rfl
  · change 𝟙 x ≫ g = g ≫ 𝟙 y; simp

lemma cylFT_proj {Γ : Ctx.{4}} (x : Γ) :
    (cylinder.π.app Γ).map (cylFT x) = 𝟙 x :=
  rfl

/-! ## Canonical cylinder homotopy for `jElim` / `idRec` -/

lemma motiveInst_disp {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) = U1.sec A b b_tp :=
  U1.substCons_disp _ _ _ _

lemma reflInst_disp {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A) :
    I1.reflInst a a_tp ≫ U1.disp (I1.weakenId a a_tp) = U1.sec A a a_tp :=
  motiveInst_disp a a_tp a a_tp (I1.refl a a_tp) (I1.refl_tp a a_tp)

lemma motiveInst_disp_disp {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.disp A = 𝟙 Γ := by
  rw [← Category.assoc, motiveInst_disp, U1.sec_disp]

/-- Canonical cylinder homotopy `cylinder.I.obj Γ ⟶ I1.motiveCtx a a_tp` from
`I1.reflInst a a_tp` (at `δ0`) to `I1.motiveInst a a_tp b b_tp h h_tp` (at `δ1`). -/
def idRecHomotopy {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    cylinder.I.obj Γ ⟶ I1.motiveCtx a a_tp :=
  cylinder.I.map (I1.motiveInst a a_tp b b_tp h h_tp) ≫
    UPath.{1, 4}.substConnection hurewiczUTp a a_tp

lemma δ0_idRecHomotopy {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    cylinder.δ0.app Γ ≫ idRecHomotopy a a_tp b b_tp h h_tp = I1.reflInst a a_tp := by
  dsimp only [idRecHomotopy]
  rw [← Category.assoc, ← cylinder.δ0.naturality, Category.assoc,
    UPath.{1, 4}.δ0_substConnection]
  change (I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.disp A) ≫
    I1.reflInst a a_tp = I1.reflInst a a_tp
  rw [motiveInst_disp_disp, Category.id_comp]

lemma δ1_idRecHomotopy {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    cylinder.δ1.app Γ ≫ idRecHomotopy a a_tp b b_tp h h_tp =
      I1.motiveInst a a_tp b b_tp h h_tp := by
  dsimp only [idRecHomotopy]
  rw [← Category.assoc, ← cylinder.δ1.naturality, Category.assoc,
    UPath.{1, 4}.δ1_substConnection, Category.comp_id]
  rfl

lemma idRecHomotopy_comp_disp {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    idRecHomotopy a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.disp A =
      cylinder.π.app Γ := by
  dsimp only [idRecHomotopy, PathType.substConnection]
  rw [← Category.assoc, Category.assoc (cylinder.I.map _), U1.substCons_disp,
    Category.assoc, U1.substCons_disp, ← Category.assoc, cylinder.π.naturality, Category.assoc]
  change cylinder.π.app Γ ≫ (I1.motiveInst a a_tp b b_tp h h_tp ≫
    U1.disp (I1.weakenId a a_tp) ≫ U1.disp A) = cylinder.π.app Γ
  rw [motiveInst_disp_disp, Category.comp_id]

/-- Square commutativity on `UPath.connection`: the right edge
`idRecHomotopy a b h ≫ disp ≫ var A` equals `UPath.unpath a b h`! -/
lemma idRecHomotopy_var_eq_unpath {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    idRecHomotopy a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.var A =
      UPath.{1, 4}.unpath a b a_tp b_tp h h_tp := by
  let lhs : cylinder.I.obj Γ ⟶ U1.Tm :=
    idRecHomotopy a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.var A
  let rhs : cylinder.I.obj Γ ⟶ U1.Tm := UPath.{1, 4}.unpath a b a_tp b_tp h h_tp
  have hlhs_tp : lhs ≫ U1.tp = cylinder.π.app Γ ≫ A := by
    dsimp only [lhs]
    rw [Category.assoc, Category.assoc, U1.var_tp, ← Category.assoc (U1.disp _),
      ← Category.assoc, idRecHomotopy_comp_disp]
  have hrhs_tp : rhs ≫ U1.tp = cylinder.π.app Γ ≫ A := UPath.{1, 4}.unpath_tp a b a_tp b_tp h h_tp
  have hδ0_lhs : cylinder.δ0.app Γ ≫ lhs = a := by
    dsimp only [lhs]
    rw [← Category.assoc, δ0_idRecHomotopy, ← Category.assoc, reflInst_disp, U1.sec_var]
  have hδ1_lhs : cylinder.δ1.app Γ ≫ lhs = b := by
    dsimp only [lhs]
    rw [← Category.assoc, δ1_idRecHomotopy, ← Category.assoc, motiveInst_disp, U1.sec_var]
  let sq : cylinder.I.obj (cylinder.I.obj Γ) ⟶ U1.Tm :=
    cylinder.I.map (cylinder.I.map (I1.motiveInst a a_tp b b_tp h h_tp)) ≫
      UPath.{1, 4}.connection hurewiczUTp a a_tp
  have hsq_δ0 : cylinder.δ0.app (cylinder.I.obj Γ) ≫ sq = cylinder.π.app Γ ≫ a := by
    dsimp only [sq]
    rw [← Category.assoc, ← cylinder.δ0.naturality, Category.assoc]
    have hc := UPath.{1, 4}.δ0_connection hurewiczUTp a a_tp
    rw [hc]
    change (cylinder.I.map (I1.motiveInst a a_tp b b_tp h h_tp) ≫ cylinder.π.app _) ≫
      (U1.disp _ ≫ U1.disp A) ≫ a = _
    rw [cylinder.π.naturality, Category.assoc]
    dsimp only [Functor.id_map]
    rw [← Category.assoc (I1.motiveInst ..), motiveInst_disp_disp, Category.id_comp]
  have hsq_δ1 : cylinder.δ1.app (cylinder.I.obj Γ) ≫ sq = rhs := by
    dsimp only [sq, rhs]
    rw [← Category.assoc, ← cylinder.δ1.naturality, Category.assoc,
      UPath.{1, 4}.δ1_connection]
    dsimp only [PathType.ev, PathType.unpath']
    have hcomp := UPath.{1, 4}.unpath_comp (I1.motiveInst a a_tp b b_tp h h_tp)
      (A := U1.disp (I1.weakenId a a_tp) ≫ U1.disp A ≫ A)
      (a0 := U1.disp (I1.weakenId a a_tp) ≫ U1.disp A ≫ a)
      (a1 := U1.disp (I1.weakenId a a_tp) ≫ U1.var A)
      (p := U1.var (I1.weakenId a a_tp))
      (by rw [Category.assoc, Category.assoc, a_tp])
      (by rw [Category.assoc, U1.var_tp])
      (by rw [U1.var_tp]; exact (I1.Id_comp _ _ _ _ _).symm)
    dsimp only [Functor.id_map]
    have hA : I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.disp A ≫ A = A := by
      rw [← Category.assoc (I1.motiveInst ..), motiveInst_disp, ← Category.assoc, U1.sec_disp,
        Category.id_comp]
    have ha0 : I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.disp A ≫ a = a := by
      rw [← Category.assoc (I1.motiveInst ..), motiveInst_disp, ← Category.assoc, U1.sec_disp,
        Category.id_comp]
    have ha1 : I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) ≫ U1.var A = b := by
      rw [← Category.assoc, motiveInst_disp, U1.sec_var]
    have hp : I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.var (I1.weakenId a a_tp) = h :=
      U1.substCons_var _ _ _ _
    have haux : ∀ {A₁ A₂ : Γ ⟶ U1.Ty} (hA : A₁ = A₂)
        {u₁ u₂ v₁ v₂ p₁ p₂ : Γ ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂) (hp : p₁ = p₂)
        (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁) (hp₁ : p₁ ≫ U1.tp = I1.Id u₁ v₁ hu₁ hv₁)
        (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂) (hp₂ : p₂ ≫ U1.tp = I1.Id u₂ v₂ hu₂ hv₂),
        UPath.{1, 4}.unpath u₁ v₁ hu₁ hv₁ p₁ hp₁ = UPath.{1, 4}.unpath u₂ v₂ hu₂ hv₂ p₂ hp₂ := by
      rintro _ _ rfl _ _ _ _ _ _ rfl rfl rfl _ _ _ _ _ _; rfl
    exact hcomp.symm.trans (haux hA ha0 ha1 hp _ _ _ a_tp b_tp h_tp)
  have hsq_Iδ0 : cylinder.I.map (cylinder.δ0.app Γ) ≫ sq = cylinder.π.app Γ ≫ a := by
    dsimp only [sq]
    rw [← Category.assoc, ← cylinder.I.map_comp, ← cylinder.δ0.naturality, cylinder.I.map_comp,
      Category.assoc]
    have hc := UPath.{1, 4}.I_δ0_connection hurewiczUTp a a_tp
    rw [hc]
    change (cylinder.I.map (I1.motiveInst a a_tp b b_tp h h_tp) ≫ cylinder.π.app _) ≫
      (U1.disp _ ≫ U1.disp A) ≫ a = _
    rw [cylinder.π.naturality, Category.assoc]
    dsimp only [Functor.id_map]
    rw [← Category.assoc (I1.motiveInst ..), motiveInst_disp_disp, Category.id_comp]
  have hsq_Iδ1 : cylinder.I.map (cylinder.δ1.app Γ) ≫ sq = lhs := by
    dsimp only [sq, lhs, idRecHomotopy, PathType.substConnection, PathType.symmConnection]
    rw [Category.assoc, ← Category.assoc (U1.substCons _ _ _ _), U1.substCons_disp,
      U1.substCons_var, ← Category.assoc (cylinder.I.map (cylinder.δ1.app Γ)),
      ← cylinder.I.map_comp, ← cylinder.δ1.naturality, cylinder.I.map_comp, Category.assoc]
    rfl
  have hpath_eq : UPath.{1, 4}.path lhs hlhs_tp = UPath.{1, 4}.path rhs hrhs_tp := by
    apply toCoreAsSmallEquiv.injective
    have hpt1 := UId.pt_tp (UPath.{1, 4}.path lhs hlhs_tp)
      (UPath.{1, 4}.path_tp a b lhs hlhs_tp hδ0_lhs hδ1_lhs)
    have hpt2 := UId.pt_tp (UPath.{1, 4}.path rhs hrhs_tp)
      (UPath.{1, 4}.path_tp a b rhs hrhs_tp
        (UPath.{1, 4}.δ0_unpath a b a_tp b_tp h h_tp)
        (UPath.{1, 4}.δ1_unpath a b a_tp b_tp h h_tp))
    have hbase : toCoreAsSmallEquiv (UPath.path lhs hlhs_tp) ⋙ PGrpd.forgetToGrpd.{1, 1} =
        toCoreAsSmallEquiv (UPath.path rhs hrhs_tp) ⋙ PGrpd.forgetToGrpd.{1, 1} :=
      hpt1.trans hpt2.symm
    have hId : toCoreAsSmallEquiv (I1.Id a b a_tp b_tp) =
        FunctorOperation.Id (UId.pt_tp a a_tp) (UId.pt_tp b b_tp) :=
      Equiv.apply_symm_apply _ _
    have hobj : ∀ x : Γ,
        HEq ((toCoreAsSmallEquiv (UPath.path lhs hlhs_tp)).obj x).fiber
            ((toCoreAsSmallEquiv (UPath.path rhs hrhs_tp)).obj x).fiber := by
      intro x
      let m_left : (cylinder.δ0.app (cylinder.I.obj Γ)).obj (cylFF x) ⟶
          (cylinder.δ1.app (cylinder.I.obj Γ)).obj (cylFF x) := cylFT (cylFF x)
      let m_bot : (cylinder.δ1.app (cylinder.I.obj Γ)).obj (cylFF x) ⟶
          (cylinder.δ1.app (cylinder.I.obj Γ)).obj (cylTT x) :=
        (cylinder.δ1.app (cylinder.I.obj Γ)).map (cylFT x)
      let m_top : (cylinder.δ0.app (cylinder.I.obj Γ)).obj (cylFF x) ⟶
          (cylinder.δ0.app (cylinder.I.obj Γ)).obj (cylTT x) :=
        (cylinder.δ0.app (cylinder.I.obj Γ)).map (cylFT x)
      let m_right : (cylinder.δ0.app (cylinder.I.obj Γ)).obj (cylTT x) ⟶
          (cylinder.δ1.app (cylinder.I.obj Γ)).obj (cylTT x) := cylFT (cylTT x)
      have hsq_comm : m_left ≫ m_bot = m_top ≫ m_right := cylFT_natural (cylFT x)
      have hsq_map := congrArg (toCoreAsSmallEquiv sq).map hsq_comm
      simp only [CategoryTheory.Functor.map_comp] at hsq_map
      have heq_Iδ0 : (cylinder.I.map (cylinder.δ0.app Γ) : _ ⥤ _) ⋙ toCoreAsSmallEquiv sq =
          toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a) :=
        (toCoreAsSmallEquiv_apply_comp_left _ sq).symm.trans (congrArg toCoreAsSmallEquiv hsq_Iδ0)
      have heq_δ0 : (cylinder.δ0.app (cylinder.I.obj Γ) : _ ⥤ _) ⋙ toCoreAsSmallEquiv sq =
          toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a) :=
        (toCoreAsSmallEquiv_apply_comp_left _ sq).symm.trans (congrArg toCoreAsSmallEquiv hsq_δ0)
      have heq_δ1 : (cylinder.δ1.app (cylinder.I.obj Γ) : _ ⥤ _) ⋙ toCoreAsSmallEquiv sq =
          toCoreAsSmallEquiv rhs :=
        (toCoreAsSmallEquiv_apply_comp_left _ sq).symm.trans (congrArg toCoreAsSmallEquiv hsq_δ1)
      have heq_Iδ1 : (cylinder.I.map (cylinder.δ1.app Γ) : _ ⥤ _) ⋙ toCoreAsSmallEquiv sq =
          toCoreAsSmallEquiv lhs :=
        (toCoreAsSmallEquiv_apply_comp_left _ sq).symm.trans (congrArg toCoreAsSmallEquiv hsq_Iδ1)
      have h1 := Functor.congr_hom heq_Iδ0 (cylFT x)
      have h2 := Functor.congr_hom heq_δ0 (cylFT x)
      have h3 := Functor.congr_hom heq_δ1 (cylFT x)
      have h4 := Functor.congr_hom heq_Iδ1 (cylFT x)
      have hconst_id : (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a)).map (cylFT x) =
          𝟙 ((toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a)).obj (cylFF x)) := by
        have hπ : toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a) =
            cylinder.π.app Γ ⋙ toCoreAsSmallEquiv a :=
          toCoreAsSmallEquiv_apply_comp_left (cylinder.π.app Γ) a
        have hm := Functor.congr_hom hπ (cylFT x)
        have hcomp : (cylinder.π.app Γ ⋙ toCoreAsSmallEquiv a).map (cylFT x) =
            𝟙 ((cylinder.π.app Γ ⋙ toCoreAsSmallEquiv a).obj (cylFF x)) := by
          change (toCoreAsSmallEquiv a).map ((cylinder.π.app Γ).map (cylFT x)) = _
          rw [cylFT_proj]
          exact (toCoreAsSmallEquiv a).map_id x
        rw [hm, hcomp, Category.id_comp, eqToHom_trans, eqToHom_refl]
      -- From `h1, h2, h3, h4, hconst_id`, deduce `(toCoreAsSmallEquiv lhs).map (cylFT x)` and
      -- `(toCoreAsSmallEquiv rhs).map (cylFT x)` agree up to `eqToHom`, hence their `PGrpd.mapFiber`
      -- are `HEq`, hence `(UPath.path lhs).obj x` and `(UPath.path rhs).obj x` are `HEq`!
      have hmap_lr :
          (toCoreAsSmallEquiv lhs).map (cylFT x) =
            eqToHom ((Functor.congr_obj heq_Iδ1 (cylFF x)).symm.trans
              ((Functor.congr_obj heq_δ0 (cylTT x)).trans
                ((congrArg (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a)).obj rfl).trans
                  ((Functor.congr_obj heq_Iδ0 (cylTT x)).symm.trans
                    (Functor.congr_obj heq_δ1 (cylFF x)))))) ≫
            (toCoreAsSmallEquiv rhs).map (cylFT x) ≫
            eqToHom ((Functor.congr_obj heq_δ1 (cylTT x)).symm.trans
              (Functor.congr_obj heq_Iδ1 (cylTT x))) := by
        -- `h1 : sq.map m_left = eqToHom _ ≫ (π ≫ a).map (cylFT x) ≫ eqToHom _`
        -- `h2 : sq.map m_top = eqToHom _ ≫ (π ≫ a).map (cylFT x) ≫ eqToHom _`
        -- `h3 : sq.map m_bot = eqToHom _ ≫ rhs.map (cylFT x) ≫ eqToHom _`
        -- `h4 : sq.map m_right = eqToHom _ ≫ lhs.map (cylFT x) ≫ eqToHom _`
        have h1' : (toCoreAsSmallEquiv sq).map m_left =
            eqToHom (Functor.congr_obj heq_Iδ0 (cylFF x)) ≫
            (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a)).map (cylFT x) ≫
            eqToHom (Functor.congr_obj heq_Iδ0 (cylTT x)).symm := h1
        have h2' : (toCoreAsSmallEquiv sq).map m_top =
            eqToHom (Functor.congr_obj heq_δ0 (cylFF x)) ≫
            (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ a)).map (cylFT x) ≫
            eqToHom (Functor.congr_obj heq_δ0 (cylTT x)).symm := h2
        have h3' : (toCoreAsSmallEquiv sq).map m_bot =
            eqToHom (Functor.congr_obj heq_δ1 (cylFF x)) ≫
            (toCoreAsSmallEquiv rhs).map (cylFT x) ≫
            eqToHom (Functor.congr_obj heq_δ1 (cylTT x)).symm := h3
        have h4' : (toCoreAsSmallEquiv sq).map m_right =
            eqToHom (Functor.congr_obj heq_Iδ1 (cylFF x)) ≫
            (toCoreAsSmallEquiv lhs).map (cylFT x) ≫
            eqToHom (Functor.congr_obj heq_Iδ1 (cylTT x)).symm := h4
        rw [h1', h2', h3', h4', hconst_id] at hsq_map
        simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc] at hsq_map
        have h5 := congrArg (fun m =>
          eqToHom (Functor.congr_obj heq_Iδ1 (cylFF x)).symm ≫
          eqToHom ((Functor.congr_obj heq_δ0 (cylFF x)).trans (Functor.congr_obj heq_δ0 (cylTT x)).symm).symm ≫
          m ≫ eqToHom (Functor.congr_obj heq_Iδ1 (cylTT x))) hsq_map
        simpa [Category.assoc, eqToHom_trans_assoc] using h5.symm
      -- Since `lhs.map (cylFT x) = eqToHom _ ≫ rhs.map (cylFT x) ≫ eqToHom _` in `PGrpd`,
      -- their fibers are `HEq`!
      have hfib_heq :
          HEq (PGrpd.mapFiber (toCoreAsSmallEquiv lhs) (FunctorOperation.Path.ft x))
              (PGrpd.mapFiber (toCoreAsSmallEquiv rhs) (FunctorOperation.Path.ft x)) := by
        have haux : ∀ {P₁ P₂ Q₁ Q₂ : PGrpd.{1, 1}} (hP : P₁ = P₂) (hQ : Q₂ = Q₁)
            (u : P₁ ⟶ Q₁) (v : P₂ ⟶ Q₂)
            (huv : u = eqToHom hP ≫ v ≫ eqToHom hQ),
            HEq u.fiber v.fiber := by
          rintro _ _ _ _ rfl rfl u v rfl; simp
        exact haux _ _ ((toCoreAsSmallEquiv lhs).map (cylFT x))
          ((toCoreAsSmallEquiv rhs).map (cylFT x)) hmap_lr
      -- Connect `PGrpd.mapFiber` to `(UPath.path _).obj x` via `FunctorOperation.Path.mapFiber_ft`!
      have hlhs_pt : toCoreAsSmallEquiv lhs ⋙ PGrpd.forgetToGrpd =
          CategoryTheory.Prod.snd ↑Grpd.Interval ↑Γ ⋙ toCoreAsSmallEquiv A :=
        (UId.pt_tp lhs hlhs_tp).trans (toCoreAsSmallEquiv_apply_comp_left (cylinder.π.app Γ) A)
      have hrhs_pt : toCoreAsSmallEquiv rhs ⋙ PGrpd.forgetToGrpd =
          CategoryTheory.Prod.snd ↑Grpd.Interval ↑Γ ⋙ toCoreAsSmallEquiv A :=
        (UId.pt_tp rhs hrhs_tp).trans (toCoreAsSmallEquiv_apply_comp_left (cylinder.π.app Γ) A)
      have hL := FunctorOperation.Path.mapFiber_ft (A := toCoreAsSmallEquiv A) hlhs_pt x
      have hR := FunctorOperation.Path.mapFiber_ft (A := toCoreAsSmallEquiv A) hrhs_pt x
      have hdisc : ∀ {α β : Type 1} {u : α} {v : β}, HEq u v →
          HEq (Discrete.mk u) (Discrete.mk v) := by
        intro α β u v h
        have hα : α = β := type_eq_of_heq h
        subst hα
        rw [eq_of_heq h]
      have hfib1 : HEq ((toCoreAsSmallEquiv (UPath.{1, 4}.path lhs hlhs_tp)).obj x).fiber
          (Discrete.mk (PGrpd.objFiber' (FunctorOperation.Path.path_comp_forgetToGrpd hlhs_pt) x).as) := by
        dsimp [UPath, UId.path]
        rw [Equiv.apply_symm_apply]
        exact PGrpd.objFiber'_heq (FunctorOperation.Path.path_comp_forgetToGrpd hlhs_pt)
      have hfib2 : HEq ((toCoreAsSmallEquiv (UPath.{1, 4}.path rhs hrhs_tp)).obj x).fiber
          (Discrete.mk (PGrpd.objFiber' (FunctorOperation.Path.path_comp_forgetToGrpd hrhs_pt) x).as) := by
        dsimp [UPath, UId.path]
        rw [Equiv.apply_symm_apply]
        exact PGrpd.objFiber'_heq (FunctorOperation.Path.path_comp_forgetToGrpd hrhs_pt)
      exact hfib1.trans ((hdisc (hL.symm.trans (hfib_heq.trans hR))).trans hfib2.symm)
    apply PGrpd.Functor.hext
    · exact hbase
    · exact hobj
    · intro x y g
      have haux_hom : ∀ {X₁ X₂ Y₁ Y₂ : Grpd.{1, 1}}
          (hX : X₁ = X₂) (hY : Y₁ = Y₂)
          (a₁ : X₁) (a₂ : X₂) (b₁ : Y₁) (b₂ : Y₂)
          (ha : HEq a₁ a₂) (hb : HEq b₁ b₂)
          (F₁ : X₁ ⟶ Y₁) (F₂ : X₂ ⟶ Y₂)
          (hF : F₁ = eqToHom hX ≫ F₂ ≫ eqToHom hY.symm)
          (α : Type 1) (hY₁ : Y₁ = Grpd.of (Discrete α))
          (m₁ : F₁.obj a₁ ⟶ b₁) (m₂ : F₂.obj a₂ ⟶ b₂),
          HEq m₁ m₂ := by
        rintro _ _ _ _ rfl rfl a _ b _ rfl rfl F₁ F₂ hF α rfl m₁ m₂
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hF
        subst hF
        exact heq_of_eq ((fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) m₁ m₂)
      exact haux_hom (Functor.congr_obj hbase x) (Functor.congr_obj hbase y)
        _ _ _ _ (hobj x) (hobj y) _ _ (Functor.congr_hom hbase g)
        _ ((Functor.congr_obj hpt1 y).trans (Functor.congr_obj hId y)) _ _
  have h1 := UPath.{1, 4}.unpath_path a b lhs hlhs_tp hδ0_lhs hδ1_lhs
  have h2 := UPath.{1, 4}.unpath_path a b rhs hrhs_tp
    (UPath.{1, 4}.δ0_unpath a b a_tp b_tp h h_tp) (UPath.{1, 4}.δ1_unpath a b a_tp b_tp h h_tp)
  change lhs = rhs
  rw [← h1, ← h2]
  have haux : ∀ {p₁ p₂ : Γ ⟶ U1.Tm} (hp : p₁ = p₂)
      (hp₁ : p₁ ≫ U1.tp = I1.Id a b a_tp b_tp) (hp₂ : p₂ ≫ U1.tp = I1.Id a b a_tp b_tp),
      UPath.{1, 4}.unpath a b a_tp b_tp p₁ hp₁ = UPath.{1, 4}.unpath a b a_tp b_tp p₂ hp₂ := by
    rintro _ _ rfl _ _; rfl
  exact haux hpath_eq _ _

/-! ## Dependent circle induction from `l : Id (transport₁ P circleLoop b) b` -/

lemma idRecHomotopy_loop_δ0_disp {Γ : Ctx.{4}} :
    cylinder.δ0.app Γ ≫
      (idRecHomotopy (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
        circleLoop circleLoop_tp ≫ U1.disp (I1.weakenId circleBase circleBase_tp)) =
      secBase (Γ := Γ) := by
  rw [← Category.assoc, δ0_idRecHomotopy, reflInst_disp]

lemma idRecHomotopy_loop_δ1_disp {Γ : Ctx.{4}} :
    cylinder.δ1.app Γ ≫
      (idRecHomotopy (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
        circleLoop circleLoop_tp ≫ U1.disp (I1.weakenId circleBase circleBase_tp)) =
      secBase (Γ := Γ) := by
  rw [← Category.assoc, δ1_idRecHomotopy, motiveInst_disp]

/-- The `U1.ext circleTy` projection of `idRecHomotopy` on `circleLoop` maps `cylFT x` to
`loopMor (secBase.obj x)` (up to `eqToHom`). -/
lemma idRecHomotopy_loop_base {Γ : Ctx.{4}} (x : Γ) :
    (idRecHomotopy (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
        circleLoop circleLoop_tp ≫ U1.disp (I1.weakenId circleBase circleBase_tp)).map (cylFT x) =
      eqToHom (Functor.congr_obj (idRecHomotopy_loop_δ0_disp (Γ := Γ)) x) ≫
      loopMor (secBase.obj x) ≫
      eqToHom (Functor.congr_obj (idRecHomotopy_loop_δ1_disp (Γ := Γ)) x).symm := by
  apply extCircle_hom_ext
  · have hdisp := idRecHomotopy_comp_disp (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
      circleLoop circleLoop_tp
    have hgm := Functor.congr_hom hdisp (cylFT x)
    have hbase_eq : ∀ {p q : U1.ext (circleTy (Γ := Γ))} (hpq : p = q),
        (eqToHom hpq).base = eqToHom (congrArg Functor.Groupoidal.base hpq) := by
      rintro _ _ rfl; rfl
    change ((idRecHomotopy circleBase circleBase_tp circleBase circleBase_tp
        circleLoop circleLoop_tp ≫ U1.disp _ ≫ U1.disp circleTy).map (cylFT x)) = _
    rw [hgm]
    simp only [cylFT_proj]
    change _ = (eqToHom (Functor.congr_obj (idRecHomotopy_loop_δ0_disp (Γ := Γ)) x)).base ≫
      𝟙 (secBase.obj x).base ≫
      (eqToHom (Functor.congr_obj (idRecHomotopy_loop_δ1_disp (Γ := Γ)) x).symm).base
    simp only [hbase_eq, Category.id_comp, eqToHom_trans]
    erw [Category.id_comp]
    rw [eqToHom_trans]
  · have hvar := idRecHomotopy_var_eq_unpath (Γ := Γ) circleBase circleBase_tp
      circleBase circleBase_tp circleLoop circleLoop_tp
    have hR : extCircleInt
        (eqToHom (Functor.congr_obj (idRecHomotopy_loop_δ0_disp (Γ := Γ)) x) ≫
        loopMor (secBase.obj x) ≫
        eqToHom (Functor.congr_obj (idRecHomotopy_loop_δ1_disp (Γ := Γ)) x).symm) = 1 := by
      rw [extCircleInt_comp, extCircleInt_comp]
      dsimp only [loopMor]
      rw [extCircleInt_loopPowMor]
      have heq0 : ∀ {a b : U1.ext (circleTy (Γ := Γ))} (h : a = b), extCircleInt (eqToHom h) = 0 := by
        rintro _ _ rfl; exact extCircleInt_id _
      rw [heq0, heq0]; omega
    rw [hR]
    let w : cylinder.I.obj Γ ⟶ U1.ext (circleTy (Γ := Γ)) :=
      idRecHomotopy (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
        circleLoop circleLoop_tp ≫ U1.disp (I1.weakenId circleBase circleBase_tp)
    have hvar_eq : toCoreAsSmallEquiv (U1.var (circleTy (Γ := Γ))) =
        Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) := by
      dsimp [U1, U, GroupoidModel.U.var]; exact Equiv.apply_symm_apply _ _
    have hcomp_v : (w : cylinder.I.obj Γ ⥤ _) ⋙
        Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) =
        toCoreAsSmallEquiv (UPath.{1, 4}.unpath circleBase circleBase circleBase_tp circleBase_tp
          circleLoop circleLoop_tp) :=
      (congrArg (w ⋙ ·) hvar_eq).symm.trans <|
        (toCoreAsSmallEquiv_apply_comp_left w (U1.var circleTy)).symm.trans
          (congrArg toCoreAsSmallEquiv hvar)
    have hunp : toCoreAsSmallEquiv (UPath.{1, 4}.unpath circleBase circleBase circleBase_tp circleBase_tp
        circleLoop circleLoop_tp) =
        FunctorOperation.Path.unpath (UId.pt_tp (Γ := Γ) circleBase circleBase_tp)
          (UId.pt_tp (Γ := Γ) circleBase circleBase_tp)
          (UId.pt_tp (Γ := Γ) circleLoop circleLoop_tp) := by
      dsimp [UPath, UId.unpath]; exact Equiv.apply_symm_apply _ _
    have hft := FunctorOperation.Path.mapFiber_unpath_ft
      (UId.pt_tp (Γ := Γ) circleBase circleBase_tp)
      (UId.pt_tp (Γ := Γ) circleBase circleBase_tp)
      (UId.pt_tp (Γ := Γ) circleLoop circleLoop_tp) x
    have hloop_as : (PGrpd.objFiber' (UId.pt_tp (Γ := Γ) circleLoop circleLoop_tp) x).as =
        bzLoopIn (circleTy_obj_eq x) (PGrpd.objFiber' (UId.pt_tp circleBase circleBase_tp) x) := by
      dsimp [circleLoop, circleLoopFunctor]
      have h1 := PGrpd.objFiber'_heq (UId.pt_tp (Γ := Γ) circleLoop circleLoop_tp) (x := x)
      have haux : ∀ {X : Grpd.{1, 1}} (hX : X = Bℤ) (a : X) (m : a ⟶ a),
          HEq (Discrete.mk m) (Discrete.mk (bzLoopIn hX a)) → m = bzLoopIn hX a := by
        rintro _ rfl ⟨⟨⟩⟩ ⟨k⟩ h
        have := eq_of_heq h
        exact congrArg Discrete.as this
      exact haux (circleTy_obj_eq x) _ _ (by
        have h2 : (toCoreAsSmallEquiv (circleLoop (Γ := Γ))).obj x =
            (circleLoopFunctor (Γ := Γ)).obj x := by
          dsimp [circleLoop]; rw [Equiv.apply_symm_apply]
        have h3 : HEq ((toCoreAsSmallEquiv (circleLoop (Γ := Γ))).obj x).fiber
            ((circleLoopFunctor (Γ := Γ)).obj x).fiber := by rw [h2]
        exact h1.trans h3)
    have haux_int : ∀ {P₁ P₂ Q₁ Q₂ : PGrpd.{1, 1}}
        (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
        (hP1 : P₁.base = Bℤ) (hQ1 : Q₁.base = Bℤ)
        (hP2 : P₂.base = Bℤ) (hQ2 : Q₂.base = Bℤ)
        (u : P₁ ⟶ Q₁) (v : P₂ ⟶ Q₂)
        (huv : u = eqToHom hP ≫ v ≫ eqToHom hQ.symm)
        (huF : u.base = eqToHom (hP1.trans hQ1.symm))
        (hvF : v.base = eqToHom (hP2.trans hQ2.symm)),
        bzHomInt hP1 hQ1 u.base huF u.fiber = bzHomInt hP2 hQ2 v.base hvF v.fiber := by
      rintro _ _ _ _ rfl rfl hP1 hQ1 _ _ u v huv huF hvF
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at huv
      subst huv; rfl
    have hcomp_v' : (w : cylinder.I.obj Γ ⥤ _) ⋙
        Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ))) =
        FunctorOperation.Path.unpath (UId.pt_tp circleBase circleBase_tp)
          (UId.pt_tp circleBase circleBase_tp) (UId.pt_tp circleLoop circleLoop_tp) :=
      hcomp_v.trans hunp
    have hm' := Functor.congr_hom hcomp_v' (cylFT x)
    have hbz1 := haux_int (Functor.congr_obj hcomp_v' (cylFF x)) (Functor.congr_obj hcomp_v' (cylTT x))
      (circleTy_obj_eq (w.obj (cylFF x)).base) (circleTy_obj_eq (w.obj (cylTT x)).base)
      (circleTy_obj_eq x) (circleTy_obj_eq x)
      ((Functor.Groupoidal.toPGrpd (toCoreAsSmallEquiv (circleTy (Γ := Γ)))).map (w.map (cylFT x)))
      ((FunctorOperation.Path.unpath (UId.pt_tp circleBase circleBase_tp)
        (UId.pt_tp circleBase circleBase_tp) (UId.pt_tp circleLoop circleLoop_tp)).map (cylFT x))
      hm'
      (circleTy_map_eq (w.map (cylFT x)).base)
      (circleTy_map_eq (𝟙 x))
    refine hbz1.trans ?_
    change bzHomInt (circleTy_obj_eq x) (circleTy_obj_eq x)
      ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map (𝟙 x)) (circleTy_map_eq (𝟙 x))
      (PGrpd.mapFiber (FunctorOperation.Path.unpath (UId.pt_tp circleBase circleBase_tp)
        (UId.pt_tp circleBase circleBase_tp) (UId.pt_tp circleLoop circleLoop_tp))
        (FunctorOperation.Path.ft x)) = 1
    rw [hft, hloop_as]
    have haux1 : ∀ {X : Grpd.{1, 1}} (hX : X = Bℤ) (a : X) (F : X ⥤ X)
        (hF : F = eqToHom (hX.trans hX.symm)) (hFid : F = 𝟭 X) (he : F.obj a = a),
        bzHomInt hX hX F hF (eqToHom he ≫ bzLoopIn hX a) = 1 := by
      rintro _ rfl ⟨⟨⟩⟩ _ rfl _ _
      dsimp [bzHomInt, bzLoopIn]
      simp only [Category.id_comp]
    exact haux1 (circleTy_obj_eq x) _ _ (circleTy_map_eq (𝟙 x))
      ((toCoreAsSmallEquiv (circleTy (Γ := Γ))).map_id x) _

/-- Given `P : U1.ext circleTy ⟶ U1.Ty`, `b : Γ ⟶ U1.Tm` over `secBase ≫ P`,
`trB : Γ ⟶ U1.Tm` defined as `I1.motiveInst ... circleLoop ≫ J` for any `J` over
`U1.disp (I1.weakenId ...) ≫ P` with `I1.reflInst ... ≫ J = b`, and `l : Γ ⟶ U1.Tm` of type
`I1.Id trB b`, construct `CircleIndData P b hb` with zero unfolding of `UPath.jElim`! -/
def circleIndDataOfLoop {Γ : Ctx.{4}}
    (P : U1.ext (circleTy (Γ := Γ)) ⟶ U1.Ty)
    (b : Γ ⟶ U1.Tm) (hb : b ≫ U1.tp = secBase ≫ P)
    (J : I1.motiveCtx (Γ := Γ) circleBase circleBase_tp ⟶ U1.Tm)
    (hJ_tp : J ≫ U1.tp = U1.disp (I1.weakenId circleBase circleBase_tp) ≫ P)
    (hJ_refl : I1.reflInst (Γ := Γ) circleBase circleBase_tp ≫ J = b)
    (trB : Γ ⟶ U1.Tm)
    (htrB : trB = I1.motiveInst (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
      circleLoop circleLoop_tp ≫ J)
    (htrB_tp : trB ≫ U1.tp = secBase ≫ P)
    (l : Γ ⟶ U1.Tm) (hl : l ≫ U1.tp = I1.Id trB b htrB_tp hb) :
    CircleIndData P b hb := by
  let H := idRecHomotopy (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
    circleLoop circleLoop_tp
  let HJ_lift : cylinder.I.obj Γ ⟶ U1.ext P :=
    U1.substCons (H ≫ U1.disp (I1.weakenId circleBase circleBase_tp)) P (H ≫ J)
      (by rw [Category.assoc, hJ_tp, Category.assoc])
  have hHJ_δ0 : cylinder.δ0.app Γ ≫ HJ_lift = U1.substCons secBase P b hb := by
    apply (U1.disp_pullback P).hom_ext
    · simp only [HJ_lift, Category.assoc, U1.substCons_var]
      rw [← Category.assoc, δ0_idRecHomotopy, hJ_refl]
    · simp only [HJ_lift, Category.assoc, U1.substCons_disp]
      exact idRecHomotopy_loop_δ0_disp
  have hHJ_δ1 : cylinder.δ1.app Γ ≫ HJ_lift = U1.substCons secBase P trB htrB_tp := by
    apply (U1.disp_pullback P).hom_ext
    · simp only [HJ_lift, Category.assoc, U1.substCons_var]
      rw [← Category.assoc, δ1_idRecHomotopy, ← htrB]
    · simp only [HJ_lift, Category.assoc, U1.substCons_disp]
      exact idRecHomotopy_loop_δ1_disp
  let ul : cylinder.I.obj Γ ⟶ U1.Tm :=
    UPath.unpath trB b htrB_tp hb l hl
  let L_lift : cylinder.I.obj Γ ⟶ U1.ext P :=
    U1.substCons (cylinder.π.app Γ ≫ secBase) P ul (by
      rw [Category.assoc]; exact UPath.unpath_tp trB b htrB_tp hb l hl)
  have hL_δ0 : cylinder.δ0.app Γ ≫ L_lift = U1.substCons secBase P trB htrB_tp := by
    apply (U1.disp_pullback P).hom_ext
    · simp only [L_lift, ul, Category.assoc, substCons_var]
      exact UPath.δ0_unpath trB b htrB_tp hb l hl
    · simp only [L_lift, Category.assoc, substCons_disp]
      rw [← Category.assoc, cylinder.δ0_π'_app, Category.id_comp]
  have hL_δ1 : cylinder.δ1.app Γ ≫ L_lift = U1.substCons secBase P b hb := by
    apply (U1.disp_pullback P).hom_ext
    · simp only [L_lift, ul, Category.assoc, substCons_var]
      exact UPath.δ1_unpath trB b htrB_tp hb l hl
    · simp only [L_lift, Category.assoc, substCons_disp]
      rw [← Category.assoc, cylinder.δ1_π'_app, Category.id_comp]
  refine
    { step := fun x =>
        eqToHom (Functor.congr_obj hHJ_δ0 x).symm ≫
        HJ_lift.map (cylFT x) ≫
        eqToHom ((Functor.congr_obj hHJ_δ1 x).trans (Functor.congr_obj hL_δ0 x).symm) ≫
        L_lift.map (cylFT x) ≫
        eqToHom (Functor.congr_obj hL_δ1 x)
      step_base := fun x => by
        have hHJ_disp : HJ_lift ≫ U1.disp P = H ≫ U1.disp (I1.weakenId circleBase circleBase_tp) :=
          substCons_disp U1 _ P _ _
        have hL_disp : L_lift ≫ U1.disp P = cylinder.π.app Γ ≫ secBase :=
          substCons_disp U1 _ P _ _
        have h1 : (U1.disp P).map (HJ_lift.map (cylFT x)) =
            eqToHom (Functor.congr_obj hHJ_disp (cylFF x)) ≫
            (H ≫ U1.disp (I1.weakenId circleBase circleBase_tp)).map (cylFT x) ≫
            eqToHom (Functor.congr_obj hHJ_disp (cylTT x)).symm :=
          Functor.congr_hom hHJ_disp (cylFT x)
        have h2 : (U1.disp P).map (L_lift.map (cylFT x)) =
            eqToHom (Functor.congr_obj hL_disp (cylFF x)) ≫
            (cylinder.π.app Γ ≫ secBase).map (cylFT x) ≫
            eqToHom (Functor.congr_obj hL_disp (cylTT x)).symm :=
          Functor.congr_hom hL_disp (cylFT x)
        have hL_id : (cylinder.π.app Γ ≫ secBase).map (cylFT x) = 𝟙 (secBase.obj x) := by
          change secBase.map ((cylinder.π.app Γ).map (cylFT x)) = _
          rw [cylFT_proj]
          exact secBase.map_id x
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
        rw [h1, h2, hL_id, idRecHomotopy_loop_base]
        simp only [Category.assoc, eqToHom_trans_assoc, Category.id_comp, eqToHom_trans,
          eqToHom_refl]
        erw [Category.id_comp]
      step_natural := fun {x y} g => by
        have hnat1 := congrArg HJ_lift.map (cylFT_natural g)
        have hnat2 := congrArg L_lift.map (cylFT_natural g)
        simp only [CategoryTheory.Functor.map_comp] at hnat1 hnat2
        have hg0 : HJ_lift.map ((cylinder.δ0.app Γ).map g) =
            eqToHom (Functor.congr_obj hHJ_δ0 x) ≫ indTotMap P b hb g ≫
            eqToHom (Functor.congr_obj hHJ_δ0 y).symm :=
          Functor.congr_hom hHJ_δ0 g
        have hg1 : HJ_lift.map ((cylinder.δ1.app Γ).map g) =
            eqToHom (Functor.congr_obj hHJ_δ1 x) ≫ (U1.substCons secBase P trB htrB_tp).map g ≫
            eqToHom (Functor.congr_obj hHJ_δ1 y).symm :=
          Functor.congr_hom hHJ_δ1 g
        have hl0 : L_lift.map ((cylinder.δ0.app Γ).map g) =
            eqToHom (Functor.congr_obj hL_δ0 x) ≫ (U1.substCons secBase P trB htrB_tp).map g ≫
            eqToHom (Functor.congr_obj hL_δ0 y).symm :=
          Functor.congr_hom hL_δ0 g
        have hl1 : L_lift.map ((cylinder.δ1.app Γ).map g) =
            eqToHom (Functor.congr_obj hL_δ1 x) ≫ indTotMap P b hb g ≫
            eqToHom (Functor.congr_obj hL_δ1 y).symm :=
          Functor.congr_hom hL_δ1 g
        have hstep2 : L_lift.map (cylFT x) ≫ eqToHom (Functor.congr_obj hL_δ1 x) ≫
            indTotMap P b hb g =
            eqToHom (Functor.congr_obj hL_δ0 x) ≫ (U1.substCons secBase P trB htrB_tp).map g ≫
            eqToHom (Functor.congr_obj hL_δ0 y).symm ≫ L_lift.map (cylFT y) ≫
            eqToHom (Functor.congr_obj hL_δ1 y) := by
          have := congrArg (· ≫ eqToHom (Functor.congr_obj hL_δ1 y)) hnat2
          rw [hl0, hl1] at this
          simpa [Category.assoc, eqToHom_trans_assoc] using this
        have hstep1 : HJ_lift.map (cylFT x) ≫ eqToHom (Functor.congr_obj hHJ_δ1 x) ≫
            (U1.substCons secBase P trB htrB_tp).map g =
            eqToHom (Functor.congr_obj hHJ_δ0 x) ≫ indTotMap P b hb g ≫
            eqToHom (Functor.congr_obj hHJ_δ0 y).symm ≫ HJ_lift.map (cylFT y) ≫
            eqToHom (Functor.congr_obj hHJ_δ1 y) := by
          have := congrArg (· ≫ eqToHom (Functor.congr_obj hHJ_δ1 y)) hnat1
          rw [hg0, hg1] at this
          simpa [Category.assoc, eqToHom_trans_assoc] using this
        simp only [Category.assoc]
        rw [hstep2, eqToHom_trans_assoc]
        slice_lhs 2 4 => rw [hstep1]
        simp [Category.assoc, eqToHom_trans_assoc] }

/-! ## Strict `ap₁` computation on `circleLoop` (`S1.rec₁_loop`) -/

set_option backward.isDefEq.respectTransparency false in
/-- Applying `ap₁ (circleRecSection A b hb l hl)` (i.e. any `J` on `motiveCtx circleBase` over
`Id (disp circleTy ≫ b) (circleRecSection A b hb l hl)` sending `reflInst` to `refl b`) to
`circleLoop` strictly equals `l`. -/
lemma ap₁_circleRec_loop {Γ : Ctx.{4}} (A : Γ ⟶ U1.Ty)
    (b : Γ ⟶ U1.Tm) (hb : b ≫ U1.tp = A)
    (l : Γ ⟶ U1.Tm) (hl : l ≫ U1.tp = I1.Id b b hb hb)
    (J : I1.motiveCtx (circleBase (Γ := Γ)) circleBase_tp ⟶ U1.Tm)
    (hJ_tp : J ≫ U1.tp = U1.disp (I1.weakenId circleBase circleBase_tp) ≫
      I1.Id (U1.disp circleTy ≫ b) (circleRecSection A b hb l hl)
        (by rw [Category.assoc, hb]) (circleRecSection_tp A b hb l hl))
    (hJ_refl : I1.reflInst circleBase circleBase_tp ≫ J = I1.refl b hb) :
    I1.motiveInst circleBase circleBase_tp circleBase circleBase_tp circleLoop circleLoop_tp ≫ J =
      l := by
  let f := circleRecSection A b hb l hl
  let M_id := I1.Id (U1.disp circleTy ≫ b) f
    (by rw [Category.assoc, hb]) (circleRecSection_tp A b hb l hl)
  let apLoop := I1.motiveInst circleBase circleBase_tp circleBase circleBase_tp
    circleLoop circleLoop_tp ≫ J
  have hap_tp : apLoop ≫ U1.tp = I1.Id b b hb hb := by
    dsimp only [apLoop]
    rw [Category.assoc, hJ_tp, ← Category.assoc, motiveInst_disp]
    change secBase ≫ M_id = I1.Id b b hb hb
    dsimp only [M_id]
    rw [← I1.Id_comp]
    have haux : ∀ {A₁ A₂ : Γ ⟶ U1.Ty} (hA : A₁ = A₂)
        {u₁ u₂ v₁ v₂ : Γ ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
        (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
        I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact haux (by rw [← Category.assoc, U1.sec_disp, Category.id_comp])
      (by rw [← Category.assoc, U1.sec_disp, Category.id_comp])
      (sec_base_comp_circleRecSection A b hb l hl) _ _ hb hb
  apply toCoreAsSmallEquiv.injective
  have hpt1 : toCoreAsSmallEquiv apLoop ⋙ PGrpd.forgetToGrpd =
      toCoreAsSmallEquiv (I1.Id b b hb hb) := UId.pt_tp apLoop hap_tp
  have hpt2 : toCoreAsSmallEquiv l ⋙ PGrpd.forgetToGrpd =
      toCoreAsSmallEquiv (I1.Id b b hb hb) := UId.pt_tp l hl
  have hbase : toCoreAsSmallEquiv apLoop ⋙ PGrpd.forgetToGrpd =
      toCoreAsSmallEquiv l ⋙ PGrpd.forgetToGrpd := hpt1.trans hpt2.symm
  have hId_bb : toCoreAsSmallEquiv (I1.Id b b hb hb) =
      FunctorOperation.Id (UId.pt_tp b hb) (UId.pt_tp b hb) := by
    dsimp [I1, UPath, UId.Id]; exact Equiv.apply_symm_apply _ _
  have hobj : ∀ x : Γ,
      HEq ((toCoreAsSmallEquiv apLoop).obj x).fiber ((toCoreAsSmallEquiv l).obj x).fiber := by
    intro x
    let H := idRecHomotopy (Γ := Γ) circleBase circleBase_tp circleBase circleBase_tp
      circleLoop circleLoop_tp
    let w := H ≫ U1.disp (I1.weakenId circleBase circleBase_tp)
    have hδ0 : cylinder.δ0.app Γ ≫ (H ≫ J) = I1.refl b hb := by
      rw [← Category.assoc, δ0_idRecHomotopy, hJ_refl]
    have hδ1 : cylinder.δ1.app Γ ≫ (H ≫ J) = apLoop := by
      rw [← Category.assoc, δ1_idRecHomotopy]
    have hHJ_tp : (H ≫ J) ≫ U1.tp = w ≫ M_id := by
      rw [Category.assoc, hJ_tp, ← Category.assoc]
    have hHJ_base : toCoreAsSmallEquiv (H ≫ J) ⋙ PGrpd.forgetToGrpd =
        (w : cylinder.I.obj Γ ⥤ _) ⋙ toCoreAsSmallEquiv M_id :=
      (UId.pt_tp (H ≫ J) hHJ_tp).trans (toCoreAsSmallEquiv_apply_comp_left w M_id)
    let a0_tp := UId.pt_tp.{1, 4} (Γ := U1.ext (circleTy (Γ := Γ)))
      (A := U1.disp circleTy ≫ A) (U1.disp circleTy ≫ b)
      (by rw [Category.assoc]; exact congrArg (U1.disp circleTy ≫ ·) hb)
    let a1_tp := UId.pt_tp.{1, 4} (Γ := U1.ext (circleTy (Γ := Γ)))
      (A := U1.disp circleTy ≫ A) f (circleRecSection_tp A b hb l hl)
    have hM_id : toCoreAsSmallEquiv M_id = FunctorOperation.Id a0_tp a1_tp := by
      dsimp [M_id, I1, UPath, UId.Id]; exact Equiv.apply_symm_apply _ _
    have hbase_w := Functor.congr_hom hHJ_base (cylFT x)
    have hw_loop := idRecHomotopy_loop_base (Γ := Γ) x
    have hM_loop : ((toCoreAsSmallEquiv M_id).map (w.map (cylFT x))) =
        eqToHom (congrArg (toCoreAsSmallEquiv M_id).obj
          (Functor.congr_obj (idRecHomotopy_loop_δ0_disp (Γ := Γ)) x)) ≫
        (toCoreAsSmallEquiv M_id).map (loopMor (secBase.obj x)) ≫
        eqToHom (congrArg (toCoreAsSmallEquiv M_id).obj
          (Functor.congr_obj (idRecHomotopy_loop_δ1_disp (Γ := Γ)) x)).symm := by
      rw [hw_loop, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have hM_id_map := Functor.congr_hom hM_id (loopMor (secBase.obj x))
    have hφ_base : ((toCoreAsSmallEquiv (H ≫ J)).map (cylFT x)).base =
        eqToHom ((Functor.congr_obj hHJ_base (cylFF x)).trans
          ((congrArg (toCoreAsSmallEquiv M_id).obj
            (Functor.congr_obj (idRecHomotopy_loop_δ0_disp (Γ := Γ)) x)).trans
            (Functor.congr_obj hM_id (secBase.obj x)))) ≫
        (FunctorOperation.Id a0_tp a1_tp).map (loopMor (secBase.obj x)) ≫
        eqToHom ((Functor.congr_obj hHJ_base (cylTT x)).trans
          ((congrArg (toCoreAsSmallEquiv M_id).obj
            (Functor.congr_obj (idRecHomotopy_loop_δ1_disp (Γ := Γ)) x)).trans
            (Functor.congr_obj hM_id (secBase.obj x)))).symm := by
      change (toCoreAsSmallEquiv (H ≫ J) ⋙ PGrpd.forgetToGrpd).map (cylFT x) = _
      rw [hbase_w]
      dsimp only [Functor.comp_map]
      rw [hM_loop, hM_id_map]
      change eqToHom _ ≫ (eqToHom _ ≫ (eqToHom _ ≫ _ ≫ eqToHom _) ≫ eqToHom _) ≫ eqToHom _ =
        eqToHom _ ≫ _ ≫ eqToHom _
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hdisc_mor : ∀ {P Q : PGrpd.{1, 1}} {α β : Type 1}
        (hP : P.base = Grpd.of (Discrete α)) (hQ : Q.base = Grpd.of (Discrete β))
        (φ : P ⟶ Q) (F : Grpd.of (Discrete α) ⥤ Grpd.of (Discrete β))
        (hF : φ.base = eqToHom hP ≫ F ≫ eqToHom hQ.symm)
        (a : α) (ha : HEq P.fiber (Discrete.mk a)),
        HEq (F.obj (Discrete.mk a)) Q.fiber := by
      rintro ⟨base1, pf⟩ ⟨base2, qf⟩ α β hP hQ ⟨fb, ff⟩ F hF a ha
      dsimp only at hP hQ hF ha ⊢
      subst hP; subst hQ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hF
      subst hF
      cases eq_of_heq ha
      exact heq_of_eq (Discrete.ext (Discrete.eq_of_hom ff))
    -- Identify `P.fiber` with `Discrete.mk (𝟙 _)` via `hδ0`
    have hP_eq : (toCoreAsSmallEquiv (H ≫ J)).obj (cylFF x) =
        (toCoreAsSmallEquiv (I1.refl b hb)).obj x := by
      have h0 : cylinder.δ0.app Γ ⋙ toCoreAsSmallEquiv (H ≫ J) =
          toCoreAsSmallEquiv (I1.refl b hb) :=
        (toCoreAsSmallEquiv_apply_comp_left _ _).symm.trans (congrArg toCoreAsSmallEquiv hδ0)
      exact Functor.congr_obj h0 x
    have hQ_eq : (toCoreAsSmallEquiv (H ≫ J)).obj (cylTT x) =
        (toCoreAsSmallEquiv apLoop).obj x := by
      have h1 : cylinder.δ1.app Γ ⋙ toCoreAsSmallEquiv (H ≫ J) =
          toCoreAsSmallEquiv apLoop :=
        (toCoreAsSmallEquiv_apply_comp_left _ _).symm.trans (congrArg toCoreAsSmallEquiv hδ1)
      exact Functor.congr_obj h1 x
    have hobj_a1 : PGrpd.objFiber' a1_tp (secBase.obj x) =
        PGrpd.objFiber' a0_tp (secBase.obj x) := by
      have h1 := PGrpd.objFiber'_heq a1_tp (x := secBase.obj x)
      have h2 := PGrpd.objFiber'_heq a0_tp (x := secBase.obj x)
      have hf_eq : toCoreAsSmallEquiv f = circleRecSectionFunctor A b hb l hl :=
        Equiv.apply_symm_apply _ _
      have hxb : (secBase.obj x).base = x := by rw [secBase, U.sec_eq]; rfl
      have h3 : HEq ((toCoreAsSmallEquiv f).obj (secBase.obj x)).fiber
          (PGrpd.objFiber' (UId.pt_tp b hb) (secBase.obj x).base) := by
        rw [hf_eq]; rfl
      have h4 : HEq ((toCoreAsSmallEquiv (U1.disp circleTy ≫ b)).obj (secBase.obj x)).fiber
          (PGrpd.objFiber' (UId.pt_tp b hb) (secBase.obj x).base) := by
        have hcomp_obj : (toCoreAsSmallEquiv (U1.disp circleTy ≫ b)).obj (secBase.obj x) =
            (toCoreAsSmallEquiv b).obj (secBase.obj x).base :=
          Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left (U1.disp circleTy) b) (secBase.obj x)
        have haux_f : ∀ {P Q : PGrpd.{1, 1}}, P = Q → HEq P.fiber Q.fiber := by
          rintro _ _ rfl; rfl
        exact (haux_f hcomp_obj).trans
          (PGrpd.objFiber'_heq (UId.pt_tp b hb) (x := (secBase.obj x).base)).symm
      exact eq_of_heq (h1.trans (h3.trans (h4.symm.trans h2.symm)))
    -- Base fiber of `I1.refl b hb` at `x` is `Discrete.mk (eqToHom hobj_a1.symm)`!
    have hP_fib : HEq ((toCoreAsSmallEquiv (H ≫ J)).obj (cylFF x)).fiber
        (Discrete.mk (eqToHom hobj_a1.symm :
          PGrpd.objFiber' a0_tp (secBase.obj x) ⟶ PGrpd.objFiber' a1_tp (secBase.obj x))) := by
      have hrefl_eq : HEq ((toCoreAsSmallEquiv (I1.refl b hb)).obj x).fiber
          (Discrete.mk (𝟙 (PGrpd.objFiber' (UId.pt_tp b hb) x))) := by
        have hπb_pt : toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b) ⋙ PGrpd.forgetToGrpd =
            CategoryTheory.Prod.snd ↑Grpd.Interval ↑Γ ⋙ toCoreAsSmallEquiv A :=
          (UId.pt_tp.{1, 4} (Γ := cylinder.I.obj Γ) (A := cylinder.π.app Γ ≫ A)
            (cylinder.π.app Γ ≫ b) (by rw [Category.assoc]; exact congrArg (cylinder.π.app Γ ≫ ·) hb)).trans
            (toCoreAsSmallEquiv_apply_comp_left (cylinder.π.app Γ) A)
        have hfib1 : HEq ((toCoreAsSmallEquiv (I1.refl b hb)).obj x).fiber
            (Discrete.mk (PGrpd.objFiber' (FunctorOperation.Path.path_comp_forgetToGrpd hπb_pt) x).as) := by
          change HEq ((toCoreAsSmallEquiv (UPath.{1, 4}.path (cylinder.π.app Γ ≫ b)
            (by rw [Category.assoc, hb]))).obj x).fiber _
          dsimp [UPath, UId.path]
          rw [Equiv.apply_symm_apply]
          exact PGrpd.objFiber'_heq (FunctorOperation.Path.path_comp_forgetToGrpd hπb_pt)
        have hmf := FunctorOperation.Path.mapFiber_ft (A := toCoreAsSmallEquiv A) hπb_pt x
        have hπb_id : (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b)).map (cylFT x) = 𝟙 _ := by
          have hcomp := toCoreAsSmallEquiv_apply_comp_left (cylinder.π.app Γ) b
          have hm := Functor.congr_hom hcomp (cylFT x)
          have hid : (cylinder.π.app Γ ⋙ toCoreAsSmallEquiv b).map (cylFT x) = 𝟙 _ := by
            change (toCoreAsSmallEquiv b).map ((cylinder.π.app Γ).map (cylFT x)) = _
            rw [cylFT_proj]
            exact (toCoreAsSmallEquiv b).map_id x
          rw [hid] at hm
          have haux2 : ∀ {P₁ P₂ : PGrpd.{1, 1}} (hP : P₁ = P₂) (m : P₁ ⟶ P₁)
              (hm : m = eqToHom hP ≫ 𝟙 P₂ ≫ eqToHom hP.symm),
              m = 𝟙 P₁ := by
            rintro _ _ rfl m hm; simp at hm; exact hm
          exact haux2 (Functor.congr_obj hcomp (cylFF x)) _ hm
        have hmf_id : HEq (PGrpd.mapFiber (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b))
              (FunctorOperation.Path.ft x))
            (𝟙 (PGrpd.objFiber' (UId.pt_tp b hb) x)) := by
          have hcomp := toCoreAsSmallEquiv_apply_comp_left (cylinder.π.app Γ) b
          have hobj_eq : (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b)).obj (cylFF x) =
              (toCoreAsSmallEquiv b).obj x := Functor.congr_obj hcomp (cylFF x)
          have hfib_eq : HEq ((toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b)).obj (cylFF x)).fiber
              (PGrpd.objFiber' (UId.pt_tp b hb) x) :=
            (by rw [hobj_eq] : HEq ((toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b)).obj (cylFF x)).fiber
              ((toCoreAsSmallEquiv b).obj x).fiber).trans (PGrpd.objFiber'_heq (UId.pt_tp b hb) (x := x)).symm
          have haux_id : ∀ {X Y : Grpd.{1, 1}} (hXY : X = Y) {u : X} {v : Y} (huv : HEq u v),
              HEq (𝟙 u) (𝟙 v) := by
            rintro X _ rfl u v huv; cases eq_of_heq huv; rfl
          have haux_f : ∀ {P : PGrpd.{1, 1}} {m : P ⟶ P}, m = 𝟙 P → HEq m.fiber (𝟙 P.fiber) := by
            rintro P _ rfl; rfl
          have hbase_id : (PGrpd.mapFiber (toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b))
                (FunctorOperation.Path.ft x)) =
              ((toCoreAsSmallEquiv (cylinder.π.app Γ ≫ b)).map (cylFT x)).fiber := rfl
          rw [hbase_id]
          exact (haux_f hπb_id).trans (haux_id (congrArg Functor.Grothendieck.base hobj_eq |>.trans
            (Functor.congr_obj (UId.pt_tp b hb) x)) hfib_eq)
        have hdisc : ∀ {α β : Type 1} {u : α} {v : β}, HEq u v →
            HEq (Discrete.mk u) (Discrete.mk v) := by
          intro α β u v h; have hα := type_eq_of_heq h; subst hα; rw [eq_of_heq h]
        exact hfib1.trans (hdisc (hmf.symm.trans hmf_id))
      have hxb : (secBase.obj x).base = x := by rw [secBase, U.sec_eq]; rfl
      have haux : ∀ {X Y : Grpd.{1, 1}} (hXY : X = Y) (u v : X) (huv : u = v) (w : Y)
          (huw : HEq u w),
          HEq (Discrete.mk (𝟙 w)) (Discrete.mk (eqToHom huv.symm)) := by
        rintro _ _ rfl u _ rfl w huw
        cases eq_of_heq huw
        rfl
      have h1 := PGrpd.objFiber'_heq a0_tp (x := secBase.obj x)
      have h2 := PGrpd.objFiber'_heq (UId.pt_tp b hb) (x := x)
      have h3 : (toCoreAsSmallEquiv (U1.disp circleTy ≫ b)).obj (secBase.obj x) =
          (toCoreAsSmallEquiv b).obj x :=
        (Functor.congr_obj (toCoreAsSmallEquiv_apply_comp_left (U1.disp circleTy) b) (secBase.obj x)).trans
          (congrArg (toCoreAsSmallEquiv b).obj hxb)
      have huw : HEq (PGrpd.objFiber' a0_tp (secBase.obj x)) (PGrpd.objFiber' (UId.pt_tp b hb) x) :=
        h1.trans ((by rw [h3] : HEq ((toCoreAsSmallEquiv (U1.disp circleTy ≫ b)).obj (secBase.obj x)).fiber
          ((toCoreAsSmallEquiv b).obj x).fiber).trans h2.symm)
      exact (by rw [hP_eq] : HEq ((toCoreAsSmallEquiv (H ≫ J)).obj (cylFF x)).fiber
        ((toCoreAsSmallEquiv (I1.refl b hb)).obj x).fiber).trans
        (hrefl_eq.trans (haux (congrArg (toCoreAsSmallEquiv A).obj hxb) _ _ hobj_a1 _ huw))
    -- Apply `hdisc_mor`!
    have hF_Q := hdisc_mor
      ((Functor.congr_obj hHJ_base (cylFF x)).trans
        ((congrArg (toCoreAsSmallEquiv M_id).obj
          (Functor.congr_obj (idRecHomotopy_loop_δ0_disp (Γ := Γ)) x)).trans
          (Functor.congr_obj hM_id (secBase.obj x))))
      ((Functor.congr_obj hHJ_base (cylTT x)).trans
        ((congrArg (toCoreAsSmallEquiv M_id).obj
          (Functor.congr_obj (idRecHomotopy_loop_δ1_disp (Γ := Γ)) x)).trans
          (Functor.congr_obj hM_id (secBase.obj x))))
      ((toCoreAsSmallEquiv (H ≫ J)).map (cylFT x))
      ((FunctorOperation.Id a0_tp a1_tp).map (loopMor (secBase.obj x)))
      hφ_base
      (eqToHom hobj_a1.symm)
      hP_fib
    -- Evaluate `(FunctorOperation.Id a0_tp a1_tp).map (loopMor (secBase.obj x))` on `Discrete.mk (eqToHom hobj_a1.symm)`!
    have hF_id : (toCoreAsSmallEquiv (U1.disp circleTy ≫ A)).map (loopMor (secBase.obj x)) =
        𝟙 ((toCoreAsSmallEquiv (U1.disp circleTy ≫ A)).obj (secBase.obj x)) := by
      have hcomp := toCoreAsSmallEquiv_apply_comp_left (U1.disp (circleTy (Γ := Γ))) A
      have hm := Functor.congr_hom hcomp (loopMor (secBase.obj x))
      have hid : ((U1.disp circleTy : _ ⥤ _) ⋙ toCoreAsSmallEquiv A).map (loopMor (secBase.obj x)) =
          𝟙 _ := (toCoreAsSmallEquiv A).map_id (secBase.obj x).base
      rw [hid] at hm
      have haux2 : ∀ {X₁ X₂ : Grpd.{1, 1}} (hX : X₁ = X₂) (m : X₁ ⟶ X₁)
          (hm : m = eqToHom hX ≫ 𝟙 X₂ ≫ eqToHom hX.symm),
          m = 𝟙 X₁ := by
        rintro _ _ rfl m hm; simp at hm; exact hm
      exact haux2 (Functor.congr_obj hcomp (secBase.obj x)) _ hm
    have hmap_a0 : PGrpd.mapFiber' a0_tp (loopMor (secBase.obj x)) =
        eqToHom (by rw [hF_id]; rfl) := by
      have h1 := PGrpd.mapFiber'_heq a0_tp (loopMor (secBase.obj x))
      have hm1 : (toCoreAsSmallEquiv (U1.disp circleTy ≫ b)).map (loopMor (secBase.obj x)) = 𝟙 _ := by
        have hcomp := toCoreAsSmallEquiv_apply_comp_left (U1.disp (circleTy (Γ := Γ))) b
        have hm := Functor.congr_hom hcomp (loopMor (secBase.obj x))
        have hid : ((U1.disp circleTy : _ ⥤ _) ⋙ toCoreAsSmallEquiv b).map (loopMor (secBase.obj x)) =
            𝟙 _ := (toCoreAsSmallEquiv b).map_id (secBase.obj x).base
        rw [hid] at hm
        have haux2 : ∀ {P₁ P₂ : PGrpd.{1, 1}} (hP : P₁ = P₂) (m : P₁ ⟶ P₁)
            (hm : m = eqToHom hP ≫ 𝟙 P₂ ≫ eqToHom hP.symm),
            m = 𝟙 P₁ := by
          rintro _ _ rfl m hm; simp at hm; exact hm
        exact haux2 (Functor.congr_obj hcomp (secBase.obj x)) _ hm
      have haux_mf : ∀ {X Y : Grpd.{1, 1}} (hXY : X = Y) {F : X ⥤ X} (hF : F = 𝟙 X)
          {u : X} {v : Y} (huv : HEq u v) (m : F.obj u ⟶ u),
          HEq m (𝟙 v) → m = eqToHom (by rw [hF]; rfl) := by
        rintro X _ rfl _ rfl u v huv m hm
        cases eq_of_heq huv
        exact eq_of_heq hm
      have hfib_eq : HEq (PGrpd.objFiber' a0_tp (secBase.obj x))
          ((toCoreAsSmallEquiv (U1.disp circleTy ≫ b)).obj (secBase.obj x)).fiber :=
        PGrpd.objFiber'_heq a0_tp (x := secBase.obj x)
      exact haux_mf (Functor.congr_obj a0_tp (secBase.obj x)).symm hF_id hfib_eq _
        (h1.trans (by rw [hm1]; rfl))
    have hmap_a1 : HEq (PGrpd.mapFiber' a1_tp (loopMor (secBase.obj x)))
        (loopEndo A b hb l hl (secBase.obj x).base) := by
      have h1 := PGrpd.mapFiber'_heq a1_tp (loopMor (secBase.obj x))
      have hf_eq : toCoreAsSmallEquiv f = circleRecSectionFunctor A b hb l hl :=
        Equiv.apply_symm_apply _ _
      have h2 : HEq ((toCoreAsSmallEquiv f).map (loopMor (secBase.obj x))).fiber
          ((circleRecSectionFunctor A b hb l hl).map (loopMor (secBase.obj x))).fiber := by
        rw [hf_eq]
      have h3 : ((circleRecSectionFunctor A b hb l hl).map (loopMor (secBase.obj x))).fiber =
          ((toCoreAsSmallEquiv A).map (𝟙 (secBase.obj x).base)).map
            (zpowHom (loopEndo A b hb l hl (secBase.obj x).base) 1) ≫
          PGrpd.mapFiber' (UId.pt_tp b hb) (𝟙 (secBase.obj x).base) := by
        dsimp only [circleRecSectionFunctor, loopMor]
        rw [extCircleInt_loopPowMor]
        rfl
      rw [zpowHom_one, PGrpd.mapFiber'_id] at h3
      have h4 : HEq (((toCoreAsSmallEquiv A).map (𝟙 (secBase.obj x).base)).map
            (loopEndo A b hb l hl (secBase.obj x).base) ≫
            eqToHom (congrArg (fun G : _ ⥤ _ => G.obj _) ((toCoreAsSmallEquiv A).map_id (secBase.obj x).base)))
          (loopEndo A b hb l hl (secBase.obj x).base) := by
        have haux : ∀ {X : Grpd.{1, 1}} {F : X ⥤ X} (hF : F = 𝟙 X)
            {u : X} (m : u ⟶ u),
            HEq (F.map m ≫ eqToHom (congrArg (fun G : X ⥤ X => G.obj u) hF)) m := by
          rintro X _ rfl u m; simp [Grpd.id_eq_id]
        exact haux ((toCoreAsSmallEquiv A).map_id (secBase.obj x).base) _
      exact h1.trans (h2.trans ((by rw [h3] : HEq
        ((circleRecSectionFunctor A b hb l hl).map (loopMor (secBase.obj x))).fiber
        (((toCoreAsSmallEquiv A).map (𝟙 (secBase.obj x).base)).map
          (loopEndo A b hb l hl (secBase.obj x).base) ≫
          eqToHom (congrArg (fun G : _ ⥤ _ => G.obj _)
            ((toCoreAsSmallEquiv A).map_id (secBase.obj x).base)))).trans h4))
    -- Combine: `F.obj (Discrete.mk (eqToHom hobj_a1.symm))` has `.as` equal to `loopEndo A b hb l hl x`!
    have hF_eval : HEq (((FunctorOperation.Id a0_tp a1_tp).map (loopMor (secBase.obj x))).obj
          (Discrete.mk (eqToHom hobj_a1.symm)))
        ((toCoreAsSmallEquiv l).obj x).fiber := by
      have hF_id : (toCoreAsSmallEquiv (U1.disp circleTy ≫ A)).map (loopMor (secBase.obj x)) =
          𝟙 ((toCoreAsSmallEquiv (U1.disp circleTy ≫ A)).obj (secBase.obj x)) := by
        have hcomp := toCoreAsSmallEquiv_apply_comp_left (U1.disp (circleTy (Γ := Γ))) A
        have hm := Functor.congr_hom hcomp (loopMor (secBase.obj x))
        have hid : ((U1.disp circleTy : _ ⥤ _) ⋙ toCoreAsSmallEquiv A).map (loopMor (secBase.obj x)) =
            𝟙 _ := (toCoreAsSmallEquiv A).map_id (secBase.obj x).base
        rw [hid] at hm
        have haux2 : ∀ {X₁ X₂ : Grpd.{1, 1}} (hX : X₁ = X₂) (m : X₁ ⟶ X₁)
            (hm : m = eqToHom hX ≫ 𝟙 X₂ ≫ eqToHom hX.symm),
            m = 𝟙 X₁ := by
          rintro _ _ rfl m hm; simp at hm; exact hm
        exact haux2 (Functor.congr_obj hcomp (secBase.obj x)) _ hm
      have hxb : (secBase.obj x).base = x := by rw [secBase, U.sec_eq]; rfl
      have hdisc_heq : ∀ {α β : Type 1} {u : α} {v : β}, HEq u v →
          HEq (Discrete.mk u) (Discrete.mk v) := by
        intro α β u v h; have hα := type_eq_of_heq h; subst hα; rw [eq_of_heq h]
      have h1 : HEq (inv (PGrpd.mapFiber' a0_tp (loopMor (secBase.obj x))) ≫
            ((toCoreAsSmallEquiv (U1.disp circleTy ≫ A)).map (loopMor (secBase.obj x))).map
              (eqToHom hobj_a1.symm) ≫
            PGrpd.mapFiber' a1_tp (loopMor (secBase.obj x)))
          (loopEndo A b hb l hl (secBase.obj x).base) := by
        have haux : ∀ {X : Grpd.{1, 1}} {F : X ⥤ X} (hF : F = 𝟙 X)
            {u v : X} (huv : v = u)
            (m0 : F.obj u ⟶ u) (hm0 : m0 = eqToHom (by rw [hF]; rfl))
            (m1 : F.obj v ⟶ v) {Y : Grpd.{1, 1}} {w : Y} (e : w ⟶ w)
            (hm1 : HEq m1 e),
            HEq (inv m0 ≫ F.map (eqToHom huv.symm) ≫ m1) e := by
          rintro X _ rfl u _ rfl _ rfl m1 Y w e hm1
          simp only [eqToHom_refl, IsIso.inv_id, Grpd.id_eq_id, Functor.id_map]
          erw [Category.id_comp, Category.id_comp]
          exact hm1
        exact haux hF_id hobj_a1 _ hmap_a0 _ _ hmap_a1
      have h2 : HEq (loopEndo A b hb l hl (secBase.obj x).base) (loopEndo A b hb l hl x) := by
        rw [hxb]
      have h3 : HEq (Discrete.mk (loopEndo A b hb l hl x)) ((toCoreAsSmallEquiv l).obj x).fiber := by
        dsimp only [loopEndo]
        exact PGrpd.objFiber'_heq (UId.pt_tp l hl) (x := x)
      exact (hdisc_heq (h1.trans h2)).trans h3
    exact ((by rw [hQ_eq] : HEq ((toCoreAsSmallEquiv (H ≫ J)).obj (cylTT x)).fiber
      ((toCoreAsSmallEquiv apLoop).obj x).fiber).symm.trans (hF_Q.symm.trans hF_eval)).symm.symm
  apply PGrpd.Functor.hext
  · exact hbase
  · exact hobj
  · intro x y g
    have haux_hom : ∀ {X₁ X₂ Y₁ Y₂ : Grpd.{1, 1}}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂)
        (a₁ : X₁) (a₂ : X₂) (b₁ : Y₁) (b₂ : Y₂)
        (ha : HEq a₁ a₂) (hb : HEq b₁ b₂)
        (F₁ : X₁ ⟶ Y₁) (F₂ : X₂ ⟶ Y₂)
        (hF : F₁ = eqToHom hX ≫ F₂ ≫ eqToHom hY.symm)
        (α : Type 1) (hY₁ : Y₁ = Grpd.of (Discrete α))
        (m₁ : F₁.obj a₁ ⟶ b₁) (m₂ : F₂.obj a₂ ⟶ b₂),
        HEq m₁ m₂ := by
      rintro _ _ _ _ rfl rfl a _ b _ rfl rfl F₁ F₂ hF α rfl m₁ m₂
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hF
      subst hF
      exact heq_of_eq ((fun (u v : Discrete.Hom _ _) => by cases u; cases v; rfl) m₁ m₂)
    exact haux_hom (Functor.congr_obj hbase x) (Functor.congr_obj hbase y)
      _ _ _ _ (hobj x) (hobj y) _ _ (Functor.congr_hom hbase g)
      _ ((Functor.congr_obj hpt1 y).trans (Functor.congr_obj hId_bb y)) _ _

end GroupoidModel.Circle
