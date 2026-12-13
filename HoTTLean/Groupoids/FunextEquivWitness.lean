module

public import HoTTLean.Groupoids.FunextEquiv

/-!
# Closed Semantic Witness for Strong Function Extensionality (`HoTT0.funext₀₀`)

Given any semantic `happly₄ : FunextCtx.Γ₄.1 ⟶ uHomSeq[0].Tm` of type `Id f g → ∀ a, Id (f a) (g a)`
whose restriction along `reflInst f₃` is `lam (refl (unLam f₃))`, we construct:
1. `sec₁ : ∀ p : Id f g, Id (funext (happly p)) p` (via `jElim` + `UFunext.funext_refl`),
2. `sec₂ : ∀ k : (∀ a, Id (f a) (g a)), Id (happly (funext k)) k` (via `jElim` +
   `UFunext.happlyCubical_refl` + `UFunext.happlyCubical_funext`),
3. The 3-nested `Σ`-type `isEquivTy happly₄` and its inhabitant `isEquivWitness`,
4. The closed witness `funext₀₀Witness : 𝟙_ Ctx.{4} ⟶ uHomSeq[1].Tm` of type `funext₀₀T₀`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open Model.UnstructuredUniverse

namespace GroupoidModel

namespace FunextEquivCtx

open FunextCtx

/-! ### Context `Γ₃` helpers (for `jElim` base case) -/

abbrev A₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := d₃ ≫ A₂
abbrev Γ₃A : uHomSeq.CObj := Γ₃.snoc (by get_elem_tactic) A₃
def B₃ : Γ₃A.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].substWk d₃ A₂ A₃ rfl ≫ B₂

lemma PiB₃_eq : PiB₃ = (uHomSeq.polyPi 0 0).Pi B₃ :=
  ((uHomSeq.polyPi 0 0).Pi_comp d₃ A₂ rfl B₂).symm

lemma f₃_tp' : f₃ ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B₃ := f₃_tp.trans PiB₃_eq

def uf₃ : Γ₃A.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).unLam B₃ f₃ f₃_tp'
lemma uf₃_tp : uf₃ ≫ uHomSeq[0].tp = B₃ := (uHomSeq.polyPi 0 0).unLam_tp B₃ f₃ f₃_tp'

def IdFF₃ : Γ₃A.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id uf₃ uf₃ uf₃_tp uf₃_tp
def H₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi IdFF₃

def rfl_uf₃ : Γ₃.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).lam IdFF₃
    ((uHomSeq.idIntro 0).refl uf₃ uf₃_tp)
    ((uHomSeq.idIntro 0).refl_tp uf₃ uf₃_tp)

lemma rfl_uf₃_tp : rfl_uf₃ ≫ uHomSeq[0].tp = H₃ :=
  (uHomSeq.polyPi 0 0).lam_tp _ _ _

/-! ### Identity context `Γ₄Id` (`A, B, f, g, p : Id f g`) -/

abbrev Idfg₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).weakenId f₃ f₃_tp

lemma Idfg₄_eq : Idfg₄ = (uHomSeq.idIntro 0).Id f₄ g₄ f₄_tp g₄_tp := rfl

lemma K₅_eq_disp_Idfg₄ : K₅ = d₅ ≫ Idfg₄ :=
  (uHomSeq.idIntro 0).Id_comp d₅ f₄ g₄ f₄_tp g₄_tp

abbrev Γ₄Id : uHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) Idfg₄
abbrev dId : Γ₄Id.1 ⟶ Γ₄.1 := uHomSeq[0].disp Idfg₄
abbrev pId : Γ₄Id.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idfg₄
lemma pId_tp : pId ≫ uHomSeq[0].tp = dId ≫ Idfg₄ := uHomSeq[0].var_tp Idfg₄

abbrev HId : Γ₄Id.1 ⟶ uHomSeq[0].Ty := dId ≫ H₄
abbrev HapplyTy₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi HId

abbrev reflF₃ : Γ₃.1 ⟶ Γ₄Id.1 := (uHomSeq.idIntro 0).reflInst f₃ f₃_tp
abbrev secF₃ : Γ₃.1 ⟶ Γ₄.1 := uHomSeq[0].sec PiB₃ f₃ f₃_tp

lemma reflF₃_comp_dId : reflF₃ ≫ dId = secF₃ :=
  substCons_disp _ _ _ _ _

lemma reflF₃_comp_pId : reflF₃ ≫ pId = (uHomSeq.idIntro 0).refl f₃ f₃_tp :=
  substCons_var _ _ _ _ _

lemma secF₃_comp_d₄ : secF₃ ≫ d₄ = 𝟙 Γ₃.1 := sec_disp _ _ _ _
lemma secF₃_comp_f₄ : secF₃ ≫ f₄ = f₃ := by rw [← Category.assoc, secF₃_comp_d₄, Category.id_comp]
lemma secF₃_comp_g₄ : secF₃ ≫ g₄ = f₃ := sec_var _ _ _ _

lemma secF₃_comp_A₄ : secF₃ ≫ A₄ = A₃ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ A₂) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d₃) secF₃_comp_d₄).trans (Category.id_comp d₃)))))

lemma substWk_secF₃_comp_B₄ :
    uHomSeq[0].substWk secF₃ A₄ A₃ secF₃_comp_A₄ ≫ B₄ = B₃ := by
  dsimp only [B₄, B₃]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ B₂) ?_)
  apply (uHomSeq[0].disp_pullback A₂).hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans
        ((substWk_var _ _ _ _ _).trans (substWk_var _ _ _ _ _).symm))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ σ₄) (substWk_disp _ _ _ _ _)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (uHomSeq[0].disp A₃ ≫ ·)
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ d₃) secF₃_comp_d₄).trans (Category.id_comp d₃)))).trans
                (substWk_disp _ _ _ _ _).symm)))))

lemma idIntro_Id_congr {Γ : Ctx.{4}}
    {A A' : Γ ⟶ uHomSeq[0].Ty} (hA : A = A')
    {a0 a0' a1 a1' : Γ ⟶ uHomSeq[0].Tm} (h0 : a0 = a0') (h1 : a1 = a1')
    (ha0 : a0 ≫ uHomSeq[0].tp = A) (ha1 : a1 ≫ uHomSeq[0].tp = A)
    (ha0' : a0' ≫ uHomSeq[0].tp = A') (ha1' : a1' ≫ uHomSeq[0].tp = A') :
    (uHomSeq.idIntro 0).Id a0 a1 ha0 ha1 = (uHomSeq.idIntro 0).Id a0' a1' ha0' ha1' := by
  subst hA h0 h1; rfl

lemma substWk_comp_eqToHom {Γ₁ Γ₂ Γ₃ : Ctx.{4}}
    {σ : Γ₁ ⟶ Γ₂} {τ : Γ₂ ⟶ Γ₃} {ρ : Γ₁ ⟶ Γ₃} (hστ : σ ≫ τ = ρ)
    {A : Γ₃ ⟶ uHomSeq[0].Ty} {A₂ : Γ₂ ⟶ uHomSeq[0].Ty} (hA₂ : τ ≫ A = A₂)
    {A₁ : Γ₁ ⟶ uHomSeq[0].Ty} (hA₁ : σ ≫ A₂ = A₁) (hρA : ρ ≫ A = A₁) :
    uHomSeq[0].substWk σ A₂ (σ ≫ A₂) rfl ≫ uHomSeq[0].substWk τ A A₂ hA₂ =
      eqToHom (congrArg uHomSeq[0].ext hA₁) ≫ uHomSeq[0].substWk ρ A A₁ hρA := by
  subst hA₁ hA₂ hστ
  simp only [eqToHom_refl, Category.id_comp]
  apply (uHomSeq[0].disp_pullback A).hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans
        ((substWk_var _ _ _ _ _).trans (substWk_var _ _ _ _ _).symm))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ τ) (substWk_disp _ _ _ _ _)).trans
            ((Category.assoc _ _ _).trans (substWk_disp _ _ _ _ _).symm))))

private lemma polyPi_unLam_congr0 {Γ : Ctx.{4}} {A : Γ ⟶ uHomSeq[0].Ty}
    {B B' : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty} (hB : B = B')
    {f f' : Γ ⟶ uHomSeq[0].Tm} (hf : f = f')
    (hf_tp : f ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hf'_tp : f' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B') :
    (uHomSeq.polyPi 0 0).unLam B f hf_tp = (uHomSeq.polyPi 0 0).unLam B' f' hf'_tp := by
  subst hB hf; rfl

lemma secF₃_comp_H₄ : secF₃ ≫ H₄ = H₃ := by
  dsimp only [H₄, H₃]
  refine ((uHomSeq.polyPi 0 0).Pi_comp secF₃ A₄ secF₃_comp_A₄ IdFG₄).symm.trans (congrArg _ ?_)
  dsimp only [IdFG₄, IdFF₃]
  refine ((uHomSeq.idIntro 0).Id_comp (uHomSeq[0].substWk secF₃ A₄ A₃ secF₃_comp_A₄)
    uf₄ ug₄ uf₄_tp ug₄_tp).symm.trans ?_
  have huf : uHomSeq[0].substWk secF₃ A₄ A₃ secF₃_comp_A₄ ≫ uf₄ = uf₃ :=
    ((uHomSeq.polyPi 0 0).unLam_comp secF₃ secF₃_comp_A₄ f₄ f₄_tp').symm.trans
      (polyPi_unLam_congr0 substWk_secF₃_comp_B₄ secF₃_comp_f₄ _ f₃_tp')
  have hug : uHomSeq[0].substWk secF₃ A₄ A₃ secF₃_comp_A₄ ≫ ug₄ = uf₃ :=
    ((uHomSeq.polyPi 0 0).unLam_comp secF₃ secF₃_comp_A₄ g₄ g₄_tp').symm.trans
      (polyPi_unLam_congr0 substWk_secF₃_comp_B₄ secF₃_comp_g₄ _ f₃_tp')
  exact idIntro_Id_congr substWk_secF₃_comp_B₄ huf hug _ _ uf₃_tp uf₃_tp

lemma reflF₃_comp_HId : reflF₃ ≫ HId = H₃ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H₄) reflF₃_comp_dId).trans secF₃_comp_H₄)

lemma secF₃_comp_Idfg₄ : secF₃ ≫ Idfg₄ = (uHomSeq.idIntro 0).Id f₃ f₃ f₃_tp f₃_tp :=
  ((uHomSeq.idIntro 0).Id_comp secF₃ f₄ g₄ f₄_tp g₄_tp).symm.trans
    (idIntro_Id_congr
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ PiB₃) secF₃_comp_d₄).trans (Category.id_comp PiB₃)))
      secF₃_comp_f₄ secF₃_comp_g₄ _ _ f₃_tp f₃_tp)

lemma reflF₃_comp_dId_Idfg₄ :
    reflF₃ ≫ dId ≫ Idfg₄ = (uHomSeq.idIntro 0).Id f₃ f₃ f₃_tp f₃_tp :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Idfg₄) reflF₃_comp_dId).trans secF₃_comp_Idfg₄)

/-! ### Cubical `happly` over `Γ₄Id` -/

abbrev AId : Γ₄Id.1 ⟶ uHomSeq[0].Ty := dId ≫ A₄
abbrev Γ₄IdA : uHomSeq.CObj := Γ₄Id.snoc (by get_elem_tactic) AId
def BId : Γ₄IdA.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].substWk dId A₄ AId rfl ≫ B₄

abbrev fId : Γ₄Id.1 ⟶ uHomSeq[0].Tm := dId ≫ f₄
abbrev gId : Γ₄Id.1 ⟶ uHomSeq[0].Tm := dId ≫ g₄
abbrev PiBId : Γ₄Id.1 ⟶ uHomSeq[0].Ty := dId ≫ PiB₄

lemma PiBId_eq : PiBId = (uHomSeq.polyPi 0 0).Pi BId :=
  (congrArg (dId ≫ ·) PiB₄_eq).trans ((uHomSeq.polyPi 0 0).Pi_comp dId A₄ rfl B₄).symm

lemma fId_tp : fId ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi BId :=
  (Category.assoc _ _ _).trans ((congrArg (dId ≫ ·) f₄_tp).trans PiBId_eq)

lemma gId_tp : gId ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi BId :=
  (Category.assoc _ _ _).trans ((congrArg (dId ≫ ·) g₄_tp).trans PiBId_eq)

lemma pId_tp' : pId ≫ uHomSeq[0].tp = UPath.Path fId gId fId_tp gId_tp :=
  pId_tp.trans
    (((uHomSeq.idIntro 0).Id_comp dId f₄ g₄ f₄_tp g₄_tp).symm.trans
      (idIntro_Id_congr PiBId_eq rfl rfl _ _ fId_tp gId_tp))

def hcubId : Γ₄Id.1 ⟶ uHomSeq[0].Tm :=
  UFunext.happlyCubical.{0, 4} (uHomSeq.polyPi 0 0) BId fId_tp gId_tp pId pId_tp'

lemma hcubId_tp : hcubId ≫ uHomSeq[0].tp = HId := by
  dsimp only [hcubId]
  have h1 : UFunext.happlyCubical.{0, 4} (uHomSeq.polyPi 0 0) BId fId_tp gId_tp pId pId_tp' ≫
      uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi
        ((uHomSeq.idIntro 0).Id
          ((uHomSeq.polyPi 0 0).unLam BId fId fId_tp)
          ((uHomSeq.polyPi 0 0).unLam BId gId gId_tp)
          ((uHomSeq.polyPi 0 0).unLam_tp BId fId fId_tp)
          ((uHomSeq.polyPi 0 0).unLam_tp BId gId gId_tp)) :=
    UFunext.happlyCubical_tp.{0, 4} (uHomSeq.polyPi 0 0) BId fId_tp gId_tp pId pId_tp'
  refine h1.trans ?_
  dsimp only [HId, H₄]
  refine Eq.trans ?_ ((uHomSeq.polyPi 0 0).Pi_comp dId A₄ rfl IdFG₄)
  refine congrArg (uHomSeq.polyPi 0 0).Pi ?_
  dsimp only [IdFG₄]
  refine Eq.trans ?_ ((uHomSeq.idIntro 0).Id_comp (uHomSeq[0].substWk dId A₄ AId rfl)
    uf₄ ug₄ uf₄_tp ug₄_tp)
  have huf : (uHomSeq.polyPi 0 0).unLam BId fId fId_tp =
      uHomSeq[0].substWk dId A₄ AId rfl ≫ uf₄ :=
    (uHomSeq.polyPi 0 0).unLam_comp dId rfl f₄ f₄_tp'
  have hug : (uHomSeq.polyPi 0 0).unLam BId gId gId_tp =
      uHomSeq[0].substWk dId A₄ AId rfl ≫ ug₄ :=
    (uHomSeq.polyPi 0 0).unLam_comp dId rfl g₄ g₄_tp'
  exact idIntro_Id_congr rfl huf hug _ _ _ _

private lemma happlyCubical_congr0 {Γ : Ctx.{4}}
    {A A' : Γ ⟶ uHomSeq[0].Ty} (hA : A = A')
    {B : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty} {B' : uHomSeq[0].ext A' ⟶ uHomSeq[0].Ty}
    (hB : B = eqToHom (congrArg uHomSeq[0].ext hA) ≫ B')
    {f f' g g' p p' : Γ ⟶ uHomSeq[0].Tm} (hf : f = f') (hg : g = g') (hp : p = p')
    (hf1 : f ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hg1 : g ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hp1 : p ≫ uHomSeq[0].tp = UPath.Path f g hf1 hg1)
    (hf2 : f' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B')
    (hg2 : g' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B')
    (hp2 : p' ≫ uHomSeq[0].tp = UPath.Path f' g' hf2 hg2) :
    UFunext.happlyCubical.{0, 4} (uHomSeq.polyPi 0 0) B hf1 hg1 p hp1 =
    UFunext.happlyCubical.{0, 4} (uHomSeq.polyPi 0 0) B' hf2 hg2 p' hp2 := by
  subst hA hf hg hp
  simp only [eqToHom_refl, Category.id_comp] at hB
  subst hB; rfl

private lemma funext_congr0 {Γ : Ctx.{4}}
    {A A' : Γ ⟶ uHomSeq[0].Ty} (hA : A = A')
    {B : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty} {B' : uHomSeq[0].ext A' ⟶ uHomSeq[0].Ty}
    (hB : B = eqToHom (congrArg uHomSeq[0].ext hA) ≫ B')
    {f f' g g' h h' : Γ ⟶ uHomSeq[0].Tm} (hf : f = f') (hg : g = g') (hh : h = h')
    (hf1 : f ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hg1 : g ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    (hh1 : h ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi
      (UPath.Path ((uHomSeq.polyPi 0 0).unLam B f hf1) ((uHomSeq.polyPi 0 0).unLam B g hg1)
        ((uHomSeq.polyPi 0 0).unLam_tp B f hf1) ((uHomSeq.polyPi 0 0).unLam_tp B g hg1)))
    (hf2 : f' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B')
    (hg2 : g' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B')
    (hh2 : h' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi
      (UPath.Path ((uHomSeq.polyPi 0 0).unLam B' f' hf2) ((uHomSeq.polyPi 0 0).unLam B' g' hg2)
        ((uHomSeq.polyPi 0 0).unLam_tp B' f' hf2) ((uHomSeq.polyPi 0 0).unLam_tp B' g' hg2))) :
    UFunext.funext.{0, 4} (uHomSeq.polyPi 0 0) B hf1 hg1 h hh1 =
    UFunext.funext.{0, 4} (uHomSeq.polyPi 0 0) B' hf2 hg2 h' hh2 := by
  subst hA hf hg hh
  simp only [eqToHom_refl, Category.id_comp] at hB
  subst hB; rfl

lemma reflF₃_comp_hcubId : reflF₃ ≫ hcubId = rfl_uf₃ := by
  dsimp only [hcubId]
  refine (UFunext.happlyCubical_comp.{0, 4} reflF₃ (uHomSeq.polyPi 0 0) BId fId_tp gId_tp pId pId_tp').trans ?_
  have hA : reflF₃ ≫ AId = A₃ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A₄) reflF₃_comp_dId).trans secF₃_comp_A₄)
  have hB : uHomSeq[0].substWk reflF₃ AId (reflF₃ ≫ AId) rfl ≫ BId =
      eqToHom (congrArg uHomSeq[0].ext hA) ≫ B₃ := by
    rw [← substWk_secF₃_comp_B₄]
    dsimp only [BId]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B₄) (substWk_comp_eqToHom reflF₃_comp_dId rfl hA secF₃_comp_A₄)).trans
        (Category.assoc _ _ _))
  have hf : reflF₃ ≫ fId = f₃ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f₄) reflF₃_comp_dId).trans secF₃_comp_f₄)
  have hg : reflF₃ ≫ gId = f₃ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₄) reflF₃_comp_dId).trans secF₃_comp_g₄)
  have h3 : UFunext.happlyCubical.{0, 4} (uHomSeq.polyPi 0 0) B₃ f₃_tp' f₃_tp'
      ((uHomSeq.idIntro 0).refl f₃ f₃_tp') ((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp') = rfl_uf₃ :=
    UFunext.happlyCubical_refl.{0, 4} (uHomSeq.polyPi 0 0) B₃ f₃_tp'
  have hrf : (uHomSeq.idIntro 0).refl f₃ f₃_tp = (uHomSeq.idIntro 0).refl f₃ f₃_tp' := by
    have : ∀ {A A' : Γ₃.1 ⟶ uHomSeq[0].Ty} (h : A = A')
        (h1 : f₃ ≫ uHomSeq[0].tp = A) (h2 : f₃ ≫ uHomSeq[0].tp = A'),
        (uHomSeq.idIntro 0).refl f₃ h1 = (uHomSeq.idIntro 0).refl f₃ h2 := by
      intro A A' h h1 h2; subst h; rfl
    exact this PiB₃_eq f₃_tp f₃_tp'
  exact (happlyCubical_congr0 hA hB hf hg (reflF₃_comp_pId.trans hrf) _ _ _ f₃_tp' f₃_tp'
    ((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp')).trans h3

/-! ### `sec₁` and `sec₂` for any `happly₄` satisfying `happly₄_refl` -/

/-- `happly p` over `Γ₄Id`. -/
def hpId (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄Id.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).unLam HId happly₄ happly₄_tp

lemma hpId_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    hpId happly₄ happly₄_tp ≫ uHomSeq[0].tp = HId :=
  (uHomSeq.polyPi 0 0).unLam_tp HId happly₄ happly₄_tp

lemma dId_w₄_tp :
    (dId ≫ w₄) ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi (uHomSeq[0].substWk dId H₄ HId rfl ≫ K₅) :=
  (Category.assoc _ _ _).trans
    ((congrArg (dId ≫ ·) ((uHomSeq.polyPi 0 0).lam_tp K₅ fe₅ fe₅_tp)).trans
      ((uHomSeq.polyPi 0 0).Pi_comp dId H₄ rfl K₅).symm)

/-- `funext (happly p)` over `Γ₄Id`. -/
def fehpId (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄Id.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app (uHomSeq[0].substWk dId H₄ HId rfl ≫ K₅)
    (dId ≫ w₄) dId_w₄_tp (hpId happly₄ happly₄_tp) (hpId_tp happly₄ happly₄_tp)

lemma sec_substWk_disp_comp {Γ Δ : Ctx.{4}} {σ : Δ ⟶ Γ}
    {A : Γ ⟶ uHomSeq[0].Ty} {σA : Δ ⟶ uHomSeq[0].Ty} (eq : σ ≫ A = σA)
    {a : Δ ⟶ uHomSeq[0].Tm} (ha : a ≫ uHomSeq[0].tp = σA)
    {X : Ctx.{4}} (T : Γ ⟶ X) :
    uHomSeq[0].sec σA a ha ≫ uHomSeq[0].substWk σ A σA eq ≫ uHomSeq[0].disp A ≫ T = σ ≫ T := by
  rw [substWk_disp_assoc, sec_disp_assoc]

lemma fehpId_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    fehpId happly₄ happly₄_tp ≫ uHomSeq[0].tp = dId ≫ Idfg₄ := by
  dsimp only [fehpId, PolymorphicPi.app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (uHomSeq[0].sec HId (hpId happly₄ happly₄_tp) (hpId_tp happly₄ happly₄_tp) ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_tp (uHomSeq[0].substWk dId H₄ HId rfl ≫ K₅) (dId ≫ w₄) dId_w₄_tp)).trans ?_
  rw [K₅_eq_disp_Idfg₄]
  exact sec_substWk_disp_comp rfl (hpId_tp happly₄ happly₄_tp) Idfg₄

lemma reflF₃_comp_fehpId (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    reflF₃ ≫ fehpId happly₄ happly₄_tp = (uHomSeq.idIntro 0).refl f₃ f₃_tp := by
  dsimp only [fehpId, PolymorphicPi.app]
  have hun : (uHomSeq.polyPi 0 0).unLam (uHomSeq[0].substWk dId H₄ HId rfl ≫ K₅)
      (dId ≫ w₄) dId_w₄_tp = uHomSeq[0].substWk dId H₄ HId rfl ≫ fe₅ :=
    ((uHomSeq.polyPi 0 0).unLam_comp dId rfl w₄ ((uHomSeq.polyPi 0 0).lam_tp K₅ fe₅ fe₅_tp)).trans
      (congrArg (uHomSeq[0].substWk dId H₄ HId rfl ≫ ·)
        ((uHomSeq.polyPi 0 0).unLam_lam K₅ fe₅ fe₅_tp))
  refine (congrArg (reflF₃ ≫ ·)
    (congrArg (uHomSeq[0].sec HId (hpId happly₄ happly₄_tp) (hpId_tp happly₄ happly₄_tp) ≫ ·) hun)).trans ?_
  let τ : Γ₃.1 ⟶ Γ₅.1 := uHomSeq[0].substCons secF₃ H₄ rfl_uf₃ (rfl_uf₃_tp.trans secF₃_comp_H₄.symm)
  have hsec : reflF₃ ≫ uHomSeq[0].sec HId (hpId happly₄ happly₄_tp) (hpId_tp happly₄ happly₄_tp) ≫
      uHomSeq[0].substWk dId H₄ HId rfl = τ := by
    apply (uHomSeq[0].disp_pullback H₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (reflF₃ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans (sec_var _ _ _ _)))).trans
          (happly₄_refl.trans (substCons_var _ _ _ _ _).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (reflF₃ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ dId) (sec_disp _ _ _ _)).trans (Category.id_comp dId)))))).trans
          (reflF₃_comp_dId.trans (substCons_disp _ _ _ _ _).symm))
  have hstep : reflF₃ ≫ uHomSeq[0].sec HId (hpId happly₄ happly₄_tp) (hpId_tp happly₄ happly₄_tp) ≫
      uHomSeq[0].substWk dId H₄ HId rfl ≫ fe₅ = τ ≫ fe₅ :=
    (congrArg (reflF₃ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fe₅) hsec))
  refine hstep.trans ?_
  dsimp only [fe₅, uHomSeq_funext_zero]
  refine (UFunext.funext_comp.{0, 4} τ (uHomSeq.polyPi 0 0) B₅ f₅_tp' g₅_tp' h₅ h₅_tp').trans ?_
  have hτd₅ : τ ≫ d₅ = secF₃ := substCons_disp _ _ _ _ _
  have hτA : τ ≫ A₅ = A₃ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A₄) hτd₅).trans secF₃_comp_A₄)
  have hτB : uHomSeq[0].substWk τ A₅ (τ ≫ A₅) rfl ≫ B₅ =
      eqToHom (congrArg uHomSeq[0].ext hτA) ≫ B₃ := by
    rw [← substWk_secF₃_comp_B₄]
    dsimp only [B₅]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B₄) (substWk_comp_eqToHom hτd₅ rfl hτA secF₃_comp_A₄)).trans
        (Category.assoc _ _ _))
  have hτf : τ ≫ f₅ = f₃ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f₄) hτd₅).trans secF₃_comp_f₄)
  have hτg : τ ≫ g₅ = f₃ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₄) hτd₅).trans secF₃_comp_g₄)
  have hτh : τ ≫ h₅ = rfl_uf₃ := substCons_var _ _ _ _ _
  have h3 : UFunext.funext.{0, 4} (uHomSeq.polyPi 0 0) B₃ f₃_tp' f₃_tp' rfl_uf₃ rfl_uf₃_tp =
      (uHomSeq.idIntro 0).refl f₃ f₃_tp' :=
    UFunext.funext_refl.{0, 4} (uHomSeq.polyPi 0 0) B₃ f₃_tp'
  have hrf : (uHomSeq.idIntro 0).refl f₃ f₃_tp' = (uHomSeq.idIntro 0).refl f₃ f₃_tp := by
    have : ∀ {A A' : Γ₃.1 ⟶ uHomSeq[0].Ty} (h : A = A')
        (h1 : f₃ ≫ uHomSeq[0].tp = A) (h2 : f₃ ≫ uHomSeq[0].tp = A'),
        (uHomSeq.idIntro 0).refl f₃ h1 = (uHomSeq.idIntro 0).refl f₃ h2 := by
      intro A A' h h1 h2; subst h; rfl
    exact this PiB₃_eq.symm f₃_tp' f₃_tp
  exact (funext_congr0 hτA hτB hτf hτg hτh _ _ _ f₃_tp' f₃_tp' rfl_uf₃_tp).trans (h3.trans hrf)

/-- Motive `Id (funext (happly p)) p` over `Γ₄Id`. -/
def M₁ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄Id.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.idIntro 0).Id (fehpId happly₄ happly₄_tp) pId (fehpId_tp happly₄ happly₄_tp) pId_tp

/-- `∀ p : Id f g, Id (funext (happly p)) p` over `Γ₄`. -/
def sec₁ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) : Γ₄.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).lam (M₁ happly₄ happly₄_tp)
    ((uHomSeq.idElim 0 0).jElim f₃ f₃_tp (M₁ happly₄ happly₄_tp)
      ((uHomSeq.idIntro 0).refl ((uHomSeq.idIntro 0).refl f₃ f₃_tp)
        ((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp))
      (((uHomSeq.idIntro 0).refl_tp _ _).trans
        (((uHomSeq.idIntro 0).Id_comp reflF₃ (fehpId happly₄ happly₄_tp) pId
          (fehpId_tp happly₄ happly₄_tp) pId_tp).symm.trans
          (idIntro_Id_congr reflF₃_comp_dId_Idfg₄
            (reflF₃_comp_fehpId happly₄ happly₄_tp happly₄_refl)
            reflF₃_comp_pId _ _ _ _)).symm))
    ((uHomSeq.idElim 0 0).jElim_tp ..)

lemma sec₁_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    sec₁ happly₄ happly₄_tp happly₄_refl ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi (M₁ happly₄ happly₄_tp) :=
  (uHomSeq.polyPi 0 0).lam_tp _ _ _

/-- Motive `Id (happly p) (happlyCubical p)` over `Γ₄Id`. -/
def M₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄Id.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.idIntro 0).Id (hpId happly₄ happly₄_tp) hcubId (hpId_tp happly₄ happly₄_tp) hcubId_tp

/-- `Id (happly p) (happlyCubical p)` over `Γ₄Id` via `jElim`. -/
def hpEqCubId (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) : Γ₄Id.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.idElim 0 0).jElim f₃ f₃_tp (M₂ happly₄ happly₄_tp)
    ((uHomSeq.idIntro 0).refl rfl_uf₃ rfl_uf₃_tp)
    (((uHomSeq.idIntro 0).refl_tp _ _).trans
      (((uHomSeq.idIntro 0).Id_comp reflF₃ (hpId happly₄ happly₄_tp) hcubId
        (hpId_tp happly₄ happly₄_tp) hcubId_tp).symm.trans
        (idIntro_Id_congr reflF₃_comp_HId happly₄_refl reflF₃_comp_hcubId _ _ _ _)).symm)

lemma hpEqCubId_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    hpEqCubId happly₄ happly₄_tp happly₄_refl ≫ uHomSeq[0].tp = M₂ happly₄ happly₄_tp :=
  (uHomSeq.idElim 0 0).jElim_tp ..

/-- Substitution `Γ₅ ⟶ Γ₄Id` sending `p ↦ fe₅` (`funext k`). -/
def σfe : Γ₅.1 ⟶ Γ₄Id.1 :=
  uHomSeq[0].substCons d₅ Idfg₄ fe₅ (fe₅_tp.trans K₅_eq_disp_Idfg₄)

lemma σfe_comp_dId : σfe ≫ dId = d₅ := substCons_disp _ _ _ _ _
lemma σfe_comp_pId : σfe ≫ pId = fe₅ := substCons_var _ _ _ _ _

lemma d₅_happly₄_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    (d₅ ≫ happly₄) ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi (uHomSeq[0].substWk d₅ Idfg₄ K₅ K₅_eq_disp_Idfg₄.symm ≫ HId) :=
  (Category.assoc _ _ _).trans
    ((congrArg (d₅ ≫ ·) happly₄_tp).trans
      ((uHomSeq.polyPi 0 0).Pi_comp d₅ Idfg₄ K₅_eq_disp_Idfg₄.symm HId).symm)

/-- `happly (funext k)` over `Γ₅`. -/
def hfe₅ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₅.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app (uHomSeq[0].substWk d₅ Idfg₄ K₅ K₅_eq_disp_Idfg₄.symm ≫ HId)
    (d₅ ≫ happly₄) (d₅_happly₄_tp happly₄ happly₄_tp) fe₅ fe₅_tp

lemma hfe₅_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    hfe₅ happly₄ happly₄_tp ≫ uHomSeq[0].tp = d₅ ≫ H₄ := by
  dsimp only [hfe₅, PolymorphicPi.app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (uHomSeq[0].sec K₅ fe₅ fe₅_tp ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_tp (uHomSeq[0].substWk d₅ Idfg₄ K₅ K₅_eq_disp_Idfg₄.symm ≫ HId)
      (d₅ ≫ happly₄) (d₅_happly₄_tp happly₄ happly₄_tp))).trans ?_
  exact sec_substWk_disp_comp K₅_eq_disp_Idfg₄.symm fe₅_tp H₄

lemma σfe_comp_hpId (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    σfe ≫ hpId happly₄ happly₄_tp = hfe₅ happly₄ happly₄_tp := by
  dsimp only [hpId, hfe₅, PolymorphicPi.app]
  refine Eq.trans ?_ (congrArg (uHomSeq[0].sec K₅ fe₅ fe₅_tp ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_comp d₅ K₅_eq_disp_Idfg₄.symm happly₄ happly₄_tp).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  apply (uHomSeq[0].disp_pullback Idfg₄).hom_ext
  · exact σfe_comp_pId.trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans (sec_var _ _ _ _))).symm
  · exact σfe_comp_dId.trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ d₅) (sec_disp _ _ _ _)).trans (Category.id_comp d₅))))).symm

lemma σfe_comp_hcubId : σfe ≫ hcubId = h₅ := by
  dsimp only [hcubId]
  refine (UFunext.happlyCubical_comp.{0, 4} σfe (uHomSeq.polyPi 0 0) BId fId_tp gId_tp pId pId_tp').trans ?_
  have hA : σfe ≫ AId = A₅ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A₄) σfe_comp_dId)
  have hB : uHomSeq[0].substWk σfe AId (σfe ≫ AId) rfl ≫ BId =
      eqToHom (congrArg uHomSeq[0].ext hA) ≫ B₅ := by
    dsimp only [BId, B₅]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B₄) (substWk_comp_eqToHom σfe_comp_dId rfl hA rfl)).trans
        (Category.assoc _ _ _))
  have hf : σfe ≫ fId = f₅ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f₄) σfe_comp_dId)
  have hg : σfe ≫ gId = g₅ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g₄) σfe_comp_dId)
  refine (happlyCubical_congr0 hA hB hf hg σfe_comp_pId _ _ _ f₅_tp' g₅_tp'
    (UFunext.funext_tp.{0, 4} (uHomSeq.polyPi 0 0) B₅ f₅_tp' g₅_tp' h₅ h₅_tp')).trans ?_
  exact UFunext.happlyCubical_funext.{0, 4} (uHomSeq.polyPi 0 0) B₅ f₅_tp' g₅_tp' h₅ h₅_tp'

/-- Motive `Id (happly (funext k)) k` over `Γ₅`. -/
def N₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₅.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.idIntro 0).Id (hfe₅ happly₄ happly₄_tp) h₅ (hfe₅_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp H₄)

/-- `∀ k : H₄, Id (happly (funext k)) k` over `Γ₄`. -/
def sec₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) : Γ₄.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).lam (N₂ happly₄ happly₄_tp)
    (σfe ≫ hpEqCubId happly₄ happly₄_tp happly₄_refl)
    ((Category.assoc _ _ _).trans
      ((congrArg (σfe ≫ ·) (hpEqCubId_tp happly₄ happly₄_tp happly₄_refl)).trans
        (((uHomSeq.idIntro 0).Id_comp σfe (hpId happly₄ happly₄_tp) hcubId
          (hpId_tp happly₄ happly₄_tp) hcubId_tp).symm.trans
          (idIntro_Id_congr ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H₄) σfe_comp_dId))
            (σfe_comp_hpId happly₄ happly₄_tp) σfe_comp_hcubId _ _ _ _))))

lemma sec₂_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    sec₂ happly₄ happly₄_tp happly₄_refl ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi (N₂ happly₄ happly₄_tp) :=
  (uHomSeq.polyPi 0 0).lam_tp _ _ _

/-! ### 3-nested `Σ`-type `isEquiv₀₀ happly₄` and its inhabitant -/

abbrev Γ₄₁ : uHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) T₄
abbrev d₄₁ : Γ₄₁.1 ⟶ Γ₄.1 := uHomSeq[0].disp T₄
abbrev inv₁₄₁ : Γ₄₁.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var T₄

abbrev T₄₁ : Γ₄₁.1 ⟶ uHomSeq[0].Ty := d₄₁ ≫ T₄
abbrev Γ₄₂ : uHomSeq.CObj := Γ₄₁.snoc (by get_elem_tactic) T₄₁
abbrev d₄₂ : Γ₄₂.1 ⟶ Γ₄₁.1 := uHomSeq[0].disp T₄₁
abbrev σ₄₂ : Γ₄₂.1 ⟶ Γ₄.1 := d₄₂ ≫ d₄₁
abbrev inv₁₄₂ : Γ₄₂.1 ⟶ uHomSeq[0].Tm := d₄₂ ≫ inv₁₄₁
abbrev inv₂₄₂ : Γ₄₂.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var T₄₁

abbrev Idfg₄₂ : Γ₄₂.1 ⟶ uHomSeq[0].Ty := σ₄₂ ≫ Idfg₄
abbrev H₄₂ : Γ₄₂.1 ⟶ uHomSeq[0].Ty := σ₄₂ ≫ H₄

abbrev Γ₄₂Id : uHomSeq.CObj := Γ₄₂.snoc (by get_elem_tactic) Idfg₄₂
abbrev d₄₂Id : Γ₄₂Id.1 ⟶ Γ₄₂.1 := uHomSeq[0].disp Idfg₄₂
abbrev p₄₂Id : Γ₄₂Id.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var Idfg₄₂

abbrev Γ₄₂H : uHomSeq.CObj := Γ₄₂.snoc (by get_elem_tactic) H₄₂
abbrev d₄₂H : Γ₄₂H.1 ⟶ Γ₄₂.1 := uHomSeq[0].disp H₄₂
abbrev k₄₂H : Γ₄₂H.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var H₄₂

lemma inv₁₄₂_tp : inv₁₄₂ ≫ uHomSeq[0].tp = σ₄₂ ≫ T₄ :=
  (Category.assoc _ _ _).trans ((congrArg (d₄₂ ≫ ·) (uHomSeq[0].var_tp T₄)).trans (Category.assoc _ _ _).symm)

lemma inv₂₄₂_tp : inv₂₄₂ ≫ uHomSeq[0].tp = σ₄₂ ≫ T₄ :=
  (uHomSeq[0].var_tp T₄₁).trans (Category.assoc _ _ _).symm

lemma app_comp0 {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    {A : Γ ⟶ uHomSeq[0].Ty} {σA : Δ ⟶ uHomSeq[0].Ty} (hA : σ ≫ A = σA)
    {B : uHomSeq[0].ext A ⟶ uHomSeq[0].Ty} {B' : uHomSeq[0].ext σA ⟶ uHomSeq[0].Ty}
    (hB : uHomSeq[0].substWk σ A σA hA ≫ B = B')
    {f : Γ ⟶ uHomSeq[0].Tm} (hf : f ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B)
    {f' : Δ ⟶ uHomSeq[0].Tm} (hf' : f' ≫ uHomSeq[0].tp = (uHomSeq.polyPi 0 0).Pi B')
    (hff' : σ ≫ f = f')
    {a : Γ ⟶ uHomSeq[0].Tm} (ha : a ≫ uHomSeq[0].tp = A)
    {a' : Δ ⟶ uHomSeq[0].Tm} (ha' : a' ≫ uHomSeq[0].tp = σA)
    (haa' : σ ≫ a = a') :
    σ ≫ (uHomSeq.polyPi 0 0).app B f hf a ha = (uHomSeq.polyPi 0 0).app B' f' hf' a' ha' := by
  dsimp only [PolymorphicPi.app]
  have hsec : σ ≫ uHomSeq[0].sec A a ha = uHomSeq[0].sec σA a' ha' ≫ uHomSeq[0].substWk σ A σA hA := by
    apply (uHomSeq[0].disp_pullback A).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (σ ≫ ·) (sec_var _ _ _ _)).trans
          (haa'.trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans (sec_var _ _ _ _))).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (σ ≫ ·) (sec_disp _ _ _ _)).trans
          ((Category.comp_id σ).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ σ) (sec_disp _ _ _ _)).trans (Category.id_comp σ))))).symm))
  have hun : uHomSeq[0].substWk σ A σA hA ≫ (uHomSeq.polyPi 0 0).unLam B f hf =
      (uHomSeq.polyPi 0 0).unLam B' f' hf' :=
    ((uHomSeq.polyPi 0 0).unLam_comp σ hA f hf).symm.trans (polyPi_unLam_congr0 hB hff' _ hf')
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (uHomSeq.polyPi 0 0).unLam B f hf) hsec).trans
      ((Category.assoc _ _ _).trans (congrArg (uHomSeq[0].sec σA a' ha' ≫ ·) hun)))

/-- `happly p` over `Γ₄₂Id`. -/
def happly_p₄₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₂Id.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app
    (uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) Idfg₄ (d₄₂Id ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId)
    ((d₄₂Id ≫ σ₄₂) ≫ happly₄)
    ((Category.assoc _ _ _).trans
      ((congrArg ((d₄₂Id ≫ σ₄₂) ≫ ·) happly₄_tp).trans
        ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂Id ≫ σ₄₂) Idfg₄ (Category.assoc _ _ _) HId).symm))
    p₄₂Id (uHomSeq[0].var_tp Idfg₄₂)

lemma happly_p₄₂_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    happly_p₄₂ happly₄ happly₄_tp ≫ uHomSeq[0].tp = d₄₂Id ≫ H₄₂ := by
  dsimp only [happly_p₄₂, PolymorphicPi.app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (uHomSeq[0].sec (d₄₂Id ≫ Idfg₄₂) p₄₂Id (uHomSeq[0].var_tp Idfg₄₂) ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_tp
      (uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) Idfg₄ (d₄₂Id ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId)
      ((d₄₂Id ≫ σ₄₂) ≫ happly₄) _)).trans ?_
  exact (sec_substWk_disp_comp (Category.assoc _ _ _) (uHomSeq[0].var_tp Idfg₄₂) H₄).trans
    (Category.assoc _ _ _)

/-- `inv₁ (happly p)` over `Γ₄₂Id`. -/
def inv₁_happly_p₄₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₂Id.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app
    (uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅)
    (d₄₂Id ≫ inv₁₄₂)
    ((Category.assoc _ _ _).trans
      ((congrArg (d₄₂Id ≫ ·) inv₁₄₂_tp).trans
        ((Category.assoc _ _ _).symm.trans
          ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂Id ≫ σ₄₂) H₄ (Category.assoc _ _ _) K₅).symm)))
    (happly_p₄₂ happly₄ happly₄_tp) (happly_p₄₂_tp happly₄ happly₄_tp)

lemma inv₁_happly_p₄₂_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    inv₁_happly_p₄₂ happly₄ happly₄_tp ≫ uHomSeq[0].tp = d₄₂Id ≫ Idfg₄₂ := by
  dsimp only [inv₁_happly_p₄₂, PolymorphicPi.app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (uHomSeq[0].sec (d₄₂Id ≫ H₄₂) (happly_p₄₂ happly₄ happly₄_tp)
      (happly_p₄₂_tp happly₄ happly₄_tp) ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_tp
      (uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅)
      (d₄₂Id ≫ inv₁₄₂) _)).trans ?_
  rw [K₅_eq_disp_Idfg₄]
  exact (sec_substWk_disp_comp (Category.assoc _ _ _) (happly_p₄₂_tp happly₄ happly₄_tp) Idfg₄).trans
    (Category.assoc _ _ _)

/-- `S₁ := ∀ (p : Idfg₄₂), Id (inv₁ (happly p)) p` over `Γ₄₂`. -/
def S₁Ty (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₂.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi
    ((uHomSeq.idIntro 0).Id (inv₁_happly_p₄₂ happly₄ happly₄_tp) p₄₂Id
      (inv₁_happly_p₄₂_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp Idfg₄₂))

/-- `inv₂ k` over `Γ₄₂H`. -/
def inv₂_k₄₂ : Γ₄₂H.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app
    (uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅)
    (d₄₂H ≫ inv₂₄₂)
    ((Category.assoc _ _ _).trans
      ((congrArg (d₄₂H ≫ ·) inv₂₄₂_tp).trans
        ((Category.assoc _ _ _).symm.trans
          ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂H ≫ σ₄₂) H₄ (Category.assoc _ _ _) K₅).symm)))
    k₄₂H (uHomSeq[0].var_tp H₄₂)

lemma inv₂_k₄₂_tp : inv₂_k₄₂ ≫ uHomSeq[0].tp = d₄₂H ≫ Idfg₄₂ := by
  dsimp only [inv₂_k₄₂, PolymorphicPi.app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (uHomSeq[0].sec (d₄₂H ≫ H₄₂) k₄₂H (uHomSeq[0].var_tp H₄₂) ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_tp
      (uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅)
      (d₄₂H ≫ inv₂₄₂) _)).trans ?_
  rw [K₅_eq_disp_Idfg₄]
  exact (sec_substWk_disp_comp (Category.assoc _ _ _) (uHomSeq[0].var_tp H₄₂) Idfg₄).trans
    (Category.assoc _ _ _)

/-- `happly (inv₂ k)` over `Γ₄₂H`. -/
def happly_inv₂_k₄₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₂H.1 ⟶ uHomSeq[0].Tm :=
  (uHomSeq.polyPi 0 0).app
    (uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId)
    ((d₄₂H ≫ σ₄₂) ≫ happly₄)
    ((Category.assoc _ _ _).trans
      ((congrArg ((d₄₂H ≫ σ₄₂) ≫ ·) happly₄_tp).trans
        ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂H ≫ σ₄₂) Idfg₄ (Category.assoc _ _ _) HId).symm))
    inv₂_k₄₂ inv₂_k₄₂_tp

lemma happly_inv₂_k₄₂_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    happly_inv₂_k₄₂ happly₄ happly₄_tp ≫ uHomSeq[0].tp = d₄₂H ≫ H₄₂ := by
  dsimp only [happly_inv₂_k₄₂, PolymorphicPi.app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (uHomSeq[0].sec (d₄₂H ≫ Idfg₄₂) inv₂_k₄₂ inv₂_k₄₂_tp ≫ ·)
    ((uHomSeq.polyPi 0 0).unLam_tp
      (uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId)
      ((d₄₂H ≫ σ₄₂) ≫ happly₄) _)).trans ?_
  exact (sec_substWk_disp_comp (Category.assoc _ _ _) inv₂_k₄₂_tp H₄).trans
    (Category.assoc _ _ _)

/-- `S₂ := ∀ (k : H₄₂), Id (happly (inv₂ k)) k` over `Γ₄₂`. -/
def S₂Ty (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₂.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi
    ((uHomSeq.idIntro 0).Id (happly_inv₂_k₄₂ happly₄ happly₄_tp) k₄₂H
      (happly_inv₂_k₄₂_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp H₄₂))

/-- 3-nested `Σ`-type `isEquiv₀₀ happly₄` over `Γ₄`. -/
def Sig₃Ty (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₂.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (uHomSeq[0].disp (S₁Ty happly₄ happly₄_tp) ≫ S₂Ty happly₄ happly₄_tp)

def Sig₂Ty (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄₁.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (Sig₃Ty happly₄ happly₄_tp)

def isEquivTy (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₄.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polySig 0 0).Sig (Sig₂Ty happly₄ happly₄_tp)

/-! ### Substitution `Γ₄ ⟶ Γ₄₂` setting `inv₁ := w₄, inv₂ := w₄` -/

abbrev secW₁ : Γ₄.1 ⟶ Γ₄₁.1 := uHomSeq[0].sec T₄ w₄ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev secW₂ : Γ₄.1 ⟶ Γ₄₂.1 :=
  uHomSeq[0].substCons secW₁ T₄₁ w₄
    (((uHomSeq.polyPi 0 0).lam_tp ..).trans
      ((Category.id_comp T₄).symm.trans
        ((congrArg (· ≫ T₄) (sec_disp _ _ _ _).symm).trans (Category.assoc _ _ _))))

lemma secW₂_comp_σ₄₂ : secW₂ ≫ σ₄₂ = 𝟙 Γ₄.1 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ d₄₁) (substCons_disp _ _ _ _ _)).trans (sec_disp _ _ _ _))

lemma secW₂_comp_inv₁ : secW₂ ≫ inv₁₄₂ = w₄ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ inv₁₄₁) (substCons_disp _ _ _ _ _)).trans (sec_var _ _ _ _))

lemma secW₂_comp_inv₂ : secW₂ ≫ inv₂₄₂ = w₄ := substCons_var _ _ _ _ _

lemma secW₂_comp_S₁Ty (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    secW₂ ≫ S₁Ty happly₄ happly₄_tp = (uHomSeq.polyPi 0 0).Pi (M₁ happly₄ happly₄_tp) := by
  dsimp only [S₁Ty]
  have hIdfg : secW₂ ≫ Idfg₄₂ = Idfg₄ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Idfg₄) secW₂_comp_σ₄₂).trans (Category.id_comp _))
  refine ((uHomSeq.polyPi 0 0).Pi_comp secW₂ Idfg₄₂ hIdfg _).symm.trans (congrArg (uHomSeq.polyPi 0 0).Pi ?_)
  let sw := uHomSeq[0].substWk secW₂ Idfg₄₂ Idfg₄ hIdfg
  have hsw_d : sw ≫ d₄₂Id ≫ σ₄₂ = dId :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ₄₂) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (dId ≫ ·) secW₂_comp_σ₄₂).trans (Category.comp_id _))))
  have hsw_p : sw ≫ p₄₂Id = pId := substWk_var _ _ _ _ _
  have hsw_hp : sw ≫ happly_p₄₂ happly₄ happly₄_tp = hpId happly₄ happly₄_tp := by
    dsimp only [happly_p₄₂, hpId, PolymorphicPi.app]
    refine (congrArg (sw ≫ ·) (congrArg (uHomSeq[0].sec _ _ _ ≫ ·)
      ((uHomSeq.polyPi 0 0).unLam_comp (d₄₂Id ≫ σ₄₂) (Category.assoc _ _ _) happly₄ happly₄_tp))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (uHomSeq.polyPi 0 0).unLam HId happly₄ happly₄_tp) ?_).trans (Category.id_comp _)
    apply (uHomSeq[0].disp_pullback Idfg₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (sw ≫ ·) (sec_var _ _ _ _)).trans (hsw_p.trans (Category.id_comp _).symm))))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (d₄₂Id ≫ σ₄₂))
              ((Category.assoc _ _ _).trans
                ((congrArg (sw ≫ ·) (sec_disp _ _ _ _)).trans (Category.comp_id sw)))).trans
              (hsw_d.trans (Category.id_comp _).symm))))
  have hH_sw : sw ≫ d₄₂Id ≫ H₄₂ = HId :=
    (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H₄) hsw_d))
  have hK_sw : uHomSeq[0].substWk sw (d₄₂Id ≫ H₄₂) HId hH_sw ≫
      uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅ =
      uHomSeq[0].substWk dId H₄ HId rfl ≫ K₅ := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ K₅) ?_)
    apply (uHomSeq[0].disp_pullback H₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans
          ((substWk_var _ _ _ _ _).trans (substWk_var _ _ _ _ _).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (d₄₂Id ≫ σ₄₂)) (substWk_disp _ _ _ _ _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (uHomSeq[0].disp HId ≫ ·) hsw_d).trans (substWk_disp _ _ _ _ _).symm)))))
  have hsw_inv1 : sw ≫ d₄₂Id ≫ inv₁₄₂ = dId ≫ w₄ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ inv₁₄₂) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (dId ≫ ·) secW₂_comp_inv₁)))
  have hsw_inv : sw ≫ inv₁_happly_p₄₂ happly₄ happly₄_tp = fehpId happly₄ happly₄_tp :=
    app_comp0 sw hH_sw hK_sw _ dId_w₄_tp hsw_inv1 _ (hpId_tp happly₄ happly₄_tp) hsw_hp
  refine ((uHomSeq.idIntro 0).Id_comp sw (inv₁_happly_p₄₂ happly₄ happly₄_tp) p₄₂Id
    (inv₁_happly_p₄₂_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp Idfg₄₂)).symm.trans ?_
  exact idIntro_Id_congr
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Idfg₄₂) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (dId ≫ ·) hIdfg))))
    hsw_inv hsw_p _ _ (fehpId_tp happly₄ happly₄_tp) pId_tp

lemma secW₂_comp_S₂Ty (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    secW₂ ≫ S₂Ty happly₄ happly₄_tp = (uHomSeq.polyPi 0 0).Pi (N₂ happly₄ happly₄_tp) := by
  dsimp only [S₂Ty]
  have hH : secW₂ ≫ H₄₂ = H₄ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H₄) secW₂_comp_σ₄₂).trans (Category.id_comp _))
  refine ((uHomSeq.polyPi 0 0).Pi_comp secW₂ H₄₂ hH _).symm.trans (congrArg (uHomSeq.polyPi 0 0).Pi ?_)
  let sw := uHomSeq[0].substWk secW₂ H₄₂ H₄ hH
  have hsw_d : sw ≫ d₄₂H ≫ σ₄₂ = d₅ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ₄₂) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (d₅ ≫ ·) secW₂_comp_σ₄₂).trans (Category.comp_id _))))
  have hsw_k : sw ≫ k₄₂H = h₅ := substWk_var _ _ _ _ _
  have hH_sw : sw ≫ d₄₂H ≫ H₄₂ = d₅ ≫ H₄ :=
    (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H₄) hsw_d))
  have hK_sw : uHomSeq[0].substWk sw (d₄₂H ≫ H₄₂) (d₅ ≫ H₄) hH_sw ≫
      uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅ =
      uHomSeq[0].substWk d₅ H₄ (d₅ ≫ H₄) rfl ≫ K₅ := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ K₅) ?_)
    apply (uHomSeq[0].disp_pullback H₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans
          ((substWk_var _ _ _ _ _).trans (substWk_var _ _ _ _ _).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (d₄₂H ≫ σ₄₂)) (substWk_disp _ _ _ _ _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (uHomSeq[0].disp (d₅ ≫ H₄) ≫ ·) hsw_d).trans (substWk_disp _ _ _ _ _).symm)))))
  have hsw_i2 : sw ≫ d₄₂H ≫ inv₂₄₂ = d₅ ≫ w₄ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ inv₂₄₂) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (d₅ ≫ ·) secW₂_comp_inv₂)))
  have hd₅_w₄_tp : (d₅ ≫ w₄) ≫ uHomSeq[0].tp =
      (uHomSeq.polyPi 0 0).Pi (uHomSeq[0].substWk d₅ H₄ (d₅ ≫ H₄) rfl ≫ K₅) :=
    (Category.assoc _ _ _).trans
      ((congrArg (d₅ ≫ ·) ((uHomSeq.polyPi 0 0).lam_tp K₅ fe₅ fe₅_tp)).trans
        ((uHomSeq.polyPi 0 0).Pi_comp d₅ H₄ rfl K₅).symm)
  have hsw_inv2 : sw ≫ inv₂_k₄₂ = fe₅ := by
    refine (app_comp0 sw hH_sw hK_sw _ hd₅_w₄_tp hsw_i2 _ (uHomSeq[0].var_tp H₄) hsw_k).trans ?_
    dsimp only [PolymorphicPi.app]
    have hun : (uHomSeq.polyPi 0 0).unLam (uHomSeq[0].substWk d₅ H₄ (d₅ ≫ H₄) rfl ≫ K₅)
        (d₅ ≫ w₄) hd₅_w₄_tp = uHomSeq[0].substWk d₅ H₄ (d₅ ≫ H₄) rfl ≫ fe₅ :=
      ((uHomSeq.polyPi 0 0).unLam_comp d₅ rfl w₄ ((uHomSeq.polyPi 0 0).lam_tp K₅ fe₅ fe₅_tp)).trans
        (congrArg (uHomSeq[0].substWk d₅ H₄ (d₅ ≫ H₄) rfl ≫ ·)
          ((uHomSeq.polyPi 0 0).unLam_lam K₅ fe₅ fe₅_tp))
    refine (congrArg (uHomSeq[0].sec (d₅ ≫ H₄) h₅ (uHomSeq[0].var_tp H₄) ≫ ·) hun).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fe₅) ?_).trans (Category.id_comp _))
    apply (uHomSeq[0].disp_pullback H₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans ((sec_var _ _ _ _).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ d₅) (sec_disp _ _ _ _)).trans ((Category.id_comp _).trans (Category.id_comp _).symm))))
  have hIdfg_sw : sw ≫ d₄₂H ≫ Idfg₄₂ = K₅ :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Idfg₄) hsw_d).trans K₅_eq_disp_Idfg₄.symm))
  have hHId_sw : uHomSeq[0].substWk sw (d₄₂H ≫ Idfg₄₂) K₅ hIdfg_sw ≫
      uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId =
      uHomSeq[0].substWk d₅ Idfg₄ K₅ K₅_eq_disp_Idfg₄.symm ≫ HId := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ HId) ?_)
    apply (uHomSeq[0].disp_pullback Idfg₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var _ _ _ _ _)).trans
          ((substWk_var _ _ _ _ _).trans (substWk_var _ _ _ _ _).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (d₄₂H ≫ σ₄₂)) (substWk_disp _ _ _ _ _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (uHomSeq[0].disp K₅ ≫ ·) hsw_d).trans (substWk_disp _ _ _ _ _).symm)))))
  have hsw_hfe : sw ≫ happly_inv₂_k₄₂ happly₄ happly₄_tp = hfe₅ happly₄ happly₄_tp :=
    app_comp0 sw hIdfg_sw hHId_sw _ (d₅_happly₄_tp happly₄ happly₄_tp)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ happly₄) hsw_d)) _ fe₅_tp hsw_inv2
  refine ((uHomSeq.idIntro 0).Id_comp sw (happly_inv₂_k₄₂ happly₄ happly₄_tp) k₄₂H
    (happly_inv₂_k₄₂_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp H₄₂)).symm.trans ?_
  exact idIntro_Id_congr
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ H₄₂) (substWk_disp _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (d₅ ≫ ·) hH))))
    hsw_hfe hsw_k _ _ (hfe₅_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp H₄)

/-- Inhabitant of `isEquivTy happly₄` over `Γ₄`: `⟨w₄, ⟨w₄, ⟨sec₁, sec₂⟩⟩⟩`. -/
def isEquivWitness (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) : Γ₄.1 ⟶ uHomSeq[0].Tm :=
  let pair₃ : Γ₄.1 ⟶ uHomSeq[0].Tm :=
    (uHomSeq.polySig 0 0).pair
      (uHomSeq[0].substWk secW₂ (S₁Ty happly₄ happly₄_tp)
        ((uHomSeq.polyPi 0 0).Pi (M₁ happly₄ happly₄_tp)) (secW₂_comp_S₁Ty happly₄ happly₄_tp) ≫
        uHomSeq[0].disp (S₁Ty happly₄ happly₄_tp) ≫ S₂Ty happly₄ happly₄_tp)
      (sec₁ happly₄ happly₄_tp happly₄_refl)
      (sec₁_tp happly₄ happly₄_tp happly₄_refl)
      (sec₂ happly₄ happly₄_tp happly₄_refl)
      ((sec₂_tp happly₄ happly₄_tp happly₄_refl).trans
        ((secW₂_comp_S₂Ty happly₄ happly₄_tp).symm.trans
          (sec_substWk_disp_comp (secW₂_comp_S₁Ty happly₄ happly₄_tp)
            (sec₁_tp happly₄ happly₄_tp happly₄_refl) (S₂Ty happly₄ happly₄_tp)).symm))
  have hpair₃_tp : pair₃ ≫ uHomSeq[0].tp = secW₂ ≫ Sig₃Ty happly₄ happly₄_tp :=
    ((uHomSeq.polySig 0 0).pair_tp _ _ _ _ _).trans
      ((uHomSeq.polySig 0 0).Sig_comp secW₂ (S₁Ty happly₄ happly₄_tp)
        (secW₂_comp_S₁Ty happly₄ happly₄_tp) _)
  have hsecW₂_eq : secW₂ =
      uHomSeq[0].sec T₄ w₄ ((uHomSeq.polyPi 0 0).lam_tp ..) ≫
        uHomSeq[0].substWk secW₁ T₄₁ T₄
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ T₄) (sec_disp _ _ _ _)).trans (Category.id_comp _))) := by
    apply (uHomSeq[0].disp_pullback T₄₁).hom_ext
    · rw [substCons_var, Category.assoc, substWk_var, sec_var]
    · rw [substCons_disp, Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  let pair₂ : Γ₄.1 ⟶ uHomSeq[0].Tm :=
    (uHomSeq.polySig 0 0).pair
      (uHomSeq[0].substWk secW₁ T₄₁ T₄
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ T₄) (sec_disp _ _ _ _)).trans (Category.id_comp _))) ≫
        Sig₃Ty happly₄ happly₄_tp)
      w₄ ((uHomSeq.polyPi 0 0).lam_tp ..)
      pair₃ (hpair₃_tp.trans ((congrArg (· ≫ Sig₃Ty happly₄ happly₄_tp) hsecW₂_eq).trans (Category.assoc _ _ _)))
  have hpair₂_tp : pair₂ ≫ uHomSeq[0].tp = secW₁ ≫ Sig₂Ty happly₄ happly₄_tp :=
    ((uHomSeq.polySig 0 0).pair_tp _ _ _ _ _).trans
      ((uHomSeq.polySig 0 0).Sig_comp secW₁ T₄₁ _ _)
  (uHomSeq.polySig 0 0).pair (Sig₂Ty happly₄ happly₄_tp)
    w₄ ((uHomSeq.polyPi 0 0).lam_tp ..) pair₂ hpair₂_tp

lemma isEquivWitness_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    isEquivWitness happly₄ happly₄_tp happly₄_refl ≫ uHomSeq[0].tp =
      isEquivTy happly₄ happly₄_tp :=
  (uHomSeq.polySig 0 0).pair_tp _ _ _ _ _

/-- Closed type `∀ A B f g, isEquiv₀₀ (happly A B f g)` in `uHomSeq[1].Ty`. -/
def funext₀₀T₃ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₃.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (isEquivTy happly₄ happly₄_tp)

def funext₀₀T₂ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₂.1 ⟶ uHomSeq[0].Ty :=
  (uHomSeq.polyPi 0 0).Pi (funext₀₀T₃ happly₄ happly₄_tp)

def funext₀₀T₁ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₁.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 1 0).Pi (funext₀₀T₂ happly₄ happly₄_tp)

def funext₀₀T₀ (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) : Γ₀.1 ⟶ uHomSeq[1].Ty :=
  (uHomSeq.polyPi 1 1).Pi (funext₀₀T₁ happly₄ happly₄_tp)

/-- Closed Groupoid semantic witness for `HoTT0.funext₀₀`. -/
def funext₀₀Witness (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    Γ₀.1 ⟶ uHomSeq[1].Tm :=
  let w₃ := (uHomSeq.polyPi 0 0).lam (isEquivTy happly₄ happly₄_tp)
    (isEquivWitness happly₄ happly₄_tp happly₄_refl)
    (isEquivWitness_tp happly₄ happly₄_tp happly₄_refl)
  let w₂ := (uHomSeq.polyPi 0 0).lam (funext₀₀T₃ happly₄ happly₄_tp) w₃ ((uHomSeq.polyPi 0 0).lam_tp ..)
  let w₁ := (uHomSeq.polyPi 1 0).lam (funext₀₀T₂ happly₄ happly₄_tp) w₂ ((uHomSeq.polyPi 0 0).lam_tp ..)
  (uHomSeq.polyPi 1 1).lam (funext₀₀T₁ happly₄ happly₄_tp) w₁ ((uHomSeq.polyPi 1 0).lam_tp ..)

theorem funext₀₀Witness_tp (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (happly₄_refl : reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃) :
    funext₀₀Witness happly₄ happly₄_tp happly₄_refl ≫ uHomSeq[1].tp =
      funext₀₀T₀ happly₄ happly₄_tp :=
  (uHomSeq.polyPi 1 1).lam_tp _ _ _

end FunextEquivCtx

end GroupoidModel
