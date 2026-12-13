module

public import HoTTLean.Groupoids.CircleWitnesses
public import HoTTLean.Groupoids.SetModel
public import HoTTLean.Groupoids.SetModelFiniteTypes
public import HoTTLean.Groupoids.SetModelNatType
public import HoTTLean.Groupoids.Funext
public import HoTTLean.Model.Unstructured.Interpretation

/-! # Semantic Witnesses & Syntactic-to-Semantic Bridges for `funext₀₁` and `S1` in `SetModel.uHomSeq`

Constructs closed semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for:
* `funext₀₁` (level-`(0, 1)` function extensionality via `UFunext.funext.{1, 4}`)
* `S1`, `S1.base`, `S1.loop`
* `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop`
* `S1.ind₁`, `S1.ind₁_base`

and proves `Interpretation.ofType` / `Interpretation.ofTerm` membership lemmas connecting each
closed witness to its syntactic normal-form type in `SetModel.uHomSeq`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ChosenTerminal Model.UnstructuredUniverse
open GroupoidModel GroupoidModel.Circle

namespace GroupoidModel.SetModel.CircleBridge

@[expose] public section

abbrev S := SetModel.uHomSeq
abbrev U0 := S[0]
abbrev U1 := S[1]
abbrev U2 := S[2]
abbrev P01 := S.polyPi 0 1 (by decide) (by decide)
abbrev P11 := S.polyPi 1 1 (by decide) (by decide)
abbrev P12 := S.polyPi 1 2 (by decide) (by decide)
abbrev P21 := S.polyPi 2 1 (by decide) (by decide)
abbrev P22 := S.polyPi 2 2 (by decide) (by decide)
abbrev P02 := S.polyPi 0 2 (by decide) (by decide)
abbrev I1 := S.idIntro 1 (by decide)
abbrev E11 := S.idElim 1 1 (by decide) (by decide)

/-! ## Shared `Interpretation` helper lemmas -/

lemma bvar_zero_mem {χ : Type*} (I : Interpretation χ S)
    {l : Nat} (llen : l < S.length + 1) {Γ : S.CObj} (A : Γ.1 ⟶ S[l].Ty) :
    S[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change S[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
  exact ⟨⟨rfl, trivial⟩, rfl⟩

lemma bvar_succ_mem {χ : Type*} (I : Interpretation χ S)
    {l l' : Nat} (llen : l < S.length + 1) (l'len : l' < S.length + 1)
    {Γ : S.CObj} (A : Γ.1 ⟶ S[l].Ty) {i : Nat} {t : Γ.1 ⟶ S[l'].Tm}
    (ht : t ∈ I.ofTerm Γ l' (.bvar i) l'len) :
    S[l].disp A ≫ t ∈ I.ofTerm (Γ.snoc llen A) l' (.bvar (i + 1)) l'len :=
  I.mem_ofTerm_wk llen (X := A) ht

lemma sec_var_comp_substWk_disp {U : Model.UnstructuredUniverse Ctx.{4}}
    {Γ : Ctx.{4}} (A : Γ ⟶ U.Ty) :
    U.sec (U.disp A ≫ A) (U.var A) (U.var_tp A) ≫ U.substWk (U.disp A) A (U.disp A ≫ A) rfl =
      𝟙 (U.ext A) := by
  apply (U.disp_pullback A).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]

lemma app_disp_var_eq_unLam
    {U V W : Model.UnstructuredUniverse Ctx.{4}} (P : PolymorphicPi U V W)
    {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (f : Γ ⟶ W.Tm) (hf : f ≫ W.tp = P.Pi B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)
      (U.disp A ≫ f) (by rw [Category.assoc, hf, ← P.Pi_comp])
      (U.var A) (U.var_tp A) = P.unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [P.unLam_comp, ← Category.assoc, sec_var_comp_substWk_disp, Category.id_comp]

private lemma el_comp_wkU {l : Nat} (hl : l < S.length) {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (a : Γ ⟶ S[l + 1].Tm) (ha : a ≫ S[l + 1].tp = (S.homSucc l hl).wkU Γ) :
    S.el hl (σ ≫ a) (by rw [Category.assoc, ha, (S.homSucc l hl).comp_wkU]) =
      σ ≫ S.el hl a ha :=
  (S.comp_el hl σ a ha).symm

/-! ## 1. `funext₀₁` in `SetModel.uHomSeq` -/

set_option backward.isDefEq.respectTransparency false in
/-- Level-`(0, 1)` function extensionality in `SetModel.uHomSeq`, delegating to
`UFunext.funext UMonomorphicPi.{1, 4}` along `S.homOfLe 0 1`. -/
def setModelFunext₀₁ {Γ : Ctx.{4}} {A : Γ ⟶ U0.Ty} (B : U0.ext A ⟶ U1.Ty)
    {f g : Γ ⟶ U1.Tm}
    (hf : f ≫ U1.tp = P01.Pi B)
    (hg : g ≫ U1.tp = P01.Pi B)
    (h : Γ ⟶ U1.Tm)
    (hh : h ≫ U1.tp = P01.Pi (I1.Id (P01.unLam B f hf) (P01.unLam B g hg)
      (P01.unLam_tp B f hf) (P01.unLam_tp B g hg))) :
    Γ ⟶ U1.Tm :=
  let h01 := S.homOfLe 0 1 (by decide) (by decide)
  let h11 := S.homOfLe 1 1 (by decide) (by decide)
  let e := h01.extCompMapTyIsoExt A
  let B' : U1.ext (A ≫ h01.mapTy) ⟶ U1.Ty := e.hom ≫ B ≫ h11.mapTy
  have hf' : f ≫ U1.tp = UMonomorphicPi.{1, 4}.Pi B' := hf
  have hg' : g ≫ U1.tp = UMonomorphicPi.{1, 4}.Pi B' := hg
  have hh11_ty : h11.mapTy = 𝟙 U1.Ty := by simp [h11, UHomSeq.homOfLe]; rfl
  have hh11_tm : h11.mapTm = 𝟙 U1.Tm := by simp [h11, UHomSeq.homOfLe]; rfl
  have hunLam : ∀ (k : Γ ⟶ U1.Tm) (hk : k ≫ U1.tp = P01.Pi B),
      e.hom ≫ P01.unLam B k hk = UMonomorphicPi.{1, 4}.unLam B' k hk := by
    intro k hk
    have hlift : P01.unLam B k hk ≫ h11.mapTm = e.inv ≫ UMonomorphicPi.{1, 4}.unLam B' k hk :=
      h11.pb.lift_fst ..
    rw [hh11_tm, Category.comp_id] at hlift
    rw [hlift, ← Category.assoc, e.hom_inv_id, Category.id_comp]
  have hh' : h ≫ U1.tp = UMonomorphicPi.{1, 4}.Pi (I1.Id
      (UMonomorphicPi.{1, 4}.unLam B' f hf') (UMonomorphicPi.{1, 4}.unLam B' g hg')
      (UMonomorphicPi.{1, 4}.unLam_tp B' f hf') (UMonomorphicPi.{1, 4}.unLam_tp B' g hg')) := by
    refine hh.trans ?_
    change UMonomorphicPi.{1, 4}.Pi (e.hom ≫ I1.Id (P01.unLam B f hf) (P01.unLam B g hg) _ _ ≫ h11.mapTy) = _
    rw [hh11_ty, Category.comp_id]
    congr 1
    rw [← I1.Id_comp]
    have haux : ∀ {T₁ T₂ : U1.ext (A ≫ h01.mapTy) ⟶ U1.Ty} (hT : T₁ = T₂)
        {u₁ u₂ v₁ v₂ : U1.ext (A ≫ h01.mapTy) ⟶ U1.Tm}
        (hu : u₁ = u₂) (hv : v₁ = v₂)
        (hu₁ : u₁ ≫ U1.tp = T₁) (hv₁ : v₁ ≫ U1.tp = T₁)
        (hu₂ : u₂ ≫ U1.tp = T₂) (hv₂ : v₂ ≫ U1.tp = T₂),
        I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact haux (by dsimp only [B']; rw [hh11_ty, Category.comp_id])
      (hunLam f hf) (hunLam g hg) _ _ _ _
  UFunext.funext.{1, 4} UMonomorphicPi.{1, 4} B' hf' hg' h hh'

lemma setModelFunext₀₁_tp {Γ : Ctx.{4}} {A : Γ ⟶ U0.Ty} (B : U0.ext A ⟶ U1.Ty)
    {f g : Γ ⟶ U1.Tm}
    (hf : f ≫ U1.tp = P01.Pi B)
    (hg : g ≫ U1.tp = P01.Pi B)
    (h : Γ ⟶ U1.Tm)
    (hh : h ≫ U1.tp = P01.Pi (I1.Id (P01.unLam B f hf) (P01.unLam B g hg)
      (P01.unLam_tp B f hf) (P01.unLam_tp B g hg))) :
    setModelFunext₀₁ B hf hg h hh ≫ U1.tp = I1.Id f g hf hg :=
  UFunext.funext_tp.{1, 4} UMonomorphicPi.{1, 4} _ _ _ _ _

/-- Syntactic normal-form type of `HoTT0.funext₀₁`:
`∀ (A : Type) (B : A → Type 1) (f g : (a : A) → B a), (∀ a, Id (B a) (f a) (g a)) → Id ((a : A) → B a) f g`. -/
def funext₀₁Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 2 (.univ 0) <|
    .pi 2 1 (.pi 0 2 (.el (.bvar 0)) (.univ 1)) <|
      .pi 1 1 (.pi 0 1 (.el (.bvar 1)) (.el (.app 0 (.univ 1) (.bvar 1) (.bvar 0)))) <|
        .pi 1 1 (.pi 0 1 (.el (.bvar 2)) (.el (.app 0 (.univ 1) (.bvar 2) (.bvar 0)))) <|
          .pi 1 1 (.pi 0 1 (.el (.bvar 3))
              (.Id (.el (.app 0 (.univ 1) (.bvar 3) (.bvar 0)))
                (.app 0 (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
                (.app 0 (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)))) <|
            .Id (.pi 0 1 (.el (.bvar 4)) (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))))
              (.bvar 2) (.bvar 1)

-- Closed semantic witness for `HoTT0.funext₀₁` in `SetModel.uHomSeq` (level 2).
section Funext₀₁Witness

abbrev f01_Γ0 : Ctx.{4} := ChosenTerminal.terminal
def f01_T0 : f01_Γ0 ⟶ U1.Ty := (S.homSucc 0 (by decide)).wkU f01_Γ0
abbrev f01_Γ1 : Ctx.{4} := U1.ext f01_T0
def f01_A1 : f01_Γ1 ⟶ U0.Ty := S.el (i := 0) (by decide) (U1.var f01_T0) (U1.var_tp f01_T0)
def f01_T1 : f01_Γ1 ⟶ U2.Ty := P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A1))
abbrev f01_Γ2 : Ctx.{4} := U2.ext f01_T1
def f01_A2 : f01_Γ2 ⟶ U0.Ty := U2.disp f01_T1 ≫ f01_A1
def f01_B2_tm : U0.ext f01_A2 ⟶ U2.Tm :=
  P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A2))
    (U2.var f01_T1) (by
      change U2.var f01_T1 ≫ U2.tp = _
      rw [U2.var_tp]
      exact (P02.Pi_comp (U2.disp f01_T1) f01_A1 rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl))
lemma f01_B2_tm_tp : f01_B2_tm ≫ U2.tp = (S.homSucc 1 (by decide)).wkU (U0.ext f01_A2) :=
  P02.unLam_tp _ _ _
def f01_B2 : U0.ext f01_A2 ⟶ U1.Ty := S.el (i := 1) (by decide) f01_B2_tm f01_B2_tm_tp
def f01_PiAB2 : f01_Γ2 ⟶ U1.Ty := P01.Pi f01_B2
abbrev f01_Γ3 : Ctx.{4} := U1.ext f01_PiAB2
def f01_A3 : f01_Γ3 ⟶ U0.Ty := U1.disp f01_PiAB2 ≫ f01_A2
def f01_B3 : U0.ext f01_A3 ⟶ U1.Ty := U0.substWk (U1.disp f01_PiAB2) f01_A2 f01_A3 rfl ≫ f01_B2
def f01_PiAB3 : f01_Γ3 ⟶ U1.Ty := P01.Pi f01_B3
lemma f01_PiAB3_eq : f01_PiAB3 = U1.disp f01_PiAB2 ≫ f01_PiAB2 :=
  P01.Pi_comp (U1.disp f01_PiAB2) f01_A2 rfl f01_B2
abbrev f01_Γ4 : Ctx.{4} := U1.ext f01_PiAB3
def f01_A4 : f01_Γ4 ⟶ U0.Ty := U1.disp f01_PiAB3 ≫ f01_A3
def f01_B4 : U0.ext f01_A4 ⟶ U1.Ty := U0.substWk (U1.disp f01_PiAB3) f01_A3 f01_A4 rfl ≫ f01_B3
def f01_f4 : f01_Γ4 ⟶ U1.Tm := U1.disp f01_PiAB3 ≫ U1.var f01_PiAB2
lemma f01_f4_tp : f01_f4 ≫ U1.tp = P01.Pi f01_B4 := by
  dsimp only [f01_f4]
  rw [Category.assoc, U1.var_tp, ← f01_PiAB3_eq]
  exact (P01.Pi_comp (U1.disp f01_PiAB3) f01_A3 rfl f01_B3).symm
def f01_g4 : f01_Γ4 ⟶ U1.Tm := U1.var f01_PiAB3
lemma f01_g4_tp : f01_g4 ≫ U1.tp = P01.Pi f01_B4 := by
  dsimp only [f01_g4]
  rw [U1.var_tp]
  exact (P01.Pi_comp (U1.disp f01_PiAB3) f01_A3 rfl f01_B3).symm
def f01_H4 : f01_Γ4 ⟶ U1.Ty :=
  P01.Pi (I1.Id (P01.unLam f01_B4 f01_f4 f01_f4_tp) (P01.unLam f01_B4 f01_g4 f01_g4_tp)
    (P01.unLam_tp ..) (P01.unLam_tp ..))
abbrev f01_Γ5 : Ctx.{4} := U1.ext f01_H4
def f01_A5 : f01_Γ5 ⟶ U0.Ty := U1.disp f01_H4 ≫ f01_A4
def f01_B5 : U0.ext f01_A5 ⟶ U1.Ty := U0.substWk (U1.disp f01_H4) f01_A4 f01_A5 rfl ≫ f01_B4
def f01_f5 : f01_Γ5 ⟶ U1.Tm := U1.disp f01_H4 ≫ f01_f4
lemma f01_f5_tp : f01_f5 ≫ U1.tp = P01.Pi f01_B5 := by
  dsimp only [f01_f5]; rw [Category.assoc, f01_f4_tp]
  exact (P01.Pi_comp (U1.disp f01_H4) f01_A4 rfl f01_B4).symm
def f01_g5 : f01_Γ5 ⟶ U1.Tm := U1.disp f01_H4 ≫ f01_g4
lemma f01_g5_tp : f01_g5 ≫ U1.tp = P01.Pi f01_B5 := by
  dsimp only [f01_g5]; rw [Category.assoc, f01_g4_tp]
  exact (P01.Pi_comp (U1.disp f01_H4) f01_A4 rfl f01_B4).symm
def f01_h5 : f01_Γ5 ⟶ U1.Tm := U1.var f01_H4
lemma f01_h5_tp : f01_h5 ≫ U1.tp =
    P01.Pi (I1.Id (P01.unLam f01_B5 f01_f5 f01_f5_tp) (P01.unLam f01_B5 f01_g5 f01_g5_tp)
      (P01.unLam_tp ..) (P01.unLam_tp ..)) := by
  dsimp only [f01_h5]
  rw [U1.var_tp]
  have h5 : U1.disp f01_H4 ≫ f01_H4 =
      P01.Pi (U0.substWk (U1.disp f01_H4) f01_A4 f01_A5 rfl ≫
        I1.Id (P01.unLam f01_B4 f01_f4 f01_f4_tp) (P01.unLam f01_B4 f01_g4 f01_g4_tp)
          (P01.unLam_tp ..) (P01.unLam_tp ..)) :=
    (P01.Pi_comp (U1.disp f01_H4) f01_A4 rfl _).symm
  rw [h5, ← I1.Id_comp]
  have haux : ∀ {T : U0.ext f01_A5 ⟶ U1.Ty}
      {u₁ u₂ v₁ v₂ : U0.ext f01_A5 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (hu₁ : u₁ ≫ U1.tp = T) (hv₁ : v₁ ≫ U1.tp = T)
      (hu₂ : u₂ ≫ U1.tp = T) (hv₂ : v₂ ≫ U1.tp = T),
      I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
    rintro _ _ _ _ _ rfl rfl _ _ _ _; rfl
  congr 1
  exact haux (P01.unLam_comp (U1.disp f01_H4) rfl f01_f4 f01_f4_tp).symm
    (P01.unLam_comp (U1.disp f01_H4) rfl f01_g4 f01_g4_tp).symm _ _ _ _

def f01_T5 : f01_Γ5 ⟶ U1.Ty := I1.Id f01_f5 f01_g5 f01_f5_tp f01_g5_tp
def f01_T4 : f01_Γ4 ⟶ U1.Ty := P11.Pi f01_T5
def f01_T3 : f01_Γ3 ⟶ U1.Ty := P11.Pi f01_T4
def f01_T2 : f01_Γ2 ⟶ U1.Ty := P11.Pi f01_T3
def f01_T1_body : f01_Γ1 ⟶ U2.Ty := P21.Pi f01_T2
def funext₀₁Type : f01_Γ0 ⟶ U2.Ty := P12.Pi f01_T1_body

def funext₀₁Witness : f01_Γ0 ⟶ U2.Tm :=
  let w5 : f01_Γ5 ⟶ U1.Tm := setModelFunext₀₁ f01_B5 f01_f5_tp f01_g5_tp f01_h5 f01_h5_tp
  let w4 : f01_Γ4 ⟶ U1.Tm := P11.lam f01_T5 w5 (setModelFunext₀₁_tp f01_B5 f01_f5_tp f01_g5_tp f01_h5 f01_h5_tp)
  let w3 : f01_Γ3 ⟶ U1.Tm := P11.lam f01_T4 w4 (P11.lam_tp ..)
  let w2 : f01_Γ2 ⟶ U1.Tm := P11.lam f01_T3 w3 (P11.lam_tp ..)
  let w1 : f01_Γ1 ⟶ U2.Tm := P21.lam f01_T2 w2 (P11.lam_tp ..)
  P12.lam f01_T1_body w1 (P21.lam_tp ..)

lemma funext₀₁Witness_tp : funext₀₁Witness ≫ U2.tp = funext₀₁Type :=
  P12.lam_tp ..

lemma funext₀₁Type_mem_ofType {χ : Type*} (I : Interpretation χ S) :
    funext₀₁Type ∈ I.ofType S.nilCObj 2 (funext₀₁Expr χ) (by decide) := by
  let c0 : S.CObj := S.nilCObj
  let c1 : S.CObj := c0.snoc (by decide) f01_T0
  let c2 : S.CObj := c1.snoc (by decide) f01_T1
  let c3 : S.CObj := c2.snoc (by decide) f01_PiAB2
  let c4 : S.CObj := c3.snoc (by decide) f01_PiAB3
  let c5 : S.CObj := c4.snoc (by decide) f01_H4
  -- Variables in each context
  have hvA1 : U1.var f01_T0 ∈ I.ofTerm c1 1 (.bvar 0) := bvar_zero_mem I _ _
  have hA1 : f01_A1 ∈ I.ofType c1 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by decide, _, hvA1, U1.var_tp f01_T0, rfl⟩
  have hT1 : f01_T1 ∈ I.ofType c1 2 (.pi 0 2 (.el (.bvar 0)) (.univ 1)) :=
    I.mem_ofType_pi.2 ⟨rfl, _, hA1, _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, rfl⟩
  have hvB2 : U2.var f01_T1 ∈ I.ofTerm c2 2 (.bvar 0) := bvar_zero_mem I _ _
  have hA2 : f01_A2 ∈ I.ofType c2 0 (.el (.bvar 1)) :=
    I.mem_ofType_wk (by decide) (X := f01_T1) hA1
  -- Helper: evaluate `.el (.app 0 (.univ 1) (.bvar (k+1)) (.bvar 0))` in `c.snoc A`
  have hAppB : ∀ (c : S.CObj) (A : c.1 ⟶ U0.Ty) (Btm : c.1 ⟶ U2.Tm) (k : Nat)
      (hBtm_tp : Btm ≫ U2.tp = P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext A)))
      (hBtm : Btm ∈ I.ofTerm c 2 (.bvar k)),
      S.el (i := 1) (by decide) (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext A)) Btm hBtm_tp)
        (P02.unLam_tp ..) ∈
        I.ofType (c.snoc (by decide) A) 1 (.el (.app 0 (.univ 1) (.bvar (k + 1)) (.bvar 0))) := by
    intro c A Btm k hBtm_tp hBtm
    refine I.mem_ofType_el.2 ⟨by decide, P02.unLam _ Btm hBtm_tp, ?_, P02.unLam_tp .., rfl⟩
    refine I.mem_ofTerm_app.2 ⟨by decide, U0.disp A ≫ Btm, bvar_succ_mem I _ _ _ hBtm,
      U0.var A, bvar_zero_mem I _ _, U0.disp A ≫ A, U0.var_tp A,
      (S.homSucc 1 (by decide)).wkU (U0.ext (U0.disp A ≫ A)),
      I.mem_ofType_univ.2 ⟨rfl, rfl⟩,
      by
        change (U0.disp A ≫ Btm) ≫ U2.tp = _
        rw [Category.assoc, hBtm_tp]
        exact (P02.Pi_comp (U0.disp A) A rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl),
      ?_⟩
    have h := app_disp_var_eq_unLam P02 ((S.homSucc 1 (by decide)).wkU (U0.ext A)) Btm hBtm_tp
    have haux : ∀ {B₁ B₂ : U0.ext (U0.disp A ≫ A) ⟶ U2.Ty} (hB : B₁ = B₂)
        (h1 : (U0.disp A ≫ Btm) ≫ U2.tp = P02.Pi B₁)
        (h2 : (U0.disp A ≫ Btm) ≫ U2.tp = P02.Pi B₂),
        P02.app B₁ (U0.disp A ≫ Btm) h1 (U0.var A) (U0.var_tp A) =
          P02.app B₂ (U0.disp A ≫ Btm) h2 (U0.var A) (U0.var_tp A) := by
      rintro _ _ rfl _ _; rfl
    exact h.symm.trans (haux ((S.homSucc 1 (by decide)).comp_wkU _) _ _)
  -- Helper: `P02.unLam` commutes with `substWk`
  have hB2 : f01_B2 ∈ I.ofType (c2.snoc (by decide) f01_A2) 1
      (.el (.app 0 (.univ 1) (.bvar 1) (.bvar 0))) :=
    hAppB c2 f01_A2 (U2.var f01_T1) 0 _ hvB2
  have hPiAB2 : f01_PiAB2 ∈ I.ofType c2 1
      (.pi 0 1 (.el (.bvar 1)) (.el (.app 0 (.univ 1) (.bvar 1) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, _, hA2, _, hB2, rfl⟩
  -- Chained typing proofs for `Btm` across contexts `c2..c5`
  have hB2_tm_tp : U2.var f01_T1 ≫ U2.tp = P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A2)) := by
    rw [U2.var_tp]
    exact (P02.Pi_comp (U2.disp f01_T1) f01_A1 rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl)
  have hB3_tm_tp : (U1.disp f01_PiAB2 ≫ U2.var f01_T1) ≫ U2.tp =
      P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A3)) := by
    rw [Category.assoc, hB2_tm_tp]
    exact (P02.Pi_comp (U1.disp f01_PiAB2) f01_A2 rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl)
  have hB4_tm_tp : (U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1) ≫ U2.tp =
      P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A4)) := by
    rw [Category.assoc, hB3_tm_tp]
    exact (P02.Pi_comp (U1.disp f01_PiAB3) f01_A3 rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl)
  have hB5_tm_tp : (U1.disp f01_H4 ≫ U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1) ≫ U2.tp =
      P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A5)) := by
    rw [Category.assoc, hB4_tm_tp]
    exact (P02.Pi_comp (U1.disp f01_H4) f01_A4 rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl)
  -- Helper: `U0.substWk σ A σA hσA ≫ S.el (P02.unLam _ Btm _) = S.el (P02.unLam _ (σ ≫ Btm) _)`
  have hEl_unLam_subst : ∀ {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty) (σA : Δ ⟶ U0.Ty)
      (hσA : σ ≫ A = σA) (Btm : Γ ⟶ U2.Tm)
      (hBtm : Btm ≫ U2.tp = P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext A)))
      (hσBtm : (σ ≫ Btm) ≫ U2.tp = P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext σA))),
      U0.substWk σ A σA hσA ≫ S.el (i := 1) (by decide)
        (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext A)) Btm hBtm) (P02.unLam_tp ..) =
      S.el (i := 1) (by decide)
        (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext σA)) (σ ≫ Btm) hσBtm) (P02.unLam_tp ..) := by
    intro Γ Δ σ A σA hσA Btm hBtm hσBtm
    refine (el_comp_wkU (l := 1) (by decide) (U0.substWk σ A σA hσA) _ _).symm.trans ?_
    have haux : ∀ {u v : U0.ext σA ⟶ U2.Tm} (huv : u = v)
        (hu : u ≫ U2.tp = (S.homSucc 1 (by decide)).wkU (U0.ext σA))
        (hv : v ≫ U2.tp = (S.homSucc 1 (by decide)).wkU (U0.ext σA)),
        S.el (i := 1) (by decide) u hu = S.el (i := 1) (by decide) v hv := by
      rintro _ _ rfl _ _; rfl
    refine haux ?_ _ _
    have h := (P02.unLam_comp σ hσA Btm hBtm).symm
    convert h using 2
    exact (S.homSucc 1 (by decide)).comp_wkU _
  -- Context c3 = c2.snoc f01_PiAB2
  have hvB3 : U1.disp f01_PiAB2 ≫ U2.var f01_T1 ∈ I.ofTerm c3 2 (.bvar 1) :=
    bvar_succ_mem I _ _ _ hvB2
  have hvf3 : U1.var f01_PiAB2 ∈ I.ofTerm c3 1 (.bvar 0) := bvar_zero_mem I _ _
  have hA3 : f01_A3 ∈ I.ofType c3 0 (.el (.bvar 2)) :=
    I.mem_ofType_wk (by decide) (X := f01_PiAB2) hA2
  have hB3_eq : f01_B3 = S.el (i := 1) (by decide)
      (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A3)) (U1.disp f01_PiAB2 ≫ U2.var f01_T1) hB3_tm_tp)
      (P02.unLam_tp ..) :=
    hEl_unLam_subst (U1.disp f01_PiAB2) f01_A2 f01_A3 rfl (U2.var f01_T1) _ hB3_tm_tp
  have hB3 : f01_B3 ∈ I.ofType (c3.snoc (by decide) f01_A3) 1
      (.el (.app 0 (.univ 1) (.bvar 2) (.bvar 0))) := by
    rw [hB3_eq]; exact hAppB c3 f01_A3 (U1.disp f01_PiAB2 ≫ U2.var f01_T1) 1 hB3_tm_tp hvB3
  have hPiAB3 : f01_PiAB3 ∈ I.ofType c3 1
      (.pi 0 1 (.el (.bvar 2)) (.el (.app 0 (.univ 1) (.bvar 2) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, _, hA3, _, hB3, rfl⟩
  -- Context c4 = c3.snoc f01_PiAB3
  have hvB4 : U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1 ∈
      I.ofTerm c4 2 (.bvar 2) := bvar_succ_mem I _ _ _ hvB3
  have hvf4 : f01_f4 ∈ I.ofTerm c4 1 (.bvar 1) := bvar_succ_mem I _ _ _ hvf3
  have hvg4 : f01_g4 ∈ I.ofTerm c4 1 (.bvar 0) := bvar_zero_mem I _ _
  have hA4 : f01_A4 ∈ I.ofType c4 0 (.el (.bvar 3)) :=
    I.mem_ofType_wk (by decide) (X := f01_PiAB3) hA3
  have hB4_eq : f01_B4 = S.el (i := 1) (by decide)
      (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A4))
        (U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1) hB4_tm_tp)
      (P02.unLam_tp ..) :=
    (congrArg (U0.substWk (U1.disp f01_PiAB3) f01_A3 f01_A4 rfl ≫ ·) hB3_eq).trans
      (hEl_unLam_subst (U1.disp f01_PiAB3) f01_A3 f01_A4 rfl _ hB3_tm_tp hB4_tm_tp)
  have hB4 : f01_B4 ∈ I.ofType (c4.snoc (by decide) f01_A4) 1
      (.el (.app 0 (.univ 1) (.bvar 3) (.bvar 0))) := by
    rw [hB4_eq]; exact hAppB c4 f01_A4 _ 2 hB4_tm_tp hvB4
  -- Helper: evaluate `.app 0 (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) (.bvar k) (.bvar 0)` in `c4.snoc f01_A4`
  have hAppFG : ∀ (fn : f01_Γ4 ⟶ U1.Tm) (k : Nat)
      (hfn_tp : fn ≫ U1.tp = P01.Pi f01_B4)
      (hfn : fn ∈ I.ofTerm c4 1 (.bvar k)),
      P01.unLam f01_B4 fn hfn_tp ∈ I.ofTerm (c4.snoc (by decide) f01_A4) 1
        (.app 0 (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) (.bvar (k + 1)) (.bvar 0)) := by
    intro fn k hfn_tp hfn
    have hB4_wk_tm_tp : (U0.disp f01_A4 ≫ U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1) ≫ U2.tp =
        P02.Pi ((S.homSucc 1 (by decide)).wkU (U0.ext (U0.disp f01_A4 ≫ f01_A4))) := by
      rw [Category.assoc, hB4_tm_tp]
      exact (P02.Pi_comp (U0.disp f01_A4) f01_A4 rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
    have h0 : 0 < S.length + 1 := by decide
    have hB4_wk : U0.substWk (U0.disp f01_A4) f01_A4 (U0.disp f01_A4 ≫ f01_A4) rfl ≫ f01_B4 ∈
        I.ofType ((c4.snoc h0 f01_A4).snoc h0 (U0.disp f01_A4 ≫ f01_A4)) 1
          (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) := by
      have hB4_wk_eq : U0.substWk (U0.disp f01_A4) f01_A4 (U0.disp f01_A4 ≫ f01_A4) rfl ≫ f01_B4 =
          S.el (i := 1) (by decide)
            (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext (U0.disp f01_A4 ≫ f01_A4)))
              (U0.disp f01_A4 ≫ U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1) hB4_wk_tm_tp)
            (P02.unLam_tp ..) :=
        (congrArg (U0.substWk (U0.disp f01_A4) f01_A4 (U0.disp f01_A4 ≫ f01_A4) rfl ≫ ·) hB4_eq).trans
          (hEl_unLam_subst (U0.disp f01_A4) f01_A4 (U0.disp f01_A4 ≫ f01_A4) rfl _ hB4_tm_tp hB4_wk_tm_tp)
      rw [hB4_wk_eq]
      exact hAppB (c4.snoc (by decide) f01_A4) (U0.disp f01_A4 ≫ f01_A4) _ 3 hB4_wk_tm_tp
        (bvar_succ_mem I _ _ _ hvB4)
    exact I.mem_ofTerm_app.2 ⟨by decide, U0.disp f01_A4 ≫ fn, bvar_succ_mem I _ _ _ hfn,
      U0.var f01_A4, bvar_zero_mem I _ _, U0.disp f01_A4 ≫ f01_A4, U0.var_tp f01_A4,
      U0.substWk (U0.disp f01_A4) f01_A4 (U0.disp f01_A4 ≫ f01_A4) rfl ≫ f01_B4, hB4_wk,
      by
        change (U0.disp f01_A4 ≫ fn) ≫ U1.tp = _
        rw [Category.assoc, hfn_tp]
        exact (P01.Pi_comp (U0.disp f01_A4) f01_A4 rfl f01_B4).symm,
      (app_disp_var_eq_unLam P01 f01_B4 fn hfn_tp).symm⟩
  have hH4 : f01_H4 ∈ I.ofType c4 1
      (.pi 0 1 (.el (.bvar 3))
        (.Id (.el (.app 0 (.univ 1) (.bvar 3) (.bvar 0)))
          (.app 0 (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
          (.app 0 (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, _, hA4, _,
      I.mem_ofType_Id.2 ⟨_, hB4, _, hAppFG f01_f4 1 f01_f4_tp hvf4, _, hAppFG f01_g4 0 f01_g4_tp hvg4,
        P01.unLam_tp .., P01.unLam_tp .., rfl⟩, rfl⟩
  -- Context c5 = c4.snoc f01_H4
  have hvB5 : U1.disp f01_H4 ≫ U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1 ∈
      I.ofTerm c5 2 (.bvar 3) := bvar_succ_mem I _ _ _ hvB4
  have hvf5 : f01_f5 ∈ I.ofTerm c5 1 (.bvar 2) := bvar_succ_mem I _ _ _ hvf4
  have hvg5 : f01_g5 ∈ I.ofTerm c5 1 (.bvar 1) := bvar_succ_mem I _ _ _ hvg4
  have hA5 : f01_A5 ∈ I.ofType c5 0 (.el (.bvar 4)) :=
    I.mem_ofType_wk (by decide) (X := f01_H4) hA4
  have hB5_eq : f01_B5 = S.el (i := 1) (by decide)
      (P02.unLam ((S.homSucc 1 (by decide)).wkU (U0.ext f01_A5))
        (U1.disp f01_H4 ≫ U1.disp f01_PiAB3 ≫ U1.disp f01_PiAB2 ≫ U2.var f01_T1) hB5_tm_tp)
      (P02.unLam_tp ..) :=
    (congrArg (U0.substWk (U1.disp f01_H4) f01_A4 f01_A5 rfl ≫ ·) hB4_eq).trans
      (hEl_unLam_subst (U1.disp f01_H4) f01_A4 f01_A5 rfl _ hB4_tm_tp hB5_tm_tp)
  have hB5 : f01_B5 ∈ I.ofType (c5.snoc (by decide) f01_A5) 1
      (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))) := by
    rw [hB5_eq]; exact hAppB c5 f01_A5 _ 3 _ hvB5
  have hPiAB5 : P01.Pi f01_B5 ∈ I.ofType c5 1
      (.pi 0 1 (.el (.bvar 4)) (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0)))) :=
    I.mem_ofType_pi.2 ⟨rfl, _, hA5, _, hB5, rfl⟩
  have hT5 : f01_T5 ∈ I.ofType c5 1
      (.Id (.pi 0 1 (.el (.bvar 4)) (.el (.app 0 (.univ 1) (.bvar 4) (.bvar 0))))
        (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨_, hPiAB5, _, hvf5, _, hvg5, f01_f5_tp, f01_g5_tp, rfl⟩
  -- Assemble all 5 nested Π types
  exact I.mem_ofType_pi.2 ⟨rfl, f01_T0, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, _,
    I.mem_ofType_pi.2 ⟨rfl, f01_T1, hT1, _,
      I.mem_ofType_pi.2 ⟨rfl, f01_PiAB2, hPiAB2, _,
        I.mem_ofType_pi.2 ⟨rfl, f01_PiAB3, hPiAB3, _,
          I.mem_ofType_pi.2 ⟨rfl, f01_H4, hH4, _, hT5, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

end Funext₀₁Witness

/-! ## 2. `S1`, `S1.base`, `S1.loop` in `SetModel.uHomSeq` -/

section CircleBasicWitnesses

def s1Witness : ChosenTerminal.terminal (C := Ctx.{4}) ⟶ U2.Tm :=
  S.code (i := 1) (by decide) (circleTy (Γ := ChosenTerminal.terminal))

lemma s1Witness_tp : s1Witness ≫ U2.tp = (S.homSucc 1 (by decide)).wkU ChosenTerminal.terminal :=
  S.code_tp (i := 1) (by decide) (circleTy (Γ := ChosenTerminal.terminal))

lemma el_s1Witness {Γ : Ctx.{4}} :
    S.el (i := 1) (by decide) (isTerminal.from Γ ≫ s1Witness)
      (by rw [Category.assoc, s1Witness_tp, (S.homSucc 1 (by decide)).comp_wkU]) =
      circleTy (Γ := Γ) := by
  rw [el_comp_wkU (l := 1) (by decide) (isTerminal.from Γ) s1Witness s1Witness_tp]
  exact (congrArg (isTerminal.from Γ ≫ ·)
    (S.el_code (i := 1) (by decide) (circleTy (Γ := ChosenTerminal.terminal)))).trans
    (comp_circleTy (isTerminal.from Γ))

def s1BaseWitness : ChosenTerminal.terminal (C := Ctx.{4}) ⟶ U1.Tm :=
  circleBase (Γ := ChosenTerminal.terminal)
lemma s1BaseWitness_tp : s1BaseWitness ≫ U1.tp = circleTy (Γ := ChosenTerminal.terminal) :=
  circleBase_tp

def s1LoopWitness : ChosenTerminal.terminal (C := Ctx.{4}) ⟶ U1.Tm :=
  circleLoop (Γ := ChosenTerminal.terminal)
lemma s1LoopWitness_tp : s1LoopWitness ≫ U1.tp = I1.Id s1BaseWitness s1BaseWitness s1BaseWitness_tp s1BaseWitness_tp :=
  circleLoop_tp

lemma s1Ty_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 : χ} (hS1 : I.ax cS1 2 = some s1Witness)
    {Γ : S.CObj} {A : SynthLean.Expr χ} :
    circleTy (Γ := Γ.1) ∈ I.ofType Γ 1 (.el (.ax cS1 A)) (by decide) :=
  I.mem_ofType_el.2 ⟨by decide, isTerminal.from Γ.1 ≫ s1Witness,
    I.mem_ofTerm_ax.2 ⟨s1Witness, hS1, rfl⟩,
    by rw [Category.assoc, s1Witness_tp, (S.homSucc 1 (by decide)).comp_wkU],
    el_s1Witness.symm⟩

lemma s1Base_mem_ofTerm {χ : Type*} (I : Interpretation χ S)
    {cBase : χ} (hBase : I.ax cBase 1 = some s1BaseWitness)
    {Γ : S.CObj} {A : SynthLean.Expr χ} :
    circleBase (Γ := Γ.1) ∈ I.ofTerm Γ 1 (.ax cBase A) (by decide) :=
  I.mem_ofTerm_ax.2 ⟨s1BaseWitness, hBase, (comp_circleBase (isTerminal.from Γ.1)).symm⟩

lemma s1Loop_mem_ofTerm {χ : Type*} (I : Interpretation χ S)
    {cLoop : χ} (hLoop : I.ax cLoop 1 = some s1LoopWitness)
    {Γ : S.CObj} {A : SynthLean.Expr χ} :
    circleLoop (Γ := Γ.1) ∈ I.ofTerm Γ 1 (.ax cLoop A) (by decide) :=
  I.mem_ofTerm_ax.2 ⟨s1LoopWitness, hLoop, (comp_circleLoop (isTerminal.from Γ.1)).symm⟩

lemma s1T₀_mem_ofType {χ : Type*} (I : Interpretation χ S) :
    (S.homSucc 1 (by decide)).wkU ChosenTerminal.terminal ∈ I.ofType S.nilCObj 2 (.univ 1) (by decide) :=
  I.mem_ofType_univ.2 ⟨rfl, rfl⟩

lemma s1BaseT₀_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 : χ} (hS1 : I.ax cS1 2 = some s1Witness) {eA : SynthLean.Expr χ} :
    circleTy (Γ := ChosenTerminal.terminal) ∈ I.ofType S.nilCObj 1 (.el (.ax cS1 eA)) (by decide) :=
  s1Ty_mem_ofType I hS1

lemma s1LoopT₀_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase : χ} (hS1 : I.ax cS1 2 = some s1Witness) (hBase : I.ax cBase 1 = some s1BaseWitness)
    {eA1 eA2 : SynthLean.Expr χ} :
    I1.Id s1BaseWitness s1BaseWitness s1BaseWitness_tp s1BaseWitness_tp ∈
      I.ofType S.nilCObj 1 (.Id (.el (.ax cS1 eA1)) (.ax cBase eA2) (.ax cBase eA2)) (by decide) :=
  I.mem_ofType_Id.2 ⟨_, s1Ty_mem_ofType I hS1, _, s1Base_mem_ofTerm I hBase, _, s1Base_mem_ofTerm I hBase,
    s1BaseWitness_tp, s1BaseWitness_tp, rfl⟩

end CircleBasicWitnesses

end

end GroupoidModel.SetModel.CircleBridge
