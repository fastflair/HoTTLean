module

public import HoTTLean.Groupoids.CircleBridge

/-! # Semantic Witnesses & Bridges for `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop`, `S1.ind₁`, `S1.ind₁_base`

Completes the semantic witnesses in `GroupoidModel.SetModel.uHomSeq` for all 5 circle eliminator
and computation axioms, and proves `Interpretation.ofType` membership lemmas matching their
syntactic normal forms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChosenTerminal Model.UnstructuredUniverse
open GroupoidModel GroupoidModel.Circle GroupoidModel.SetModel.CircleBridge

namespace GroupoidModel.SetModel.CircleBridge

@[expose] public section

lemma h1lt : 1 < S.length + 1 := by decide
lemma h2lt : 2 < S.length + 1 := by decide

private lemma reflInst_disp' {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty} (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A) :
    I1.reflInst a a_tp ≫ U1.disp (I1.weakenId a a_tp) = U1.sec A a a_tp :=
  U1.substCons_disp ..

private lemma motiveInst_disp' {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A) (b : Γ ⟶ U1.Tm) (b_tp : b ≫ U1.tp = A)
    (h : Γ ⟶ U1.Tm) (h_tp : h ≫ U1.tp = I1.Id a b a_tp b_tp) :
    I1.motiveInst a a_tp b b_tp h h_tp ≫ U1.disp (I1.weakenId a a_tp) = U1.sec A b b_tp :=
  U1.substCons_disp ..

private lemma mem_ofType_substWk_self {χ : Type*} (I : Interpretation χ S)
    {l₁ l₃ : Nat} (hl₁ : l₁ < S.length + 1) (hl₃ : l₃ < S.length + 1)
    {Γ : S.CObj} (A : Γ.1 ⟶ S[l₁].Ty) (B : (Γ.snoc hl₁ A).1 ⟶ S[l₃].Ty)
    {eB : SynthLean.Expr χ} (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₃ eB hl₃) :
    S[l₁].substWk (S[l₁].disp A) A (S[l₁].disp A ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₁ A).snoc hl₁ (S[l₁].disp A ≫ A)) l₃
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₃ := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) hl₁ A false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk hl₁ (S[l₁].disp A ≫ A) false) hwk
  have hv0 := bvar_zero_mem I (Γ := Γ.snoc hl₁ A) hl₁ (S[l₁].disp A ≫ A)
  let hsn := Interpretation.CSb.snoc' hwk2 hl₁ A (.bvar 0) (fun _ => ⟨0, rfl⟩)
    ((S[l₁].var_tp (S[l₁].disp A ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  have heq : S[l₁].substCons (S[l₁].disp (S[l₁].disp A ≫ A) ≫ S[l₁].disp A) A
      (S[l₁].var (S[l₁].disp A ≫ A))
      ((S[l₁].var_tp (S[l₁].disp A ≫ A)).trans (Category.assoc _ _ _).symm) =
      S[l₁].substWk (S[l₁].disp A) A (S[l₁].disp A ≫ A) rfl := by
    apply (S[l₁].disp_pullback A).hom_ext
    · rw [substCons_var, substWk_var]
    · rw [substCons_disp, substWk_disp]
  have hto : hsn.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
    funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)
  rw [← heq]
  exact (I.mem_ofType_ofTerm_subst hl₃ hsn hto).1 hB

/-! ## `S[1]`-typed aliases for `circleTy`, `circleBase`, `circleLoop` (avoiding `SetModel.uHomSeq` unfolding) -/

def s1Ty {Γ : Ctx.{4}} : Γ ⟶ U1.Ty := circleTy
def s1Base {Γ : Ctx.{4}} : Γ ⟶ U1.Tm := circleBase
def s1Loop {Γ : Ctx.{4}} : Γ ⟶ U1.Tm := circleLoop

set_option backward.isDefEq.respectTransparency false in
lemma s1Base_tp {Γ : Ctx.{4}} : s1Base (Γ := Γ) ≫ U1.tp = s1Ty := circleBase_tp
set_option backward.isDefEq.respectTransparency false in
lemma s1Loop_tp {Γ : Ctx.{4}} :
    s1Loop (Γ := Γ) ≫ U1.tp = I1.Id s1Base s1Base s1Base_tp s1Base_tp := circleLoop_tp
set_option backward.isDefEq.respectTransparency false in
lemma comp_s1Ty {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) : σ ≫ s1Ty = s1Ty := comp_circleTy σ
set_option backward.isDefEq.respectTransparency false in
lemma comp_s1Base {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) : σ ≫ s1Base = s1Base := comp_circleBase σ
set_option backward.isDefEq.respectTransparency false in
lemma comp_s1Loop {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ) : σ ≫ s1Loop = s1Loop := comp_circleLoop σ
def s1SecBase {Γ : Ctx.{4}} : Γ ⟶ U1.ext (s1Ty (Γ := Γ)) := U1.sec s1Ty s1Base s1Base_tp

lemma s1Ty_mem_ofType' {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cS1 : χ} (hS1 : I.ax cS1 2 = some s1Witness) {eS1 : SynthLean.Expr χ} :
    s1Ty (Γ := Γ.1) ∈ I.ofType Γ 1 (.el (.ax cS1 eS1)) :=
  s1Ty_mem_ofType I hS1

lemma s1Base_mem_ofTerm' {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cBase : χ} (hBase : I.ax cBase 1 = some s1BaseWitness) {eBase : SynthLean.Expr χ} :
    s1Base (Γ := Γ.1) ∈ I.ofTerm Γ 1 (.ax cBase eBase) :=
  s1Base_mem_ofTerm I hBase

lemma s1Loop_mem_ofTerm' {χ : Type*} (I : Interpretation χ S) {Γ : S.CObj}
    {cLoop : χ} (hLoop : I.ax cLoop 1 = some s1LoopWitness) {eLoop : SynthLean.Expr χ} :
    s1Loop (Γ := Γ.1) ∈ I.ofTerm Γ 1 (.ax cLoop eLoop) :=
  s1Loop_mem_ofTerm I hLoop

/-! ## Shared helper: applying a 3-argument closed lambda in its canonical 3-variable context -/

private lemma disp_eq_from_terminal {Γ : Ctx.{4}} (f : Γ ⟶ 𝟭_ Ctx.{4}) :
    f = isTerminal.from Γ :=
  isTerminal.hom_ext _ _

private lemma app_from_terminal_var_lam
    {U V W : Model.UnstructuredUniverse Ctx.{4}} (P : PolymorphicPi U V W)
    {A : 𝟭_ Ctx.{4} ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (body : U.ext A ⟶ V.Tm) (hbody : body ≫ V.tp = B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)
      (isTerminal.from (U.ext A) ≫ P.lam B body hbody)
      (by rw [← disp_eq_from_terminal (U.disp A), Category.assoc, P.lam_tp, ← P.Pi_comp])
      (U.var A) (U.var_tp A) = body := by
  have hdisp : isTerminal.from (U.ext A) = U.disp A := (disp_eq_from_terminal (U.disp A)).symm
  have haux : ∀ (f₁ f₂ : U.ext A ⟶ 𝟭_ Ctx.{4}) (hf : f₁ = f₂)
      (h1 : (f₁ ≫ P.lam B body hbody) ≫ W.tp = P.Pi (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B))
      (h2 : (f₂ ≫ P.lam B body hbody) ≫ W.tp = P.Pi (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)),
      P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B) (f₁ ≫ P.lam B body hbody) h1 (U.var A) (U.var_tp A) =
        P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B) (f₂ ≫ P.lam B body hbody) h2 (U.var A) (U.var_tp A) := by
    rintro _ _ rfl _ _; rfl
  exact (haux _ _ hdisp _ (by rw [Category.assoc, P.lam_tp, ← P.Pi_comp])).trans
    ((app_disp_var_eq_unLam P B (P.lam B body hbody) (P.lam_tp B body hbody)).trans (P.unLam_lam B body hbody))

private lemma app_disp_var_lam
    {U V W : Model.UnstructuredUniverse Ctx.{4}} (P : PolymorphicPi U V W)
    {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (body : U.ext A ⟶ V.Tm) (hbody : body ≫ V.tp = B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)
      (U.disp A ≫ P.lam B body hbody)
      (by rw [Category.assoc, P.lam_tp, ← P.Pi_comp])
      (U.var A) (U.var_tp A) = body :=
  (app_disp_var_eq_unLam P B (P.lam B body hbody) (P.lam_tp B body hbody)).trans
    (P.unLam_lam B body hbody)

private lemma mem_ofTerm_app_lam_step {χ : Type*} (I : Interpretation χ S)
    {l₁ l₃ : Nat} (hl₁ : l₁ < S.length + 1) (hl₃ : l₃ < S.length + 1)
    {Γ : S.CObj} (A : Γ.1 ⟶ S[l₁].Ty) (B : (Γ.snoc hl₁ A).1 ⟶ S[l₃].Ty)
    {eF eB : SynthLean.Expr χ}
    {f : Γ.1 ⟶ S[max l₁ l₃].Tm} (hf : f ∈ I.ofTerm Γ (max l₁ l₃) eF (Nat.max_lt.mpr ⟨hl₁, hl₃⟩))
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₃ eB hl₃)
    {w : (Γ.snoc hl₁ A).1 ⟶ S[l₃].Tm} (hw : w ≫ S[l₃].tp = B)
    (hfw : f = (S.polyPi l₁ l₃ hl₁ hl₃).lam B w hw) :
    w ∈ I.ofTerm (Γ.snoc hl₁ A) l₃
      (.app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eF.subst SynthLean.Expr.wk) (.bvar 0)) hl₃ := by
  subst hfw
  refine I.mem_ofTerm_app.2 ⟨hl₁, S[l₁].disp A ≫ (S.polyPi l₁ l₃ hl₁ hl₃).lam B w hw,
    I.mem_ofTerm_wk hl₁ (X := A) hf,
    S[l₁].var A, bvar_zero_mem I hl₁ A, S[l₁].disp A ≫ A, S[l₁].var_tp A,
    S[l₁].substWk (S[l₁].disp A) A (S[l₁].disp A ≫ A) rfl ≫ B,
    mem_ofType_substWk_self I hl₁ hl₃ A B hB,
    (Category.assoc _ _ _).trans
      ((congrArg (S[l₁].disp A ≫ ·) ((S.polyPi l₁ l₃ hl₁ hl₃).lam_tp B w hw)).trans
        ((S.polyPi l₁ l₃ hl₁ hl₃).Pi_comp (S[l₁].disp A) A rfl B).symm),
    (app_disp_var_lam (S.polyPi l₁ l₃ hl₁ hl₃) B w hw).symm⟩

private lemma mem_ofTerm_app_closed_lam_step {χ : Type*} (I : Interpretation χ S)
    {l₁ l₃ : Nat} (hl₁ : l₁ < S.length + 1) (hl₃ : l₃ < S.length + 1)
    (A : S.nilCObj.1 ⟶ S[l₁].Ty) (B : (S.nilCObj.snoc hl₁ A).1 ⟶ S[l₃].Ty)
    {cAx : χ} {eAx eB : SynthLean.Expr χ}
    {w : (S.nilCObj.snoc hl₁ A).1 ⟶ S[l₃].Tm} (hw : w ≫ S[l₃].tp = B)
    (hAx : I.ax cAx (max l₁ l₃) (Nat.max_lt.mpr ⟨hl₁, hl₃⟩) = some ((S.polyPi l₁ l₃ hl₁ hl₃).lam B w hw))
    (hB : B ∈ I.ofType (S.nilCObj.snoc hl₁ A) l₃ eB hl₃) :
    w ∈ I.ofTerm (S.nilCObj.snoc hl₁ A) l₃
      (.app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (.ax cAx eAx) (.bvar 0)) hl₃ :=
  I.mem_ofTerm_app.2 ⟨hl₁, isTerminal.from (S[l₁].ext A) ≫ (S.polyPi l₁ l₃ hl₁ hl₃).lam B w hw,
    I.mem_ofTerm_ax.2 ⟨_, hAx, rfl⟩,
    S[l₁].var A, bvar_zero_mem I hl₁ A, S[l₁].disp A ≫ A, S[l₁].var_tp A,
    S[l₁].substWk (S[l₁].disp A) A (S[l₁].disp A ≫ A) rfl ≫ B,
    mem_ofType_substWk_self I hl₁ hl₃ A B hB,
    (congrArg (· ≫ S[max l₁ l₃].tp) (congrArg (· ≫ _) (disp_eq_from_terminal (S[l₁].disp A)).symm)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (S[l₁].disp A ≫ ·) ((S.polyPi l₁ l₃ hl₁ hl₃).lam_tp B w hw)).trans
          ((S.polyPi l₁ l₃ hl₁ hl₃).Pi_comp (S[l₁].disp A) A rfl B).symm)),
    (app_from_terminal_var_lam (S.polyPi l₁ l₃ hl₁ hl₃) B w hw).symm⟩

private lemma idRec_refl_eq {Γ : Ctx.{4}} {A : Γ ⟶ U1.Ty}
    (a : Γ ⟶ U1.Tm) (a_tp : a ≫ U1.tp = A)
    (M : U1.ext (I1.weakenId a a_tp) ⟶ U1.Ty)
    (r : Γ ⟶ U1.Tm) (r_tp : r ≫ U1.tp = I1.reflInst a a_tp ≫ M) :
    E11.idRec a a_tp (I1.weakenId a a_tp) rfl M r r_tp a a_tp (I1.refl a a_tp) (I1.refl_tp a a_tp) = r := by
  dsimp only [PolymorphicIdElim.idRec]
  have hinst : I1.motiveInst a a_tp a a_tp (I1.refl a a_tp) (I1.refl_tp a a_tp) = I1.reflInst a a_tp := rfl
  rw [hinst]
  exact E11.reflSubst_jElim a a_tp M r r_tp

private lemma mem_ofType_wk_eq {χ : Type*} (I : Interpretation χ S)
    {l l' : Nat} (hl : l < S.length + 1) (hl' : l' < S.length + 1)
    {Γ : S.CObj} (X : Γ.1 ⟶ S[l'].Ty) {e e' : SynthLean.Expr χ} {se : Γ.1 ⟶ S[l].Ty}
    (H : se ∈ I.ofType Γ l e hl) (he : e.subst SynthLean.Expr.wk = e') :
    S[l'].disp X ≫ se ∈ I.ofType (Γ.snoc hl' X) l e' hl :=
  he ▸ I.mem_ofType_wk hl' (X := X) H

private lemma mem_ofTerm_wk_eq {χ : Type*} (I : Interpretation χ S)
    {l l' : Nat} (hl : l < S.length + 1) (hl' : l' < S.length + 1)
    {Γ : S.CObj} (X : Γ.1 ⟶ S[l'].Ty) {e e' : SynthLean.Expr χ} {se : Γ.1 ⟶ S[l].Tm}
    (H : se ∈ I.ofTerm Γ l e hl) (he : e.subst SynthLean.Expr.wk = e') :
    S[l'].disp X ≫ se ∈ I.ofTerm (Γ.snoc hl' X) l e' hl :=
  he ▸ I.mem_ofTerm_wk hl' (X := X) H

private lemma mem_ofTerm_idRec11 {χ : Type*} (I : Interpretation χ S)
    {Γ : S.CObj} {et eM er eu eh : SynthLean.Expr χ}
    {t : Γ.1 ⟶ U1.Tm} (ht : t ∈ I.ofTerm Γ 1 et)
    {A : Γ.1 ⟶ U1.Ty} (t_tp : t ≫ U1.tp = A)
    {M : U1.ext (I1.weakenId t t_tp) ⟶ U1.Ty}
    (hM : M ∈ I.ofType ((Γ.snoc h1lt A).snoc h1lt (I1.weakenId t t_tp)) 1 eM)
    {r : Γ.1 ⟶ U1.Tm} (hr : r ∈ I.ofTerm Γ 1 er)
    (r_tp : r ≫ U1.tp = I1.reflInst t t_tp ≫ M)
    {u : Γ.1 ⟶ U1.Tm} (hu : u ∈ I.ofTerm Γ 1 eu) (u_tp : u ≫ U1.tp = A)
    {h : Γ.1 ⟶ U1.Tm} (hh : h ∈ I.ofTerm Γ 1 eh) (h_tp : h ≫ U1.tp = I1.Id t u t_tp u_tp)
    {x : Γ.1 ⟶ U1.Tm}
    (hx : x = E11.idRec t t_tp (I1.weakenId t t_tp) rfl M r r_tp u u_tp h h_tp) :
    x ∈ I.ofTerm Γ 1 (.idRec 1 et eM er eu eh) :=
  I.mem_ofTerm_idRec.2 ⟨h1lt, t, ht, A, t_tp, I1.weakenId t t_tp, rfl, M, hM,
    r, hr, r_tp, u, hu, u_tp, h, hh, h_tp, hx⟩

/-! ## 3. Shared context `recΓ0..recΓ3` for `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop` -/

section CircleRecContext

abbrev recΓ0 : Ctx.{4} := 𝟭_ Ctx.{4}
def recT0 : recΓ0 ⟶ U2.Ty := (S.homSucc 1 (by decide)).wkU recΓ0
abbrev recΓ1 : Ctx.{4} := U2.ext recT0
def recA1 : recΓ1 ⟶ U1.Ty := S.el (i := 1) (by decide) (U2.var recT0) (U2.var_tp recT0)
abbrev recΓ2 : Ctx.{4} := U1.ext recA1
def recA2 : recΓ2 ⟶ U1.Ty := U1.disp recA1 ≫ recA1
def recB2 : recΓ2 ⟶ U1.Tm := U1.var recA1
lemma recB2_tp : recB2 ≫ U1.tp = recA2 := U1.var_tp recA1
def recL2 : recΓ2 ⟶ U1.Ty := I1.Id recB2 recB2 recB2_tp recB2_tp
abbrev recΓ3 : Ctx.{4} := U1.ext recL2
def recA3 : recΓ3 ⟶ U1.Ty := U1.disp recL2 ≫ recA2
def recB3 : recΓ3 ⟶ U1.Tm := U1.disp recL2 ≫ recB2
lemma recB3_tp : recB3 ≫ U1.tp = recA3 := by dsimp only [recB3, recA3]; rw [Category.assoc, recB2_tp]
def recL3 : recΓ3 ⟶ U1.Tm := U1.var recL2
lemma recL3_tp : recL3 ≫ U1.tp = I1.Id recB3 recB3 recB3_tp recB3_tp := by
  dsimp only [recL3]
  rw [U1.var_tp]
  exact (I1.Id_comp (U1.disp recL2) recB2 recB2 recB2_tp recB2_tp).symm

abbrev recC0 : S.CObj := S.nilCObj
abbrev recC1 : S.CObj := recC0.snoc h2lt recT0
abbrev recC2 : S.CObj := recC1.snoc h1lt recA1
abbrev recC3 : S.CObj := recC2.snoc h1lt recL2

lemma recA1_mem {χ : Type*} (I : Interpretation χ S) :
    recA1 ∈ I.ofType recC1 1 (.el (.bvar 0)) :=
  I.mem_ofType_el.2 ⟨by decide, _, bvar_zero_mem I _ _, U2.var_tp recT0, rfl⟩

lemma recA2_mem {χ : Type*} (I : Interpretation χ S) :
    recA2 ∈ I.ofType recC2 1 (.el (.bvar 1)) :=
  I.mem_ofType_wk (by decide) (X := recA1) (recA1_mem I)

lemma recL2_mem {χ : Type*} (I : Interpretation χ S) :
    recL2 ∈ I.ofType recC2 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) :=
  I.mem_ofType_Id.2 ⟨_, recA2_mem I, _, bvar_zero_mem I _ _, _, bvar_zero_mem I _ _,
    recB2_tp, recB2_tp, rfl⟩

lemma recA3_mem {χ : Type*} (I : Interpretation χ S) :
    recA3 ∈ I.ofType recC3 1 (.el (.bvar 2)) :=
  I.mem_ofType_wk (by decide) (X := recL2) (recA2_mem I)

lemma recB3_mem {χ : Type*} (I : Interpretation χ S) :
    recB3 ∈ I.ofTerm recC3 1 (.bvar 1) :=
  bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _)

lemma recL3_mem {χ : Type*} (I : Interpretation χ S) :
    recL3 ∈ I.ofTerm recC3 1 (.bvar 0) :=
  bvar_zero_mem I _ _

/-- Helper to package a `recΓ3`-term into a closed level-2 witness `recΓ0 ⟶ U2.Tm`. -/
def recCloseTm (T3 : recΓ3 ⟶ U1.Ty) (w3 : recΓ3 ⟶ U1.Tm) (hw3 : w3 ≫ U1.tp = T3) :
    recΓ0 ⟶ U2.Tm :=
  let w2 : recΓ2 ⟶ U1.Tm := P11.lam T3 w3 hw3
  let w1 : recΓ1 ⟶ U1.Tm := P11.lam (P11.Pi T3) w2 (P11.lam_tp ..)
  P21.lam (P11.Pi (P11.Pi T3)) w1 (P11.lam_tp ..)

def recCloseTy (T3 : recΓ3 ⟶ U1.Ty) : recΓ0 ⟶ U2.Ty :=
  P21.Pi (P11.Pi (P11.Pi T3))

lemma recCloseTm_tp (T3 : recΓ3 ⟶ U1.Ty) (w3 : recΓ3 ⟶ U1.Tm) (hw3 : w3 ≫ U1.tp = T3) :
    recCloseTm T3 w3 hw3 ≫ U2.tp = recCloseTy T3 :=
  P21.lam_tp ..

def recCloseExpr {χ : Type*} (eT3 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 2 1 (.univ 1) (.pi 1 1 (.el (.bvar 0)) (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) eT3))

lemma recCloseTy_mem {χ : Type*} (I : Interpretation χ S)
    {T3 : recΓ3 ⟶ U1.Ty} {eT3 : SynthLean.Expr χ}
    (hT3 : T3 ∈ I.ofType recC3 1 eT3) :
    recCloseTy T3 ∈ I.ofType S.nilCObj 2 (recCloseExpr eT3) :=
  I.mem_ofType_pi.2 ⟨rfl, recT0, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, _,
    I.mem_ofType_pi.2 ⟨rfl, recA1, recA1_mem I, _,
      I.mem_ofType_pi.2 ⟨rfl, recL2, recL2_mem I, _, hT3, rfl⟩, rfl⟩, rfl⟩

/-- Applying a closed `recCloseTm` axiom to `(.bvar 2) (.bvar 1) (.bvar 0)` in `recC3`
evaluates strictly to `w3`! -/
def recApp3Expr {χ : Type*} (cAx : χ) (eAx eT3 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let upWk := SynthLean.Expr.up wk
  let eT2 : SynthLean.Expr χ := .pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) eT3
  let eT1 : SynthLean.Expr χ := .pi 1 1 (.el (.bvar 0)) eT2
  let a1 : SynthLean.Expr χ := .app 2 (eT1.subst upWk) (.ax cAx eAx) (.bvar 0)
  let a2 : SynthLean.Expr χ := .app 1 (eT2.subst upWk) (a1.subst wk) (.bvar 0)
  .app 1 (eT3.subst upWk) (a2.subst wk) (.bvar 0)

lemma recApp3_mem {χ : Type*} (I : Interpretation χ S)
    {cAx : χ} {eAx eT3 : SynthLean.Expr χ}
    {T3 : recΓ3 ⟶ U1.Ty} {w3 : recΓ3 ⟶ U1.Tm} (hw3 : w3 ≫ U1.tp = T3)
    (hAx : I.ax cAx 2 = some (recCloseTm T3 w3 hw3))
    (hT3 : T3 ∈ I.ofType recC3 1 eT3) :
    w3 ∈ I.ofTerm recC3 1 (recApp3Expr cAx eAx eT3) := by
  let eT2 : SynthLean.Expr χ := .pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) eT3
  let eT1 : SynthLean.Expr χ := .pi 1 1 (.el (.bvar 0)) eT2
  have hT2 : P11.Pi T3 ∈ I.ofType recC2 1 eT2 :=
    I.mem_ofType_pi.2 ⟨rfl, recL2, recL2_mem I, _, hT3, rfl⟩
  have hT1 : P11.Pi (P11.Pi T3) ∈ I.ofType recC1 1 eT1 :=
    I.mem_ofType_pi.2 ⟨rfl, recA1, recA1_mem I, _, hT2, rfl⟩
  have ha1 := mem_ofTerm_app_closed_lam_step I h2lt h1lt recT0 (P11.Pi (P11.Pi T3))
    (cAx := cAx) (eAx := eAx) (w := P11.lam (P11.Pi T3) (P11.lam T3 w3 hw3) (P11.lam_tp ..))
    (P11.lam_tp ..) hAx hT1
  have ha2 := mem_ofTerm_app_lam_step I h1lt h1lt (Γ := recC1) recA1 (P11.Pi T3)
    ha1 hT2 (w := P11.lam T3 w3 hw3) (P11.lam_tp ..) rfl
  exact mem_ofTerm_app_lam_step I h1lt h1lt (Γ := recC2) recL2 T3 ha2 hT3 (w := w3) hw3 rfl

/-! ## 4. `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop` -/

def s1Rec₁BodyTy : recΓ3 ⟶ U1.Ty := P11.Pi (U1.disp (circleTy (Γ := recΓ3)) ≫ recA3)
def s1Rec₁BodyTm : recΓ3 ⟶ U1.Tm :=
  P11.lam (U1.disp (circleTy (Γ := recΓ3)) ≫ recA3)
    (circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp)
    (circleRecSection_tp recA3 recB3 recB3_tp recL3 recL3_tp)
lemma s1Rec₁BodyTm_tp : s1Rec₁BodyTm ≫ U1.tp = s1Rec₁BodyTy := P11.lam_tp ..

def s1Rec₁Type : recΓ0 ⟶ U2.Ty := recCloseTy s1Rec₁BodyTy
def s1Rec₁Witness : recΓ0 ⟶ U2.Tm := recCloseTm s1Rec₁BodyTy s1Rec₁BodyTm s1Rec₁BodyTm_tp
lemma s1Rec₁Witness_tp : s1Rec₁Witness ≫ U2.tp = s1Rec₁Type := recCloseTm_tp ..

def s1Rec₁BodyExpr {χ : Type*} (cS1 : χ) (eS1 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 1 1 (.el (.ax cS1 eS1)) (.el (.bvar 3))

def s1Rec₁Expr {χ : Type*} (cS1 : χ) (eS1 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  recCloseExpr (s1Rec₁BodyExpr cS1 eS1)

lemma s1Rec₁BodyTy_mem {χ : Type*} (I : Interpretation χ S)
    {cS1 : χ} (hS1 : I.ax cS1 2 = some s1Witness) {eS1 : SynthLean.Expr χ} :
    s1Rec₁BodyTy ∈ I.ofType recC3 1 (s1Rec₁BodyExpr cS1 eS1) :=
  I.mem_ofType_pi.2 ⟨rfl, circleTy, s1Ty_mem_ofType I hS1, U1.disp circleTy ≫ recA3,
    I.mem_ofType_wk h1lt (X := circleTy) (recA3_mem I), rfl⟩

lemma s1Rec₁Type_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 : χ} (hS1 : I.ax cS1 2 = some s1Witness) {eS1 : SynthLean.Expr χ} :
    s1Rec₁Type ∈ I.ofType S.nilCObj 2 (s1Rec₁Expr cS1 eS1) :=
  recCloseTy_mem I (s1Rec₁BodyTy_mem I hS1)

set_option backward.isDefEq.respectTransparency false in
/-- Strict evaluation of `S1.rec₁ A b l S1.base` to `recB3` in `recC3`. -/
lemma s1Rec₁AppBase_eq :
    P11.app (U1.disp (circleTy (Γ := recΓ3)) ≫ recA3) s1Rec₁BodyTm s1Rec₁BodyTm_tp
      (circleBase (Γ := recΓ3)) circleBase_tp = recB3 := by
  dsimp only [PolymorphicPi.app, s1Rec₁BodyTm]
  rw [P11.unLam_lam]
  exact sec_base_comp_circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp

def s1Rec₁BaseBodyTy : recΓ3 ⟶ U1.Ty := I1.Id recB3 recB3 recB3_tp recB3_tp
def s1Rec₁BaseBodyTm : recΓ3 ⟶ U1.Tm := I1.refl recB3 recB3_tp
lemma s1Rec₁BaseBodyTm_tp : s1Rec₁BaseBodyTm ≫ U1.tp = s1Rec₁BaseBodyTy := I1.refl_tp recB3 recB3_tp

def s1Rec₁BaseType : recΓ0 ⟶ U2.Ty := recCloseTy s1Rec₁BaseBodyTy
def s1Rec₁BaseWitness : recΓ0 ⟶ U2.Tm := recCloseTm s1Rec₁BaseBodyTy s1Rec₁BaseBodyTm s1Rec₁BaseBodyTm_tp
lemma s1Rec₁BaseWitness_tp : s1Rec₁BaseWitness ≫ U2.tp = s1Rec₁BaseType := recCloseTm_tp ..

def s1Rec₁BaseBodyExpr {χ : Type*} (cS1 cBase cRec : χ)
    (eS1 eBase eRec : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let f := recApp3Expr cRec eRec (s1Rec₁BodyExpr cS1 eS1)
  .Id (.el (.bvar 2)) (.app 1 (.el (.bvar 3)) f (.ax cBase eBase)) (.bvar 1)

def s1Rec₁BaseExpr {χ : Type*} (cS1 cBase cRec : χ)
    (eS1 eBase eRec : SynthLean.Expr χ) : SynthLean.Expr χ :=
  recCloseExpr (s1Rec₁BaseBodyExpr cS1 cBase cRec eS1 eBase eRec)

lemma s1Rec₁BaseBodyTy_mem {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase cRec : χ}
    (hS1 : I.ax cS1 2 = some s1Witness)
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hRec : I.ax cRec 2 = some s1Rec₁Witness)
    {eS1 eBase eRec : SynthLean.Expr χ} :
    s1Rec₁BaseBodyTy ∈ I.ofType recC3 1 (s1Rec₁BaseBodyExpr cS1 cBase cRec eS1 eBase eRec) := by
  have hf := recApp3_mem I (eAx := eRec) s1Rec₁BodyTm_tp hRec (s1Rec₁BodyTy_mem I hS1 (eS1 := eS1))
  have hfBase : recB3 ∈ I.ofTerm recC3 1
      (.app 1 (.el (.bvar 3)) (recApp3Expr cRec eRec (s1Rec₁BodyExpr cS1 eS1)) (.ax cBase eBase)) :=
    I.mem_ofTerm_app.2 ⟨h1lt, s1Rec₁BodyTm, hf,
      circleBase, s1Base_mem_ofTerm I hBase, circleTy, circleBase_tp,
      U1.disp circleTy ≫ recA3, I.mem_ofType_wk h1lt (X := circleTy) (recA3_mem I),
      s1Rec₁BodyTm_tp, s1Rec₁AppBase_eq.symm⟩
  exact I.mem_ofType_Id.2 ⟨recA3, recA3_mem I, recB3, hfBase, recB3, recB3_mem I,
    recB3_tp, recB3_tp, rfl⟩

lemma s1Rec₁BaseType_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase cRec : χ}
    (hS1 : I.ax cS1 2 = some s1Witness)
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hRec : I.ax cRec 2 = some s1Rec₁Witness)
    {eS1 eBase eRec : SynthLean.Expr χ} :
    s1Rec₁BaseType ∈ I.ofType S.nilCObj 2 (s1Rec₁BaseExpr cS1 cBase cRec eS1 eBase eRec) :=
  recCloseTy_mem I (s1Rec₁BaseBodyTy_mem I hS1 hBase hRec)

/-! ### `S1.rec₁_loop` -/

/-- The motive of `trans₁ (I1.refl recB3 recB3_tp) p`: `λ x p, Id recA3 recB3 x`. -/
def transReflMotive : U1.ext (I1.weakenId recB3 recB3_tp) ⟶ U1.Ty :=
  I1.Id (A := U1.disp (I1.weakenId recB3 recB3_tp) ≫ U1.disp recA3 ≫ recA3)
    (U1.disp (I1.weakenId recB3 recB3_tp) ≫ U1.disp recA3 ≫ recB3)
    (U1.disp (I1.weakenId recB3 recB3_tp) ≫ U1.var recA3)
    (by rw [Category.assoc, Category.assoc, recB3_tp])
    (by rw [Category.assoc, U1.var_tp])

lemma transReflMotive_refl :
    I1.reflInst recB3 recB3_tp ≫ transReflMotive = I1.Id recB3 recB3 recB3_tp recB3_tp := by
  dsimp only [transReflMotive]
  rw [← I1.Id_comp]
  have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
      {u₁ u₂ v₁ v₂ : recΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
      (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
      I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact haux (by rw [← Category.assoc, reflInst_disp', ← Category.assoc, U1.sec_disp, Category.id_comp])
    (by rw [← Category.assoc, reflInst_disp', ← Category.assoc, U1.sec_disp, Category.id_comp])
    (by rw [← Category.assoc, reflInst_disp', U1.sec_var]) _ _ recB3_tp recB3_tp

set_option backward.isDefEq.respectTransparency false in
def transReflL : recΓ3 ⟶ U1.Tm :=
  E11.idRec recB3 recB3_tp (I1.weakenId recB3 recB3_tp) rfl transReflMotive
    (I1.refl recB3 recB3_tp) ((I1.refl_tp ..).trans transReflMotive_refl.symm)
    recB3 recB3_tp recL3 recL3_tp

lemma transReflL_tp : transReflL ≫ U1.tp = I1.Id recB3 recB3 recB3_tp recB3_tp := by
  dsimp only [transReflL]
  rw [E11.idRec_tp]
  dsimp only [transReflMotive]
  rw [← I1.Id_comp]
  have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
      {u₁ u₂ v₁ v₂ : recΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
      (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
      I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact haux (by rw [← Category.assoc, U1.substCons_disp, ← Category.assoc, U1.sec_disp, Category.id_comp])
    (by rw [← Category.assoc, U1.substCons_disp, ← Category.assoc, U1.sec_disp, Category.id_comp])
    (by rw [← Category.assoc, U1.substCons_disp, U1.sec_var]) _ _ recB3_tp recB3_tp

/-- Witness for `Id (trans₁ (refl recB3) recL3) recL3` via `E11.idRec` (the `trans₁_rfl_left` proof). -/
def s1Rec₁LoopBodyTy : recΓ3 ⟶ U1.Ty :=
  I1.Id transReflL recL3 transReflL_tp recL3_tp

set_option backward.isDefEq.respectTransparency false in
def s1Rec₁LoopBodyTm : recΓ3 ⟶ U1.Tm :=
  let jTrans := E11.jElim recB3 recB3_tp transReflMotive (I1.refl recB3 recB3_tp)
    (by rw [I1.refl_tp, transReflMotive_refl])
  have hjTrans_tp : jTrans ≫ U1.tp = transReflMotive := E11.jElim_tp ..
  have hv_tp : U1.var (I1.weakenId recB3 recB3_tp) ≫ U1.tp = transReflMotive := by
    rw [U1.var_tp]
    dsimp only [transReflMotive]
    exact (I1.Id_comp ..).symm
  let M_eq : U1.ext (I1.weakenId recB3 recB3_tp) ⟶ U1.Ty :=
    I1.Id jTrans (U1.var (I1.weakenId recB3 recB3_tp)) hjTrans_tp hv_tp
  have hM_refl : I1.reflInst recB3 recB3_tp ≫ M_eq =
      I1.Id (I1.refl recB3 recB3_tp) (I1.refl recB3 recB3_tp) (I1.refl_tp ..) (I1.refl_tp ..) := by
    dsimp only [M_eq]
    rw [← I1.Id_comp]
    have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
        {u₁ u₂ v₁ v₂ : recΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
        (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
        I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact haux transReflMotive_refl
      (E11.reflSubst_jElim ..)
      (U1.substCons_var ..) _ _ (I1.refl_tp ..) (I1.refl_tp ..)
  E11.idRec recB3 recB3_tp (I1.weakenId recB3 recB3_tp) rfl M_eq
    (I1.refl (I1.refl recB3 recB3_tp) (I1.refl_tp ..))
    ((I1.refl_tp ..).trans hM_refl.symm)
    recB3 recB3_tp recL3 recL3_tp

lemma s1Rec₁LoopBodyTm_tp : s1Rec₁LoopBodyTm ≫ U1.tp = s1Rec₁LoopBodyTy := by
  dsimp only [s1Rec₁LoopBodyTm, s1Rec₁LoopBodyTy]
  rw [E11.idRec_tp, ← I1.Id_comp]
  have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
      {u₁ u₂ v₁ v₂ : recΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
      (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
      I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact haux (by
      dsimp only [transReflMotive]
      rw [← I1.Id_comp]
      exact haux (by rw [← Category.assoc, U1.substCons_disp, ← Category.assoc, U1.sec_disp, Category.id_comp])
        (by rw [← Category.assoc, U1.substCons_disp, ← Category.assoc, U1.sec_disp, Category.id_comp])
        (by rw [← Category.assoc, U1.substCons_disp, U1.sec_var]) _ _ recB3_tp recB3_tp)
    rfl (U1.substCons_var ..) _ _ transReflL_tp recL3_tp

def s1Rec₁LoopType : recΓ0 ⟶ U2.Ty := recCloseTy s1Rec₁LoopBodyTy
def s1Rec₁LoopWitness : recΓ0 ⟶ U2.Tm := recCloseTm s1Rec₁LoopBodyTy s1Rec₁LoopBodyTm s1Rec₁LoopBodyTm_tp
lemma s1Rec₁LoopWitness_tp : s1Rec₁LoopWitness ≫ U2.tp = s1Rec₁LoopType := recCloseTm_tp ..

def s1Rec₁LoopBodyExpr {χ : Type*} (cS1 cBase cLoop cRec cRecBase : χ)
    (eS1 eBase eLoop eRec eRecBase : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let f := recApp3Expr cRec eRec (s1Rec₁BodyExpr cS1 eS1)
  let fBase : SynthLean.Expr χ := .app 1 (.el (.bvar 3)) f (.ax cBase eBase)
  let rb := recApp3Expr cRecBase eRecBase (s1Rec₁BaseBodyExpr cS1 cBase cRec eS1 eBase eRec)
  let srb : SynthLean.Expr χ :=
    .idRec 1 fBase (.Id (.el (.bvar 4)) (.bvar 1) ((fBase.subst wk).subst wk)) (.refl fBase) (.bvar 1) rb
  let apf : SynthLean.Expr χ :=
    .idRec 1 (.ax cBase eBase)
      (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk)
        (.app 1 (.el (.bvar 5)) ((f.subst wk).subst wk) (.bvar 1)))
      (.refl fBase) (.ax cBase eBase) (.ax cLoop eLoop)
  let apf_rb : SynthLean.Expr χ :=
    .idRec 1 fBase (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk) (.bvar 1)) apf (.bvar 1) rb
  let lhs : SynthLean.Expr χ :=
    .idRec 1 fBase (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 1)) srb (.bvar 1) apf_rb
  .Id (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 1)) lhs (.bvar 0)

def s1Rec₁LoopExpr {χ : Type*} (cS1 cBase cLoop cRec cRecBase : χ)
    (eS1 eBase eLoop eRec eRecBase : SynthLean.Expr χ) : SynthLean.Expr χ :=
  recCloseExpr (s1Rec₁LoopBodyExpr cS1 cBase cLoop cRec cRecBase eS1 eBase eLoop eRec eRecBase)

set_option backward.isDefEq.respectTransparency false in
private lemma ap₁_circleRec_loop'
    (M_ap : U1.ext (I1.weakenId (s1Base (Γ := recΓ3)) s1Base_tp) ⟶ U1.Ty)
    (hM_ap_eq : M_ap = U1.disp (I1.weakenId (s1Base (Γ := recΓ3)) s1Base_tp) ≫
      I1.Id (U1.disp s1Ty ≫ recB3) (circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp)
        (by rw [Category.assoc, recB3_tp]; rfl) (circleRecSection_tp recA3 recB3 recB3_tp recL3 recL3_tp))
    (hM_ap_refl : I1.refl recB3 recB3_tp ≫ U1.tp =
      I1.reflInst (s1Base (Γ := recΓ3)) s1Base_tp ≫ M_ap) :
    E11.idRec (s1Base (Γ := recΓ3)) s1Base_tp (I1.weakenId s1Base s1Base_tp) rfl
      M_ap (I1.refl recB3 recB3_tp) hM_ap_refl
      s1Base s1Base_tp s1Loop s1Loop_tp = recL3 := by
  subst hM_ap_eq
  exact ap₁_circleRec_loop recA3 recB3 recB3_tp recL3 recL3_tp
    (E11.jElim s1Base s1Base_tp _ (I1.refl recB3 recB3_tp) hM_ap_refl)
    (E11.jElim_tp ..) (E11.reflSubst_jElim ..)

set_option backward.isDefEq.respectTransparency false in
private lemma sec_s1Base_comp_circleRecSection :
    U1.sec s1Ty (s1Base (Γ := recΓ3)) s1Base_tp ≫
      circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp = recB3 :=
  sec_base_comp_circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp

lemma s1Rec₁LoopType_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase cLoop cRec cRecBase : χ}
    (hS1 : I.ax cS1 2 = some s1Witness)
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hLoop : I.ax cLoop 1 = some s1LoopWitness)
    (hRec : I.ax cRec 2 = some s1Rec₁Witness)
    (hRecBase : I.ax cRecBase 2 = some s1Rec₁BaseWitness)
    {eS1 eBase eLoop eRec eRecBase : SynthLean.Expr χ} :
    s1Rec₁LoopType ∈ I.ofType S.nilCObj 2
      (s1Rec₁LoopExpr cS1 cBase cLoop cRec cRecBase eS1 eBase eLoop eRec eRecBase) := by
  apply recCloseTy_mem I
  let wk := SynthLean.Expr.wk (χ := χ)
  let f := recApp3Expr cRec eRec (s1Rec₁BodyExpr cS1 eS1)
  let fBase : SynthLean.Expr χ := .app 1 (.el (.bvar 3)) f (.ax cBase eBase)
  let rb := recApp3Expr cRecBase eRecBase (s1Rec₁BaseBodyExpr cS1 cBase cRec eS1 eBase eRec)
  have hf := recApp3_mem I (eAx := eRec) s1Rec₁BodyTm_tp hRec (s1Rec₁BodyTy_mem I hS1 (eS1 := eS1))
  have hfBase : recB3 ∈ I.ofTerm recC3 1 fBase :=
    I.mem_ofTerm_app.2 ⟨h1lt, s1Rec₁BodyTm, hf,
      circleBase, s1Base_mem_ofTerm I hBase, circleTy, circleBase_tp,
      U1.disp circleTy ≫ recA3, I.mem_ofType_wk h1lt (X := circleTy) (recA3_mem I),
      s1Rec₁BodyTm_tp, s1Rec₁AppBase_eq.symm⟩
  have hrb : I1.refl recB3 recB3_tp ∈ I.ofTerm recC3 1 rb :=
    recApp3_mem I (eAx := eRecBase) s1Rec₁BaseBodyTm_tp hRecBase
      (s1Rec₁BaseBodyTy_mem I hS1 hBase hRec (eS1 := eS1) (eBase := eBase) (eRec := eRec))
  have hrefl : I1.refl recB3 recB3_tp ∈ I.ofTerm recC3 1 (.refl fBase) :=
    I.mem_ofTerm_refl.2 ⟨recB3, hfBase, by
      have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
          (h1 : recB3 ≫ U1.tp = A₁) (h2 : recB3 ≫ U1.tp = A₂),
          I1.refl recB3 h1 = I1.refl recB3 h2 := by rintro _ _ rfl _ _; rfl
      exact haux recB3_tp.symm recB3_tp rfl⟩
  -- Contexts for `idRec` motives over `recA3` and `circleTy`
  let wIdB := I1.weakenId recB3 recB3_tp
  let cIdB := (recC3.snoc h1lt recA3).snoc h1lt wIdB
  have hA_idB := mem_ofType_wk_eq I h1lt h1lt wIdB
    (mem_ofType_wk_eq I h1lt h1lt recA3 (recA3_mem I) (e' := .el (.bvar 3)) rfl)
    (e' := .el (.bvar 4)) rfl
  have hB_idB := mem_ofTerm_wk_eq I h1lt h1lt wIdB
    (mem_ofTerm_wk_eq I h1lt h1lt recA3 (recB3_mem I) (e' := .bvar 2) rfl)
    (e' := .bvar 3) rfl
  have hfBase_idB := mem_ofTerm_wk_eq I h1lt h1lt wIdB
    (mem_ofTerm_wk_eq I h1lt h1lt recA3 hfBase rfl) rfl
  have hv1_idB : U1.disp wIdB ≫ U1.var recA3 ∈ I.ofTerm cIdB 1 (.bvar 1) :=
    bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _)
  -- 1. `srb` evaluates strictly to `I1.refl recB3 recB3_tp`
  let M_symm : U1.ext wIdB ⟶ U1.Ty :=
    I1.Id (U1.disp wIdB ≫ U1.var recA3) (U1.disp wIdB ≫ U1.disp recA3 ≫ recB3)
      (by rw [Category.assoc, U1.var_tp]) (by rw [Category.assoc, Category.assoc, recB3_tp])
  have hM_symm : M_symm ∈ I.ofType cIdB 1 (.Id (.el (.bvar 4)) (.bvar 1) ((fBase.subst wk).subst wk)) :=
    I.mem_ofType_Id.2 ⟨_, hA_idB, _, hv1_idB, _, hfBase_idB,
      (Category.assoc _ _ _).trans (congrArg _ (U1.var_tp _)),
      (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ recB3_tp))), rfl⟩
  have hM_symm_refl : I1.reflInst recB3 recB3_tp ≫ M_symm = I1.Id recB3 recB3 recB3_tp recB3_tp := by
    dsimp only [M_symm]; rw [← I1.Id_comp]
    have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
        {u₁ u₂ v₁ v₂ : recΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
        (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
        I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact haux (by rw [← Category.assoc, reflInst_disp', ← Category.assoc, U1.sec_disp, Category.id_comp])
      (by rw [← Category.assoc, reflInst_disp', U1.sec_var])
      (by rw [← Category.assoc, reflInst_disp', ← Category.assoc, U1.sec_disp, Category.id_comp]) _ _ recB3_tp recB3_tp
  have hsrb : I1.refl recB3 recB3_tp ∈ I.ofTerm recC3 1
      (.idRec 1 fBase (.Id (.el (.bvar 4)) (.bvar 1) ((fBase.subst wk).subst wk)) (.refl fBase) (.bvar 1) rb) :=
    mem_ofTerm_idRec11 I hfBase recB3_tp hM_symm hrefl ((I1.refl_tp ..).trans hM_symm_refl.symm)
      (recB3_mem I) recB3_tp hrb (I1.refl_tp ..)
      (idRec_refl_eq recB3 recB3_tp M_symm (I1.refl recB3 recB3_tp) _).symm
  -- 2. `apf` evaluates strictly to `recL3` (by `ap₁_circleRec_loop'`!)
  let wIdS1 := I1.weakenId (s1Base (Γ := recΓ3)) s1Base_tp
  let cIdS1 := (recC3.snoc h1lt (s1Ty (Γ := recΓ3))).snoc h1lt wIdS1
  have hA_idS1 := mem_ofType_wk_eq I h1lt h1lt wIdS1
    (mem_ofType_wk_eq I h1lt h1lt (s1Ty (Γ := recΓ3)) (recA3_mem I) (e' := .el (.bvar 3)) rfl)
    (e' := .el (.bvar 4)) rfl
  have hfBase_idS1 := mem_ofTerm_wk_eq I h1lt h1lt wIdS1
    (mem_ofTerm_wk_eq I h1lt h1lt (s1Ty (Γ := recΓ3)) hfBase rfl) rfl
  have hfx1 : circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp ∈
      I.ofTerm (recC3.snoc h1lt (s1Ty (Γ := recΓ3))) 1 (.app 1 (.el (.bvar 4)) (f.subst wk) (.bvar 0)) := by
    have hfwk := mem_ofTerm_wk_eq I h1lt h1lt (s1Ty (Γ := recΓ3)) hf (e' := f.subst wk) rfl
    have hAwk := mem_ofType_wk_eq I h1lt h1lt (U1.disp s1Ty ≫ s1Ty)
      (mem_ofType_wk_eq I h1lt h1lt (s1Ty (Γ := recΓ3)) (recA3_mem I) (e' := .el (.bvar 3)) rfl)
      (e' := .el (.bvar 4)) rfl
    refine I.mem_ofTerm_app.2 ⟨h1lt, U1.disp s1Ty ≫ s1Rec₁BodyTm, hfwk,
      U1.var s1Ty, bvar_zero_mem I _ _, U1.disp s1Ty ≫ s1Ty, U1.var_tp s1Ty,
      U1.disp (U1.disp s1Ty ≫ s1Ty) ≫ U1.disp s1Ty ≫ recA3, hAwk,
      by
        change (U1.disp s1Ty ≫ s1Rec₁BodyTm) ≫ U1.tp = _
        rw [Category.assoc, s1Rec₁BodyTm_tp]
        dsimp only [s1Rec₁BodyTy]
        exact (P11.Pi_comp (U1.disp s1Ty) s1Ty rfl _).symm.trans
          (congrArg P11.Pi ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ recA3) (U1.substWk_disp ..)).trans (Category.assoc _ _ _)))),
      ?_⟩
    have h1 := app_disp_var_eq_unLam P11 (U1.disp s1Ty ≫ recA3) s1Rec₁BodyTm s1Rec₁BodyTm_tp
    have h2 : P11.unLam (U1.disp s1Ty ≫ recA3) s1Rec₁BodyTm s1Rec₁BodyTm_tp =
        circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp := P11.unLam_lam ..
    have haux : ∀ {B₁ B₂ : U1.ext (U1.disp s1Ty ≫ s1Ty) ⟶ U1.Ty} (hB : B₁ = B₂)
        (h1 : (U1.disp s1Ty ≫ s1Rec₁BodyTm) ≫ U1.tp = P11.Pi B₁)
        (h2 : (U1.disp s1Ty ≫ s1Rec₁BodyTm) ≫ U1.tp = P11.Pi B₂),
        P11.app B₁ (U1.disp s1Ty ≫ s1Rec₁BodyTm) h1 (U1.var s1Ty) (U1.var_tp s1Ty) =
          P11.app B₂ (U1.disp s1Ty ≫ s1Rec₁BodyTm) h2 (U1.var s1Ty) (U1.var_tp s1Ty) := by
      rintro _ _ rfl _ _; rfl
    exact (h1.trans h2).symm.trans (haux (by rw [← Category.assoc, substWk_disp, Category.assoc]; rfl) _ _)
  have hf_x_idS1 := mem_ofTerm_wk_eq I h1lt h1lt wIdS1 hfx1
    (e' := .app 1 (.el (.bvar 5)) ((f.subst wk).subst wk) (.bvar 1))
    (by simp [SynthLean.Expr.subst, SynthLean.Expr.up, wk]; rfl)
  let M_ap : U1.ext wIdS1 ⟶ U1.Ty :=
    U1.disp wIdS1 ≫ I1.Id (U1.disp s1Ty ≫ recB3) (circleRecSection recA3 recB3 recB3_tp recL3 recL3_tp)
      (by rw [Category.assoc, recB3_tp]; rfl) (circleRecSection_tp recA3 recB3 recB3_tp recL3 recL3_tp)
  have hM_ap : M_ap ∈ I.ofType cIdS1 1
      (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk)
        (.app 1 (.el (.bvar 5)) ((f.subst wk).subst wk) (.bvar 1))) := by
    refine I.mem_ofType_Id.2 ⟨_, hA_idS1, _, hfBase_idS1, _, hf_x_idS1,
      (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ recB3_tp))),
      (Category.assoc _ _ _).trans (congrArg _ (circleRecSection_tp ..)), ?_⟩
    dsimp only [M_ap]
    exact (I1.Id_comp ..).symm
  have hM_ap_refl : I1.reflInst (s1Base (Γ := recΓ3)) s1Base_tp ≫ M_ap =
      I1.Id recB3 recB3 recB3_tp recB3_tp := by
    dsimp only [M_ap]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (reflInst_disp' ..))).trans ?_
    refine (I1.Id_comp (U1.sec s1Ty s1Base s1Base_tp) _ _ _ _).symm.trans ?_
    have haux : ∀ {A₁ A₂ : recΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
        {u₁ u₂ v₁ v₂ : recΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
        (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
        I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact haux
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ recA3) (U1.sec_disp ..)).trans (Category.id_comp _)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ recB3) (U1.sec_disp ..)).trans (Category.id_comp _)))
      sec_s1Base_comp_circleRecSection _ _ recB3_tp recB3_tp
  have hapf : recL3 ∈ I.ofTerm recC3 1
      (.idRec 1 (.ax cBase eBase)
        (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk)
          (.app 1 (.el (.bvar 5)) ((f.subst wk).subst wk) (.bvar 1)))
        (.refl fBase) (.ax cBase eBase) (.ax cLoop eLoop)) :=
    mem_ofTerm_idRec11 I (s1Base_mem_ofTerm' I hBase) s1Base_tp hM_ap hrefl
      ((I1.refl_tp ..).trans hM_ap_refl.symm) (s1Base_mem_ofTerm' I hBase) s1Base_tp
      (s1Loop_mem_ofTerm' I hLoop) s1Loop_tp
      (ap₁_circleRec_loop' M_ap rfl ((I1.refl_tp ..).trans hM_ap_refl.symm)).symm
  -- 3. `apf_rb` evaluates strictly to `recL3`
  have hM_tr : transReflMotive ∈ I.ofType cIdB 1 (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨_, hA_idB, _, hfBase_idB, _, hv1_idB,
      (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ recB3_tp))),
      (Category.assoc _ _ _).trans (congrArg _ (U1.var_tp _)), rfl⟩
  have hapf_rb : recL3 ∈ I.ofTerm recC3 1
      (.idRec 1 fBase (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk) (.bvar 1))
        (.idRec 1 (.ax cBase eBase)
          (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk)
            (.app 1 (.el (.bvar 5)) ((f.subst wk).subst wk) (.bvar 1)))
          (.refl fBase) (.ax cBase eBase) (.ax cLoop eLoop))
        (.bvar 1) rb) :=
    mem_ofTerm_idRec11 I hfBase recB3_tp hM_tr hapf (recL3_tp.trans transReflMotive_refl.symm)
      (recB3_mem I) recB3_tp hrb (I1.refl_tp ..)
      (idRec_refl_eq recB3 recB3_tp transReflMotive recL3 _).symm
  -- 4. Outer `lhs = trans₁ srb apf_rb` evaluates to `transReflL`
  have hM_tr2 : transReflMotive ∈ I.ofType cIdB 1 (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨_, hA_idB, _, hB_idB, _, hv1_idB,
      (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ recB3_tp))),
      (Category.assoc _ _ _).trans (congrArg _ (U1.var_tp _)), rfl⟩
  have hlhs : transReflL ∈ I.ofTerm recC3 1
      (.idRec 1 fBase (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 1))
        (.idRec 1 fBase (.Id (.el (.bvar 4)) (.bvar 1) ((fBase.subst wk).subst wk)) (.refl fBase) (.bvar 1) rb)
        (.bvar 1)
        (.idRec 1 fBase (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk) (.bvar 1))
          (.idRec 1 (.ax cBase eBase)
            (.Id (.el (.bvar 4)) ((fBase.subst wk).subst wk)
              (.app 1 (.el (.bvar 5)) ((f.subst wk).subst wk) (.bvar 1)))
            (.refl fBase) (.ax cBase eBase) (.ax cLoop eLoop))
          (.bvar 1) rb)) :=
    mem_ofTerm_idRec11 I hfBase recB3_tp hM_tr2 hsrb ((I1.refl_tp ..).trans transReflMotive_refl.symm)
      (recB3_mem I) recB3_tp hapf_rb recL3_tp (by unfold transReflL; rfl)
  -- 5. Assemble `Id (Id A b b) lhs l`
  have hIdBB : I1.Id recB3 recB3 recB3_tp recB3_tp ∈
      I.ofType recC3 1 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨recA3, recA3_mem I, recB3, recB3_mem I, recB3, recB3_mem I,
      recB3_tp, recB3_tp, rfl⟩
  exact I.mem_ofType_Id.2 ⟨_, hIdBB, _, hlhs, _, recL3_mem I, transReflL_tp, recL3_tp, rfl⟩

end CircleRecContext

/-! ## 5. `S1.ind₁` and `S1.ind₁_base` -/

section CircleIndContext

abbrev indΓ0 : Ctx.{4} := 𝟭_ Ctx.{4}
def indT0 : indΓ0 ⟶ U2.Ty := P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ0))))
abbrev indΓ1 : Ctx.{4} := U2.ext indT0
def indP1_tm : U1.ext (s1Ty (Γ := indΓ1)) ⟶ U2.Tm :=
  P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ1)))) (U2.var indT0) (by
    change U2.var indT0 ≫ U2.tp = _
    rw [U2.var_tp]
    exact (P12.Pi_comp (U2.disp indT0) s1Ty (comp_s1Ty _) _).symm.trans
      (by rw [(S.homSucc 1 _).comp_wkU]))
lemma indP1_tm_tp : indP1_tm ≫ U2.tp = (S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ1))) :=
  P12.unLam_tp ..
def indP1 : U1.ext (s1Ty (Γ := indΓ1)) ⟶ U1.Ty := S.el (i := 1) (by decide) indP1_tm indP1_tm_tp
def indPb1 : indΓ1 ⟶ U1.Ty := s1SecBase (Γ := indΓ1) ≫ indP1
abbrev indΓ2 : Ctx.{4} := U1.ext indPb1
def indP2 : U1.ext (s1Ty (Γ := indΓ2)) ⟶ U1.Ty :=
  U1.substWk (U1.disp indPb1) s1Ty s1Ty (comp_s1Ty _) ≫ indP1
def indPb2 : indΓ2 ⟶ U1.Ty := s1SecBase (Γ := indΓ2) ≫ indP2

lemma indPb2_eq : indPb2 = U1.disp indPb1 ≫ indPb1 := by
  change (s1SecBase ≫ U1.substWk (U1.disp indPb1) s1Ty s1Ty (comp_s1Ty _) ≫ indP1) =
    U1.disp indPb1 ≫ s1SecBase ≫ indP1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  dsimp only [s1SecBase]
  apply (U1.disp_pullback (s1Ty (Γ := indΓ1))).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, Category.assoc, sec_var, comp_s1Base]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp,
      Category.assoc, sec_disp, Category.comp_id]
def indB2 : indΓ2 ⟶ U1.Tm := U1.var indPb1
lemma indB2_tp : indB2 ≫ U1.tp = indPb2 := (U1.var_tp indPb1).trans indPb2_eq.symm

lemma indB2_tp_refl :
    indB2 ≫ U1.tp = I1.reflInst (s1Base (Γ := indΓ2)) s1Base_tp ≫
      U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP2 :=
  indB2_tp.trans (by rw [← Category.assoc, U1.substCons_disp]; rfl)

def indTr2 : indΓ2 ⟶ U1.Tm :=
  E11.idRec (s1Base (Γ := indΓ2)) s1Base_tp (I1.weakenId s1Base s1Base_tp) rfl
    (U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP2) indB2 indB2_tp_refl
    s1Base s1Base_tp s1Loop s1Loop_tp
set_option backward.isDefEq.respectTransparency false in
lemma indTr2_tp : indTr2 ≫ U1.tp = indPb2 := by
  dsimp only [indTr2]; rw [E11.idRec_tp, ← Category.assoc, U1.substCons_disp]; rfl

def indL2 : indΓ2 ⟶ U1.Ty := I1.Id indTr2 indB2 indTr2_tp indB2_tp
abbrev indΓ3 : Ctx.{4} := U1.ext indL2
def indP3 : U1.ext (s1Ty (Γ := indΓ3)) ⟶ U1.Ty :=
  U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _) ≫ indP2
def indPb3 : indΓ3 ⟶ U1.Ty := s1SecBase (Γ := indΓ3) ≫ indP3
lemma indPb3_eq : indPb3 = U1.disp indL2 ≫ indPb2 := by
  dsimp only [indPb3, indP3, indPb2, s1SecBase]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply (U1.disp_pullback (s1Ty (Γ := indΓ2))).hom_ext
  · rw [Category.assoc, substWk_var, sec_var, Category.assoc, sec_var, comp_s1Base]
  · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp,
      Category.assoc, sec_disp, Category.comp_id]
def indB3 : indΓ3 ⟶ U1.Tm := U1.disp indL2 ≫ indB2
lemma indB3_tp : indB3 ≫ U1.tp = indPb3 := by
  dsimp only [indB3]; rw [Category.assoc, indB2_tp, ← indPb3_eq]

lemma indB3_tp_refl :
    indB3 ≫ U1.tp = I1.reflInst (s1Base (Γ := indΓ3)) s1Base_tp ≫
      U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP3 :=
  indB3_tp.trans (by rw [← Category.assoc, U1.substCons_disp]; rfl)

def indJ3 : I1.motiveCtx (s1Base (Γ := indΓ3)) s1Base_tp ⟶ U1.Tm :=
  E11.jElim s1Base s1Base_tp (U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP3) indB3 indB3_tp_refl
def indTr3 : indΓ3 ⟶ U1.Tm :=
  I1.motiveInst s1Base s1Base_tp s1Base s1Base_tp s1Loop s1Loop_tp ≫ indJ3
lemma indTr3_tp : indTr3 ≫ U1.tp = indPb3 := by
  dsimp only [indTr3, indJ3]; rw [Category.assoc, E11.jElim_tp, ← Category.assoc, U1.substCons_disp]; rfl
lemma indTr3_eq : indTr3 = U1.disp indL2 ≫ indTr2 := by
  have hσI : U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _) ≫
      I1.weakenId (s1Base (Γ := indΓ2)) s1Base_tp =
      I1.weakenId (U1.disp indL2 ≫ s1Base) (by rw [Category.assoc, s1Base_tp, comp_s1Ty]) := by
    dsimp only [PolymorphicIdIntro.weakenId]
    rw [← I1.Id_comp]
    have haux : ∀ {A₁ A₂ : U1.ext (s1Ty (Γ := indΓ3)) ⟶ U1.Ty} (hA : A₁ = A₂)
        {u₁ u₂ v₁ v₂ : U1.ext (s1Ty (Γ := indΓ3)) ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
        (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
        I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact haux (by rw [← Category.assoc, substWk_disp, Category.assoc, comp_s1Ty])
      (by rw [← Category.assoc, substWk_disp, Category.assoc])
      (substWk_var ..) _ _ _ _
  have h := E11.idRec_comp (U1.disp indL2) (s1Base (Γ := indΓ2)) s1Base_tp
    (I1.weakenId s1Base s1Base_tp) rfl (U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP2)
    indB2 indB2_tp_refl
    s1Base s1Base_tp s1Loop s1Loop_tp
    s1Ty (comp_s1Ty _) (I1.weakenId (U1.disp indL2 ≫ s1Base) (by rw [Category.assoc, s1Base_tp, comp_s1Ty])) hσI
  have haux : ∀ {a₁ a₂ b₁ b₂ p₁ p₂ : indΓ3 ⟶ U1.Tm}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hp : p₁ = p₂)
      (ha₁ : a₁ ≫ U1.tp = s1Ty) (hb₁ : b₁ ≫ U1.tp = s1Ty)
      (hp₁ : p₁ ≫ U1.tp = I1.Id a₁ b₁ ha₁ hb₁)
      (ha₂ : a₂ ≫ U1.tp = s1Ty) (hb₂ : b₂ ≫ U1.tp = s1Ty)
      (hp₂ : p₂ ≫ U1.tp = I1.Id a₂ b₂ ha₂ hb₂)
      (M₁ : U1.ext (I1.weakenId a₁ ha₁) ⟶ U1.Ty) (M₂ : U1.ext (I1.weakenId a₂ ha₂) ⟶ U1.Ty)
      (hM : HEq M₁ M₂)
      (r₁ : indΓ3 ⟶ U1.Tm) (r₂ : indΓ3 ⟶ U1.Tm) (hr : r₁ = r₂)
      (hr₁ : r₁ ≫ U1.tp = I1.reflInst a₁ ha₁ ≫ M₁) (hr₂ : r₂ ≫ U1.tp = I1.reflInst a₂ ha₂ ≫ M₂),
      E11.idRec a₁ ha₁ (I1.weakenId a₁ ha₁) rfl M₁ r₁ hr₁ b₁ hb₁ p₁ hp₁ =
        E11.idRec a₂ ha₂ (I1.weakenId a₂ ha₂) rfl M₂ r₂ hr₂ b₂ hb₂ p₂ hp₂ := by
    rintro a _ b _ p _ rfl rfl rfl _ _ _ _ _ _ M _ rfl r _ rfl _ _; rfl
  change E11.idRec (s1Base (Γ := indΓ3)) s1Base_tp (I1.weakenId s1Base s1Base_tp) rfl
      (U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP3) indB3 indB3_tp_refl
      s1Base s1Base_tp s1Loop s1Loop_tp = U1.disp indL2 ≫ indTr2
  refine (haux (comp_s1Base (U1.disp indL2)).symm (comp_s1Base (U1.disp indL2)).symm
    (comp_s1Loop (U1.disp indL2)).symm _ _ _ _ _ _ _ _ ?_ _ _ rfl _ _).trans h
  have hcb : U1.disp indL2 ≫ s1Base (Γ := indΓ2) = s1Base (Γ := indΓ3) := comp_s1Base _
  have hms : U1.substWk (U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _))
      (I1.weakenId s1Base s1Base_tp) _ hσI ≫
      U1.disp (I1.weakenId s1Base s1Base_tp) =
      U1.disp (I1.weakenId (U1.disp indL2 ≫ s1Base) _) ≫
        U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _) :=
    U1.substWk_disp ..
  have hms_eq : HEq (U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP3)
      (U1.substWk (U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _))
        (I1.weakenId s1Base s1Base_tp) _ hσI ≫
        U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP2) := by
    have hrhs : U1.substWk (U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _))
        (I1.weakenId s1Base s1Base_tp) _ hσI ≫
        U1.disp (I1.weakenId s1Base s1Base_tp) ≫ indP2 =
        U1.disp (I1.weakenId (U1.disp indL2 ≫ s1Base) _) ≫
          U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _) ≫ indP2 :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ indP2) hms).trans (Category.assoc _ _ _))
    have hheq : ∀ {a₁ a₂ : indΓ3 ⟶ U1.Tm} (ha : a₁ = a₂)
        (h1 : a₁ ≫ U1.tp = s1Ty) (h2 : a₂ ≫ U1.tp = s1Ty),
        HEq (U1.disp (I1.weakenId a₁ h1) ≫ U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _) ≫ indP2)
          (U1.disp (I1.weakenId a₂ h2) ≫ U1.substWk (U1.disp indL2) s1Ty s1Ty (comp_s1Ty _) ≫ indP2) := by
      rintro _ _ rfl _ _; exact HEq.rfl
    exact (hheq hcb.symm _ _).trans (heq_of_eq hrhs.symm)
  exact hms_eq

def indL3 : indΓ3 ⟶ U1.Tm := U1.var indL2
lemma indL3_tp : indL3 ≫ U1.tp = I1.Id indTr3 indB3 indTr3_tp indB3_tp := by
  dsimp only [indL3]
  rw [U1.var_tp]
  dsimp only [indL2]
  rw [← I1.Id_comp]
  have haux : ∀ {A₁ A₂ : indΓ3 ⟶ U1.Ty} (hA : A₁ = A₂)
      {u₁ u₂ v₁ v₂ : indΓ3 ⟶ U1.Tm} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (hu₁ : u₁ ≫ U1.tp = A₁) (hv₁ : v₁ ≫ U1.tp = A₁)
      (hu₂ : u₂ ≫ U1.tp = A₂) (hv₂ : v₂ ≫ U1.tp = A₂),
      I1.Id u₁ v₁ hu₁ hv₁ = I1.Id u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact haux indPb3_eq.symm indTr3_eq.symm rfl _ _ indTr3_tp indB3_tp

set_option backward.isDefEq.respectTransparency false in
def indData3 : CircleIndData indP3 indB3 indB3_tp :=
  circleIndDataOfLoop indP3 indB3 indB3_tp indJ3 (E11.jElim_tp ..) (E11.reflSubst_jElim ..)
    indTr3 rfl indTr3_tp indL3 indL3_tp

set_option backward.isDefEq.respectTransparency false in
def indSection3 : U1.ext (s1Ty (Γ := indΓ3)) ⟶ U1.Tm := circleIndSection indData3
set_option backward.isDefEq.respectTransparency false in
lemma indSection3_tp : indSection3 ≫ U1.tp = indP3 := circleIndSection_tp indData3

def s1Ind₁BodyTy : indΓ3 ⟶ U1.Ty := P11.Pi indP3
def s1Ind₁BodyTm : indΓ3 ⟶ U1.Tm := P11.lam indP3 indSection3 indSection3_tp
lemma s1Ind₁BodyTm_tp : s1Ind₁BodyTm ≫ U1.tp = s1Ind₁BodyTy := P11.lam_tp ..

def indCloseTm (T3 : indΓ3 ⟶ U1.Ty) (w3 : indΓ3 ⟶ U1.Tm) (hw3 : w3 ≫ U1.tp = T3) :
    indΓ0 ⟶ U2.Tm :=
  let w2 : indΓ2 ⟶ U1.Tm := P11.lam T3 w3 hw3
  let w1 : indΓ1 ⟶ U1.Tm := P11.lam (P11.Pi T3) w2 (P11.lam_tp ..)
  P21.lam (P11.Pi (P11.Pi T3)) w1 (P11.lam_tp ..)

def indCloseTy (T3 : indΓ3 ⟶ U1.Ty) : indΓ0 ⟶ U2.Ty :=
  P21.Pi (P11.Pi (P11.Pi T3))

lemma indCloseTm_tp (T3 : indΓ3 ⟶ U1.Ty) (w3 : indΓ3 ⟶ U1.Tm) (hw3 : w3 ≫ U1.tp = T3) :
    indCloseTm T3 w3 hw3 ≫ U2.tp = indCloseTy T3 :=
  P21.lam_tp ..

def s1Ind₁Type : indΓ0 ⟶ U2.Ty := indCloseTy s1Ind₁BodyTy
def s1Ind₁Witness : indΓ0 ⟶ U2.Tm := indCloseTm s1Ind₁BodyTy s1Ind₁BodyTm s1Ind₁BodyTm_tp
lemma s1Ind₁Witness_tp : s1Ind₁Witness ≫ U2.tp = s1Ind₁Type := indCloseTm_tp ..

set_option backward.isDefEq.respectTransparency false in
private lemma s1SecBase_comp_indSection3 : s1SecBase (Γ := indΓ3) ≫ indSection3 = indB3 :=
  sec_base_comp_circleIndSection indData3

lemma s1Ind₁AppBase_eq :
    P11.app indP3 s1Ind₁BodyTm s1Ind₁BodyTm_tp (s1Base (Γ := indΓ3)) s1Base_tp = indB3 := by
  dsimp only [PolymorphicPi.app, s1Ind₁BodyTm]
  rw [P11.unLam_lam]
  exact s1SecBase_comp_indSection3

def s1Ind₁BaseBodyTy : indΓ3 ⟶ U1.Ty := I1.Id indB3 indB3 indB3_tp indB3_tp
def s1Ind₁BaseBodyTm : indΓ3 ⟶ U1.Tm := I1.refl indB3 indB3_tp
lemma s1Ind₁BaseBodyTm_tp : s1Ind₁BaseBodyTm ≫ U1.tp = s1Ind₁BaseBodyTy := I1.refl_tp indB3 indB3_tp

def s1Ind₁BaseType : indΓ0 ⟶ U2.Ty := indCloseTy s1Ind₁BaseBodyTy
def s1Ind₁BaseWitness : indΓ0 ⟶ U2.Tm := indCloseTm s1Ind₁BaseBodyTy s1Ind₁BaseBodyTm s1Ind₁BaseBodyTm_tp
lemma s1Ind₁BaseWitness_tp : s1Ind₁BaseWitness ≫ U2.tp = s1Ind₁BaseType := indCloseTm_tp ..

/-! ### `ofType` membership for `S1.ind₁` and `S1.ind₁_base` -/

abbrev indC0 : S.CObj := S.nilCObj
abbrev indC1 : S.CObj := indC0.snoc h2lt indT0
abbrev indC2 : S.CObj := indC1.snoc h1lt indPb1
abbrev indC3 : S.CObj := indC2.snoc h1lt indL2

def indCloseExpr {χ : Type*} (cS1 cBase cLoop : χ)
    (eS1 eBase eLoop eT3 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let eP_base1 : SynthLean.Expr χ := .el (.app 1 (.univ 1) (.bvar 0) (.ax cBase eBase))
  let eP_base2 : SynthLean.Expr χ := .el (.app 1 (.univ 1) (.bvar 1) (.ax cBase eBase))
  let eTr2 : SynthLean.Expr χ :=
    .idRec 1 (.ax cBase eBase) (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 1))) (.bvar 0)
      (.ax cBase eBase) (.ax cLoop eLoop)
  .pi 2 1 (.pi 1 2 (.el (.ax cS1 eS1)) (.univ 1))
    (.pi 1 1 eP_base1 (.pi 1 1 (.Id eP_base2 eTr2 (.bvar 0)) eT3))

def s1Ind₁BodyExpr {χ : Type*} (cS1 : χ) (eS1 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 1 1 (.el (.ax cS1 eS1)) (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 0)))

def s1Ind₁Expr {χ : Type*} (cS1 cBase cLoop : χ)
    (eS1 eBase eLoop : SynthLean.Expr χ) : SynthLean.Expr χ :=
  indCloseExpr cS1 cBase cLoop eS1 eBase eLoop (s1Ind₁BodyExpr cS1 eS1)

def indApp3Expr {χ : Type*} (cBase cLoop cInd : χ)
    (eBase eLoop eInd eT3 : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let upWk := SynthLean.Expr.up wk
  let eP_base1 : SynthLean.Expr χ := .el (.app 1 (.univ 1) (.bvar 0) (.ax cBase eBase))
  let eP_base2 : SynthLean.Expr χ := .el (.app 1 (.univ 1) (.bvar 1) (.ax cBase eBase))
  let eTr2 : SynthLean.Expr χ :=
    .idRec 1 (.ax cBase eBase) (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 1))) (.bvar 0)
      (.ax cBase eBase) (.ax cLoop eLoop)
  let eT2 : SynthLean.Expr χ := .pi 1 1 (.Id eP_base2 eTr2 (.bvar 0)) eT3
  let eT1 : SynthLean.Expr χ := .pi 1 1 eP_base1 eT2
  let a1 : SynthLean.Expr χ := .app 2 (eT1.subst upWk) (.ax cInd eInd) (.bvar 0)
  let a2 : SynthLean.Expr χ := .app 1 (eT2.subst upWk) (a1.subst wk) (.bvar 0)
  .app 1 (eT3.subst upWk) (a2.subst wk) (.bvar 0)

def s1Ind₁BaseBodyExpr {χ : Type*} (cS1 cBase cLoop cInd : χ)
    (eS1 eBase eLoop eInd : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let f := indApp3Expr cBase cLoop cInd eBase eLoop eInd (s1Ind₁BodyExpr cS1 eS1)
  .Id (.el (.app 1 (.univ 1) (.bvar 2) (.ax cBase eBase)))
    (.app 1 (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 0))) f (.ax cBase eBase))
    (.bvar 1)

def s1Ind₁BaseExpr {χ : Type*} (cS1 cBase cLoop cInd : χ)
    (eS1 eBase eLoop eInd : SynthLean.Expr χ) : SynthLean.Expr χ :=
  indCloseExpr cS1 cBase cLoop eS1 eBase eLoop
    (s1Ind₁BaseBodyExpr cS1 cBase cLoop cInd eS1 eBase eLoop eInd)

private lemma indElAppBase_mem {χ : Type*} (I : Interpretation χ S)
    {cBase : χ} (hBase : I.ax cBase 1 = some s1BaseWitness) {eBase : SynthLean.Expr χ}
    {c : S.CObj} {Ptm : c.1 ⟶ U2.Tm} {k : Nat}
    (hPtm_tp : Ptm ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1)))))
    (hPtm : Ptm ∈ I.ofTerm c 2 (.bvar k)) :
    s1SecBase (Γ := c.1) ≫ S.el (i := 1) (by decide)
        (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1)))) Ptm hPtm_tp)
        (P12.unLam_tp ..) ∈
      I.ofType c 1 (.el (.app 1 (.univ 1) (.bvar k) (.ax cBase eBase))) := by
  refine I.mem_ofType_el.2 ⟨by decide,
    P12.app ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1)))) Ptm hPtm_tp
      (s1Base (Γ := c.1)) s1Base_tp,
    I.mem_ofTerm_app.2 ⟨by decide, Ptm, hPtm, s1Base, s1Base_mem_ofTerm' I hBase,
      s1Ty, s1Base_tp, (S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1))),
      I.mem_ofType_univ.2 ⟨rfl, rfl⟩, hPtm_tp, rfl⟩,
    (P12.app_tp ..).trans ((S.homSucc 1 (by decide)).comp_wkU _),
    ?_⟩
  dsimp only [PolymorphicPi.app, s1SecBase]
  exact S.comp_el (i := 1) (by decide) (U1.sec s1Ty s1Base s1Base_tp) _ _

private lemma indElAppVar_mem {χ : Type*} (I : Interpretation χ S)
    {c : S.CObj} {Ptm : c.1 ⟶ U2.Tm} {k : Nat}
    (hPtm_tp : Ptm ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1)))))
    (hPtm : Ptm ∈ I.ofTerm c 2 (.bvar k)) :
    S.el (i := 1) (by decide)
        (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1)))) Ptm hPtm_tp)
        (P12.unLam_tp ..) ∈
      I.ofType (c.snoc h1lt (s1Ty (Γ := c.1))) 1
        (.el (.app 1 (.univ 1) (.bvar (k + 1)) (.bvar 0))) := by
  refine I.mem_ofType_el.2 ⟨by decide, P12.unLam _ Ptm hPtm_tp, ?_, P12.unLam_tp .., rfl⟩
  refine I.mem_ofTerm_app.2 ⟨h1lt, U1.disp s1Ty ≫ Ptm, bvar_succ_mem I _ _ _ hPtm,
    U1.var s1Ty, bvar_zero_mem I _ _, U1.disp s1Ty ≫ s1Ty, U1.var_tp s1Ty,
    (S.homSucc 1 (by decide)).wkU (U1.ext (U1.disp s1Ty ≫ s1Ty)),
    I.mem_ofType_univ.2 ⟨rfl, rfl⟩,
    by
      change (U1.disp s1Ty ≫ Ptm) ≫ U2.tp = _
      rw [Category.assoc, hPtm_tp]
      exact (P12.Pi_comp (U1.disp s1Ty) s1Ty rfl _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU]; rfl),
    ?_⟩
  have h := app_disp_var_eq_unLam P12 ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := c.1)))) Ptm hPtm_tp
  have haux : ∀ {B₁ B₂ : U1.ext (U1.disp s1Ty ≫ s1Ty) ⟶ U2.Ty} (hB : B₁ = B₂)
      (h1 : (U1.disp s1Ty ≫ Ptm) ≫ U2.tp = P12.Pi B₁)
      (h2 : (U1.disp s1Ty ≫ Ptm) ≫ U2.tp = P12.Pi B₂),
      P12.app B₁ (U1.disp s1Ty ≫ Ptm) h1 (U1.var s1Ty) (U1.var_tp s1Ty) =
        P12.app B₂ (U1.disp s1Ty ≫ Ptm) h2 (U1.var s1Ty) (U1.var_tp s1Ty) := by
    rintro _ _ rfl _ _; rfl
  exact h.symm.trans (haux ((S.homSucc 1 (by decide)).comp_wkU _) _ _)

private lemma indP_subst_eq {Γ Δ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (Ptm : Γ ⟶ U2.Tm)
    (hPtm : Ptm ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := Γ)))))
    (hσPtm : (σ ≫ Ptm) ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := Δ))))) :
    U1.substWk σ s1Ty s1Ty (comp_s1Ty σ) ≫
      S.el (i := 1) (by decide) (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := Γ)))) Ptm hPtm)
        (P12.unLam_tp ..) =
    S.el (i := 1) (by decide) (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := Δ)))) (σ ≫ Ptm) hσPtm)
      (P12.unLam_tp ..) := by
  refine (S.comp_el (i := 1) (by decide) (U1.substWk σ s1Ty s1Ty (comp_s1Ty σ)) _ _).trans ?_
  have haux : ∀ {u v : U1.ext (s1Ty (Γ := Δ)) ⟶ U2.Tm} (huv : u = v)
      (hu : u ≫ U2.tp = (S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := Δ))))
      (hv : v ≫ U2.tp = (S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := Δ)))),
      S.el (i := 1) (by decide) u hu = S.el (i := 1) (by decide) v hv := by
    rintro _ _ rfl _ _; rfl
  refine haux ?_ _ _
  have h := (P12.unLam_comp σ (comp_s1Ty σ) Ptm hPtm).symm
  convert h using 2
  exact (S.homSucc 1 (by decide)).comp_wkU _

private lemma indTr2_mem {χ : Type*} (I : Interpretation χ S)
    {cBase cLoop : χ}
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hLoop : I.ax cLoop 1 = some s1LoopWitness)
    {eBase eLoop : SynthLean.Expr χ}
    (hP2_mem : indP2 ∈ I.ofType (indC2.snoc h1lt (s1Ty (Γ := indΓ2))) 1
      (.el (.app 1 (.univ 1) (.bvar 2) (.bvar 0)))) :
    indTr2 ∈ I.ofTerm indC2 1
      (.idRec 1 (.ax cBase eBase) (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 1))) (.bvar 0)
        (.ax cBase eBase) (.ax cLoop eLoop)) := by
  have hM2_mem := mem_ofType_wk_eq I h1lt h1lt (I1.weakenId (s1Base (Γ := indΓ2)) s1Base_tp)
    hP2_mem (e' := .el (.app 1 (.univ 1) (.bvar 3) (.bvar 1))) rfl
  have hB2_mem : indB2 ∈ I.ofTerm indC2 1 (.bvar 0) := bvar_zero_mem I _ _
  exact mem_ofTerm_idRec11 I (s1Base_mem_ofTerm' I hBase) s1Base_tp hM2_mem
    hB2_mem indB2_tp_refl (s1Base_mem_ofTerm' I hBase) s1Base_tp
    (s1Loop_mem_ofTerm' I hLoop) s1Loop_tp (by unfold indTr2; rfl)

lemma indCloseTy_mem {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase cLoop : χ}
    (hS1 : I.ax cS1 2 = some s1Witness)
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hLoop : I.ax cLoop 1 = some s1LoopWitness)
    {eS1 eBase eLoop eT3 : SynthLean.Expr χ}
    {T3 : indΓ3 ⟶ U1.Ty} (hT3 : T3 ∈ I.ofType indC3 1 eT3) :
    indCloseTy T3 ∈ I.ofType S.nilCObj 2 (indCloseExpr cS1 cBase cLoop eS1 eBase eLoop eT3) := by
  have hT0 : indT0 ∈ I.ofType indC0 2 (.pi 1 2 (.el (.ax cS1 eS1)) (.univ 1)) :=
    I.mem_ofType_pi.2 ⟨rfl, s1Ty, s1Ty_mem_ofType' I hS1, _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, rfl⟩
  have hPtm1_tp : U2.var indT0 ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ1)))) := by
    rw [U2.var_tp]
    exact (P12.Pi_comp (U2.disp indT0) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hPtm2_tp : (U1.disp indPb1 ≫ U2.var indT0) ≫ U2.tp =
      P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ2)))) := by
    rw [Category.assoc, hPtm1_tp]
    exact (P12.Pi_comp (U1.disp indPb1) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hPb1 : indPb1 ∈ I.ofType indC1 1 (.el (.app 1 (.univ 1) (.bvar 0) (.ax cBase eBase))) :=
    indElAppBase_mem I hBase hPtm1_tp (bvar_zero_mem I _ _)
  have hP2_eq : indP2 = S.el (i := 1) (by decide)
      (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ2))))
        (U1.disp indPb1 ≫ U2.var indT0) hPtm2_tp) (P12.unLam_tp ..) :=
    indP_subst_eq (U1.disp indPb1) (U2.var indT0) hPtm1_tp hPtm2_tp
  have hPb2 : indPb2 ∈ I.ofType indC2 1 (.el (.app 1 (.univ 1) (.bvar 1) (.ax cBase eBase))) := by
    dsimp only [indPb2]; rw [hP2_eq]
    exact indElAppBase_mem I hBase hPtm2_tp (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _))
  have hP2_mem : indP2 ∈ I.ofType (indC2.snoc h1lt (s1Ty (Γ := indΓ2))) 1
      (.el (.app 1 (.univ 1) (.bvar 2) (.bvar 0))) := by
    rw [hP2_eq]
    exact indElAppVar_mem I hPtm2_tp (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _))
  have hB2_mem : indB2 ∈ I.ofTerm indC2 1 (.bvar 0) := bvar_zero_mem I _ _
  have hTr2 := indTr2_mem I hBase hLoop (eBase := eBase) (eLoop := eLoop) hP2_mem
  have hL2 : indL2 ∈ I.ofType indC2 1
      (.Id (.el (.app 1 (.univ 1) (.bvar 1) (.ax cBase eBase)))
        (.idRec 1 (.ax cBase eBase) (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 1))) (.bvar 0)
          (.ax cBase eBase) (.ax cLoop eLoop))
        (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨indPb2, hPb2, indTr2, hTr2, indB2, hB2_mem, indTr2_tp, indB2_tp, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, indT0, hT0, _,
    I.mem_ofType_pi.2 ⟨rfl, indPb1, hPb1, _,
      I.mem_ofType_pi.2 ⟨rfl, indL2, hL2, _, hT3, rfl⟩, rfl⟩, rfl⟩

lemma s1Ind₁BodyTy_mem {χ : Type*} (I : Interpretation χ S)
    {cS1 : χ} (hS1 : I.ax cS1 2 = some s1Witness) {eS1 : SynthLean.Expr χ} :
    s1Ind₁BodyTy ∈ I.ofType indC3 1 (s1Ind₁BodyExpr cS1 eS1) := by
  have hPtm1_tp : U2.var indT0 ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ1)))) := by
    rw [U2.var_tp]
    exact (P12.Pi_comp (U2.disp indT0) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hPtm2_tp : (U1.disp indPb1 ≫ U2.var indT0) ≫ U2.tp =
      P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ2)))) := by
    rw [Category.assoc, hPtm1_tp]
    exact (P12.Pi_comp (U1.disp indPb1) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hPtm3_tp : (U1.disp indL2 ≫ U1.disp indPb1 ≫ U2.var indT0) ≫ U2.tp =
      P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ3)))) := by
    rw [Category.assoc, hPtm2_tp]
    exact (P12.Pi_comp (U1.disp indL2) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hP2_eq : indP2 = S.el (i := 1) (by decide)
      (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ2))))
        (U1.disp indPb1 ≫ U2.var indT0) hPtm2_tp) (P12.unLam_tp ..) :=
    indP_subst_eq (U1.disp indPb1) (U2.var indT0) hPtm1_tp hPtm2_tp
  have hP3_eq : indP3 = S.el (i := 1) (by decide)
      (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ3))))
        (U1.disp indL2 ≫ U1.disp indPb1 ≫ U2.var indT0) hPtm3_tp) (P12.unLam_tp ..) := by
    dsimp only [indP3]
    rw [hP2_eq]
    exact indP_subst_eq (U1.disp indL2) _ hPtm2_tp hPtm3_tp
  have hP3_mem : indP3 ∈ I.ofType (indC3.snoc h1lt (s1Ty (Γ := indΓ3))) 1
      (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 0))) := by
    rw [hP3_eq]
    exact indElAppVar_mem I hPtm3_tp
      (bvar_succ_mem I _ _ _ (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _)))
  exact I.mem_ofType_pi.2 ⟨rfl, s1Ty, s1Ty_mem_ofType' I hS1, indP3, hP3_mem, rfl⟩

lemma s1Ind₁Type_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase cLoop : χ}
    (hS1 : I.ax cS1 2 = some s1Witness)
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hLoop : I.ax cLoop 1 = some s1LoopWitness)
    {eS1 eBase eLoop : SynthLean.Expr χ} :
    s1Ind₁Type ∈ I.ofType S.nilCObj 2 (s1Ind₁Expr cS1 cBase cLoop eS1 eBase eLoop) :=
  indCloseTy_mem I hS1 hBase hLoop (s1Ind₁BodyTy_mem I hS1)

lemma s1Ind₁BaseType_mem_ofType {χ : Type*} (I : Interpretation χ S)
    {cS1 cBase cLoop cInd : χ}
    (hS1 : I.ax cS1 2 = some s1Witness)
    (hBase : I.ax cBase 1 = some s1BaseWitness)
    (hLoop : I.ax cLoop 1 = some s1LoopWitness)
    (hInd : I.ax cInd 2 = some s1Ind₁Witness)
    {eS1 eBase eLoop eInd : SynthLean.Expr χ} :
    s1Ind₁BaseType ∈ I.ofType S.nilCObj 2
      (s1Ind₁BaseExpr cS1 cBase cLoop cInd eS1 eBase eLoop eInd) := by
  apply indCloseTy_mem I hS1 hBase hLoop
  -- Evaluate `indApp3Expr` to `s1Ind₁BodyTm` in `indC3`
  let eP_base1 : SynthLean.Expr χ := .el (.app 1 (.univ 1) (.bvar 0) (.ax cBase eBase))
  let eP_base2 : SynthLean.Expr χ := .el (.app 1 (.univ 1) (.bvar 1) (.ax cBase eBase))
  let eTr2 : SynthLean.Expr χ :=
    .idRec 1 (.ax cBase eBase) (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 1))) (.bvar 0)
      (.ax cBase eBase) (.ax cLoop eLoop)
  let eT3 := s1Ind₁BodyExpr cS1 eS1
  let eT2 : SynthLean.Expr χ := .pi 1 1 (.Id eP_base2 eTr2 (.bvar 0)) eT3
  let eT1 : SynthLean.Expr χ := .pi 1 1 eP_base1 eT2
  have hPtm1_tp : U2.var indT0 ≫ U2.tp = P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ1)))) := by
    rw [U2.var_tp]
    exact (P12.Pi_comp (U2.disp indT0) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hPtm2_tp : (U1.disp indPb1 ≫ U2.var indT0) ≫ U2.tp =
      P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ2)))) := by
    rw [Category.assoc, hPtm1_tp]
    exact (P12.Pi_comp (U1.disp indPb1) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hPtm3_tp : (U1.disp indL2 ≫ U1.disp indPb1 ≫ U2.var indT0) ≫ U2.tp =
      P12.Pi ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ3)))) := by
    rw [Category.assoc, hPtm2_tp]
    exact (P12.Pi_comp (U1.disp indL2) s1Ty (comp_s1Ty _) _).symm.trans (by rw [(S.homSucc 1 _).comp_wkU])
  have hP2_eq : indP2 = S.el (i := 1) (by decide)
      (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ2))))
        (U1.disp indPb1 ≫ U2.var indT0) hPtm2_tp) (P12.unLam_tp ..) :=
    indP_subst_eq (U1.disp indPb1) (U2.var indT0) hPtm1_tp hPtm2_tp
  have hP3_eq : indP3 = S.el (i := 1) (by decide)
      (P12.unLam ((S.homSucc 1 (by decide)).wkU (U1.ext (s1Ty (Γ := indΓ3))))
        (U1.disp indL2 ≫ U1.disp indPb1 ≫ U2.var indT0) hPtm3_tp) (P12.unLam_tp ..) := by
    dsimp only [indP3]; rw [hP2_eq]; exact indP_subst_eq (U1.disp indL2) _ hPtm2_tp hPtm3_tp
  have hPb1 : indPb1 ∈ I.ofType indC1 1 eP_base1 :=
    indElAppBase_mem I hBase hPtm1_tp (bvar_zero_mem I _ _)
  have hPb2 : indPb2 ∈ I.ofType indC2 1 eP_base2 := by
    dsimp only [indPb2]; rw [hP2_eq]
    exact indElAppBase_mem I hBase hPtm2_tp (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _))
  have hPb3 : indPb3 ∈ I.ofType indC3 1 (.el (.app 1 (.univ 1) (.bvar 2) (.ax cBase eBase))) := by
    dsimp only [indPb3]; rw [hP3_eq]
    exact indElAppBase_mem I hBase hPtm3_tp
      (bvar_succ_mem I _ _ _ (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _)))
  have hP2_mem : indP2 ∈ I.ofType (indC2.snoc h1lt (s1Ty (Γ := indΓ2))) 1
      (.el (.app 1 (.univ 1) (.bvar 2) (.bvar 0))) := by
    rw [hP2_eq]; exact indElAppVar_mem I hPtm2_tp (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _))
  have hP3_mem : indP3 ∈ I.ofType (indC3.snoc h1lt (s1Ty (Γ := indΓ3))) 1
      (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 0))) := by
    rw [hP3_eq]
    exact indElAppVar_mem I hPtm3_tp
      (bvar_succ_mem I _ _ _ (bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _)))
  have hB2_mem : indB2 ∈ I.ofTerm indC2 1 (.bvar 0) := bvar_zero_mem I _ _
  have hTr2 : indTr2 ∈ I.ofTerm indC2 1 eTr2 :=
    indTr2_mem I hBase hLoop (eBase := eBase) (eLoop := eLoop) hP2_mem
  have hL2 : indL2 ∈ I.ofType indC2 1 (.Id eP_base2 eTr2 (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨indPb2, hPb2, indTr2, hTr2, indB2, hB2_mem, indTr2_tp, indB2_tp, rfl⟩
  have hT3 : s1Ind₁BodyTy ∈ I.ofType indC3 1 eT3 := s1Ind₁BodyTy_mem I hS1
  have hT2 : P11.Pi s1Ind₁BodyTy ∈ I.ofType indC2 1 eT2 :=
    I.mem_ofType_pi.2 ⟨rfl, indL2, hL2, _, hT3, rfl⟩
  have hT1 : P11.Pi (P11.Pi s1Ind₁BodyTy) ∈ I.ofType indC1 1 eT1 :=
    I.mem_ofType_pi.2 ⟨rfl, indPb1, hPb1, _, hT2, rfl⟩
  have ha1 := mem_ofTerm_app_closed_lam_step I h2lt h1lt indT0 (P11.Pi (P11.Pi s1Ind₁BodyTy))
    (cAx := cInd) (eAx := eInd)
    (w := P11.lam (P11.Pi s1Ind₁BodyTy) (P11.lam s1Ind₁BodyTy s1Ind₁BodyTm s1Ind₁BodyTm_tp) (P11.lam_tp ..))
    (P11.lam_tp ..) hInd hT1
  have ha2 := mem_ofTerm_app_lam_step I h1lt h1lt (Γ := indC1) indPb1 (P11.Pi s1Ind₁BodyTy)
    ha1 hT2 (w := P11.lam s1Ind₁BodyTy s1Ind₁BodyTm s1Ind₁BodyTm_tp) (P11.lam_tp ..) rfl
  have hf : s1Ind₁BodyTm ∈ I.ofTerm indC3 1
      (indApp3Expr cBase cLoop cInd eBase eLoop eInd (s1Ind₁BodyExpr cS1 eS1)) :=
    mem_ofTerm_app_lam_step I h1lt h1lt (Γ := indC2) indL2 s1Ind₁BodyTy ha2 hT3
      (w := s1Ind₁BodyTm) s1Ind₁BodyTm_tp rfl
  have hfBase : indB3 ∈ I.ofTerm indC3 1
      (.app 1 (.el (.app 1 (.univ 1) (.bvar 3) (.bvar 0)))
        (indApp3Expr cBase cLoop cInd eBase eLoop eInd (s1Ind₁BodyExpr cS1 eS1))
        (.ax cBase eBase)) :=
    I.mem_ofTerm_app.2 ⟨by decide, s1Ind₁BodyTm, hf,
      s1Base, s1Base_mem_ofTerm' I hBase, s1Ty, s1Base_tp,
      indP3, hP3_mem, s1Ind₁BodyTm_tp, s1Ind₁AppBase_eq.symm⟩
  exact I.mem_ofType_Id.2 ⟨indPb3, hPb3, indB3, hfBase, indB3,
    bvar_succ_mem I _ _ _ (bvar_zero_mem I _ _), indB3_tp, indB3_tp, rfl⟩

end CircleIndContext

end

end GroupoidModel.SetModel.CircleBridge
