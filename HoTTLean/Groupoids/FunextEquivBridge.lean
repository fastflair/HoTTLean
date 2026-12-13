module

public import HoTTLean.Groupoids.FunextEquivWitness

/-!
# Syntactic-to-Semantic Bridge for Strong Function Extensionality (`HoTT0.funext₀₀`)

Connects the closed Groupoid witness `FunextEquivCtx.funext₀₀Witness` to `Interpretation.ofType`
and `Interpretation.ofTerm`:
1. `funext₀₀Expr χ happlyE` and `funext₀₀T₀_mem_ofType`: for any `happly₄ ∈ I.ofTerm Γ₄ 0 happlyE`,
   `funext₀₀T₀ happly₄ happly₄_tp ∈ I.ofType Γ₀ 1 (funext₀₀Expr χ happlyE)`.
2. `happlyT₀`, `happlyT₀Expr`, `happlyT₀_mem_ofType`, `happly₄OfClosed`, `happly₄OfClosed_mem`:
   extracts `happly₄` from any closed `hSem ∈ I.ofTerm Γ₀ 1 hVal` of type `happlyT₀`.
3. `happlyReflClosedExpr`, `rflUf₃ClosedExpr`, `reflF₃_comp_hpId_of_closed_eq`:
   reduces `reflF₃ ≫ hpId happly₄ happly₄_tp = rfl_uf₃` to a closed `EqTm` check in `[]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open Model.UnstructuredUniverse Interpretation

namespace GroupoidModel

namespace FunextEquivBridge

open FunextCtx FunextEquivCtx

/-! ### Reusable syntactic expressions over `Γ₄` (`A, B, f, g`) -/

def PiBExpr4 (χ : Type*) : SynthLean.Expr χ :=
  .pi 0 0 (.el (.bvar 3)) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))

def IdfgExpr4 (χ : Type*) : SynthLean.Expr χ :=
  .Id (PiBExpr4 χ) (.bvar 1) (.bvar 0)

def HExpr4 (χ : Type*) : SynthLean.Expr χ :=
  .pi 0 0 (.el (.bvar 3))
    (.Id (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
      (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0))
      (.app 0 (.el (.app 0 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)))

def InvTyExpr4 (χ : Type*) : SynthLean.Expr χ :=
  .pi 0 0 (HExpr4 χ) ((IdfgExpr4 χ).subst SynthLean.Expr.wk)

def HapplyTyExpr4 (χ : Type*) : SynthLean.Expr χ :=
  .pi 0 0 (IdfgExpr4 χ) ((HExpr4 χ).subst SynthLean.Expr.wk)

/-- Wrap an expression over `Γ₄` (`A, B, f, g`) in the 4 outer `Π`-binders. -/
def wrapPi4 {χ : Type*} (body : SynthLean.Expr χ) : SynthLean.Expr χ :=
  .pi 1 1 (.univ 0) <|
    .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) <|
      .pi 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) <|
        .pi 0 0 (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) <|
          body

def happlyT₀Expr (χ : Type*) : SynthLean.Expr χ :=
  wrapPi4 (HapplyTyExpr4 χ)

/-- Unfolded normal form of `isEquiv₀₀ happlyE` over `Γ₄`. -/
def isEquivExpr4 {χ : Type*} (happlyE : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let Inv41 := (InvTyExpr4 χ).subst wk
  let Idfg42 := ((IdfgExpr4 χ).subst wk).subst wk
  let H42 := ((HExpr4 χ).subst wk).subst wk
  let hap42 := (happlyE.subst wk).subst wk
  let hap_p := SynthLean.Expr.app 0 ((H42.subst wk).subst wk) (hap42.subst wk) (.bvar 0)
  let inv1_hap_p := SynthLean.Expr.app 0 ((Idfg42.subst wk).subst wk) (.bvar 2) hap_p
  let S1 := SynthLean.Expr.pi 0 0 Idfg42 (.Id (Idfg42.subst wk) inv1_hap_p (.bvar 0))
  let inv2_k := SynthLean.Expr.app 0 ((Idfg42.subst wk).subst wk) (.bvar 1) (.bvar 0)
  let hap_inv2_k := SynthLean.Expr.app 0 ((H42.subst wk).subst wk) (hap42.subst wk) inv2_k
  let S2 := SynthLean.Expr.pi 0 0 H42 (.Id (H42.subst wk) hap_inv2_k (.bvar 0))
  .sigma 0 0 (InvTyExpr4 χ) (.sigma 0 0 Inv41 (.sigma 0 0 S1 (S2.subst wk)))

/-- Unfolded normal form of `HoTT0.funext₀₀.tp` parameterized by `happlyE` over `Γ₄`. -/
def funext₀₀Expr {χ : Type*} (happlyE : SynthLean.Expr χ) : SynthLean.Expr χ :=
  wrapPi4 (isEquivExpr4 happlyE)

/-! ### `ofTerm` / `ofType` membership helpers -/

private lemma mem_ofTerm_bvar_zero {χ : Type*} (I : Interpretation χ uHomSeq)
    {l : Nat} (llen : l < uHomSeq.length + 1) {Γ : uHomSeq.CObj}
    (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp only [UHomSeq.ExtSeq.var, Part.pure_eq_some]
  exact ⟨⟨rfl, trivial⟩, rfl⟩

private lemma mem_ofTerm_bvar_succ {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) {l'len : l' < uHomSeq.length + 1}
    {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l'].Ty) {n : Nat} {t : Γ.1 ⟶ uHomSeq[l].Tm}
    (ht : t ∈ I.ofTerm Γ l (.bvar n) llen) :
    uHomSeq[l'].disp A ≫ t ∈ I.ofTerm (Γ.snoc l'len A) l (.bvar (n + 1)) llen := by
  have hwk := I.mem_ofTerm_wk l'len (X := A) ht
  simpa only [SynthLean.Expr.subst, SynthLean.Expr.wk, SynthLean.Expr.ofRen] using hwk

private lemma comp_vA₁_tp' {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₁.1) :
    (σ ≫ vA₁) ≫ uHomSeq[0 + 1].tp = (uHomSeq.homSucc 0).wkU Δ := by
  change (σ ≫ vA₁) ≫ uHomSeq[1].tp = _
  rw [Category.assoc, vA₁_tp, UHom.comp_wkU]

private lemma comp_A₁' {Δ : Ctx.{4}} (σ : Δ ⟶ Γ₁.1) :
    σ ≫ A₁ = uHomSeq.el (by get_elem_tactic) (σ ≫ vA₁) (comp_vA₁_tp' σ) :=
  uHomSeq.comp_el (by get_elem_tactic) σ vA₁ vA₁_tp

private lemma mem_ofType_el_bvar {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {n : Nat} {σ : Γ.1 ⟶ Γ₁.1}
    (hv : σ ≫ vA₁ ∈ I.ofTerm Γ 1 (.bvar n)) :
    σ ≫ A₁ ∈ I.ofType Γ 0 (.el (.bvar n)) :=
  I.mem_ofType_el.2 ⟨by get_elem_tactic, σ ≫ vA₁, hv, comp_vA₁_tp' σ, comp_A₁' σ⟩

private lemma app_disp_var_eq_unLam' {U V W : Model.UnstructuredUniverse Ctx.{4}}
    (P : PolymorphicPi U V W) {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} (B : U.ext A ⟶ V.Ty)
    (f : Γ ⟶ W.Tm) (hf : f ≫ W.tp = P.Pi B) :
    P.app (U.substWk (U.disp A) A (U.disp A ≫ A) rfl ≫ B)
      (U.disp A ≫ f) (by rw [Category.assoc, hf, ← P.Pi_comp])
      (U.var A) (U.var_tp A) = P.unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [P.unLam_comp, ← Category.assoc]
  have hid : U.sec (U.disp A ≫ A) (U.var A) (U.var_tp A) ≫
      U.substWk (U.disp A) A (U.disp A ≫ A) rfl = 𝟙 (U.ext A) := by
    apply (U.disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, sec_var, Category.id_comp]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, sec_disp, Category.id_comp]
  rw [hid, Category.id_comp]

private lemma CSb_substWk_disp0 {χ : Type*} (I : Interpretation χ uHomSeq)
    {l : Nat} (llen : l < uHomSeq.length + 1) {Γ : uHomSeq.CObj} (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc llen A).snoc llen (uHomSeq[l].disp A ≫ A)) (Γ.snoc llen A)
      (uHomSeq[l].substWk (uHomSeq[l].disp A) A (uHomSeq[l].disp A ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) llen A false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk llen (uHomSeq[l].disp A ≫ A) false) hwk
  have hv0 : uHomSeq[l].var (uHomSeq[l].disp A ≫ A) ∈
      I.ofTerm ((Γ.snoc llen A).snoc llen (uHomSeq[l].disp A ≫ A)) l (.bvar 0) llen :=
    mem_ofTerm_bvar_zero I (Γ := Γ.snoc llen A) llen (uHomSeq[l].disp A ≫ A)
  let hsn := Interpretation.CSb.snoc' hwk2 llen A (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((uHomSeq[l].var_tp (uHomSeq[l].disp A ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  have heq : uHomSeq[l].substCons (uHomSeq[l].disp (uHomSeq[l].disp A ≫ A) ≫ uHomSeq[l].disp A) A
      (uHomSeq[l].var (uHomSeq[l].disp A ≫ A))
      ((uHomSeq[l].var_tp (uHomSeq[l].disp A ≫ A)).trans (Category.assoc _ _ _).symm) =
      uHomSeq[l].substWk (uHomSeq[l].disp A) A (uHomSeq[l].disp A ≫ A) rfl := by
    apply (uHomSeq[l].disp_pullback A).hom_ext
    · rw [substCons_var, substWk_var]
    · rw [substCons_disp, substWk_disp]
  cases heq
  refine ⟨hsn, ?_⟩
  funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)

private lemma unLam_mem_ofTerm_app {χ : Type*} (I : Interpretation χ uHomSeq)
    {l l' : Nat} (llen : l < uHomSeq.length + 1) (l'len : l' < uHomSeq.length + 1)
    {Γ : uHomSeq.CObj} {A : Γ.1 ⟶ uHomSeq[l].Ty} {B : (Γ.snoc llen A).1 ⟶ uHomSeq[l'].Ty}
    {f : Γ.1 ⟶ uHomSeq[max l l'].Tm} {ef eb : SynthLean.Expr χ}
    (hf_tp : f ≫ uHomSeq[max l l'].tp = (uHomSeq.polyPi l l').Pi B)
    (hf : f ∈ I.ofTerm Γ (max l l') ef)
    (hB : B ∈ I.ofType (Γ.snoc llen A) l' eb) :
    (uHomSeq.polyPi l l').unLam B f hf_tp ∈
      I.ofTerm (Γ.snoc llen A) l'
        (.app l (eb.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (ef.subst SynthLean.Expr.wk) (.bvar 0)) := by
  have hfwk := I.mem_ofTerm_wk llen (X := A) hf
  have hv0 := mem_ofTerm_bvar_zero I llen A
  obtain ⟨hsb, hsb_eq⟩ := CSb_substWk_disp0 I llen A
  have hBwk : uHomSeq[l].substWk (uHomSeq[l].disp A) A (uHomSeq[l].disp A ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc llen A).snoc llen (uHomSeq[l].disp A ≫ A)) l'
        (eb.subst (SynthLean.Expr.up SynthLean.Expr.wk)) :=
    (I.mem_ofType_ofTerm_subst l'len hsb hsb_eq).1 hB
  exact I.mem_ofTerm_app.2 ⟨llen, uHomSeq[l].disp A ≫ f, hfwk, uHomSeq[l].var A, hv0,
    uHomSeq[l].disp A ≫ A, uHomSeq[l].var_tp A, _, hBwk,
    (Category.assoc _ _ _).trans
      ((congrArg (uHomSeq[l].disp A ≫ ·) hf_tp).trans
        ((uHomSeq.polyPi l l').Pi_comp (uHomSeq[l].disp A) A rfl B).symm),
    (app_disp_var_eq_unLam' (uHomSeq.polyPi l l') B f hf_tp).symm⟩

private lemma PiB₂_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    PiB₂ ∈ I.ofType Γ₂ 0
      (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) := by
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hv₂ : d₂ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) Bty₁ hv₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := mem_ofType_el_bvar I hv₂
  have hb₂ : b₂ ∈ I.ofTerm Γ₂A 1 (.app 0 (.univ 0) (.bvar 1) (.bvar 0)) := by
    have h := unLam_mem_ofTerm_app I (l := 0) (l' := 1) (by get_elem_tactic) (by get_elem_tactic)
      vB₂_tp hvB₂ (I.mem_ofType_univ.2 ⟨rfl, rfl⟩)
    have he : SynthLean.Expr.app 0
        ((SynthLean.Expr.univ (χ := χ) 0).subst (SynthLean.Expr.up SynthLean.Expr.wk))
        ((SynthLean.Expr.bvar 0).subst SynthLean.Expr.wk) (.bvar 0) =
        .app 0 (.univ 0) (.bvar 1) (.bvar 0) := rfl
    rwa [he] at h
  have hB₂ : B₂ ∈ I.ofType Γ₂A 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, b₂, hb₂, b₂_tp, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, B₂, hB₂, rfl⟩

def wrapPi4Sem (T : Γ₄.1 ⟶ uHomSeq[0].Ty) : Γ₀.1 ⟶ uHomSeq[1].Ty :=
  let T₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T
  let T₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₃
  let T₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0).Pi T₂
  (uHomSeq.polyPi 1 1).Pi T₁

lemma wrapPi4_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {T : Γ₄.1 ⟶ uHomSeq[0].Ty} {e : SynthLean.Expr χ}
    (hT : T ∈ I.ofType Γ₄ 0 e) :
    wrapPi4Sem T ∈ I.ofType Γ₀ 1 (wrapPi4 e) := by
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hU₁A : U₁A ∈ I.ofType Γ₁A 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, U₁A, hU₁A, rfl⟩
  have hPiB₂ := PiB₂_mem_ofType I
  have hPiB₃ : PiB₃ ∈ I.ofType Γ₃ 0
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₂) hPiB₂
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  refine I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, _, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, _, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, _, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, T, hT, rfl⟩

private lemma Idfg₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := by
  have hPiB₂ := PiB₂_mem_ofType I
  have hPiB₃ : PiB₃ ∈ I.ofType Γ₃ 0
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₂) hPiB₂
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hPiB₄ : PiB₄ ∈ I.ofType Γ₄ 0 (PiBExpr4 χ) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₃) hPiB₃
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) =
        (PiBExpr4 χ) := by
      simp only [PiBExpr4, SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk,
        SynthLean.Expr.ofRen, SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  have hf₄ : f₄ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₃ hf₃
  have hg₄ : g₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₃
  exact I.mem_ofType_Id.2 ⟨PiB₄, hPiB₄, f₄, hf₄, g₄, hg₄, f₄_tp, g₄_tp, rfl⟩

private lemma T₄_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    T₄ ∈ I.ofType Γ₄ 0 (InvTyExpr4 χ) := by
  have hH₄ : H₄ ∈ I.ofType Γ₄ 0 (HExpr4 χ) := H₄_mem_ofType I
  have hIdfg₄ : Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := Idfg₄_mem_ofType I
  have hK₅ : K₅ ∈ I.ofType Γ₅ 0 ((IdfgExpr4 χ).subst SynthLean.Expr.wk) := by
    rw [K₅_eq_disp_Idfg₄]
    exact I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := H₄) hIdfg₄
  exact I.mem_ofType_pi.2 ⟨rfl, H₄, hH₄, K₅, hK₅, rfl⟩

private lemma S₁Ty_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {happlyE : SynthLean.Expr χ}
    {happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm}
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (hIdfg₄₂ : Idfg₄₂ ∈ I.ofType Γ₄₂ 0 (((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
    (hH₄₂ : H₄₂ ∈ I.ofType Γ₄₂ 0 (((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
    (hhap₄₂ : σ₄₂ ≫ happly₄ ∈ I.ofTerm Γ₄₂ 0 ((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
    (hinv₁₄₂ : inv₁₄₂ ∈ I.ofTerm Γ₄₂ 0 (.bvar 1)) :
    S₁Ty happly₄ happly₄_tp ∈ I.ofType Γ₄₂ 0
      (let wk := SynthLean.Expr.wk (χ := χ)
       let Idfg₄₂E := ((IdfgExpr4 χ).subst wk).subst wk
       let H₄₂E := ((HExpr4 χ).subst wk).subst wk
       let hap₄₂E := (happlyE.subst wk).subst wk
       .pi 0 0 Idfg₄₂E
         (.Id (Idfg₄₂E.subst wk)
           (.app 0 ((Idfg₄₂E.subst wk).subst wk) (.bvar 2)
             (.app 0 ((H₄₂E.subst wk).subst wk) (hap₄₂E.subst wk) (.bvar 0)))
           (.bvar 0))) := by
  have hIdfg₄₂Id : d₄₂Id ≫ Idfg₄₂ ∈ I.ofType Γ₄₂Id 0 _ :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idfg₄₂) hIdfg₄₂
  have hH₄₂Id : d₄₂Id ≫ H₄₂ ∈ I.ofType Γ₄₂Id 0 _ :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idfg₄₂) hH₄₂
  have hhap₄₂Id : (d₄₂Id ≫ σ₄₂) ≫ happly₄ ∈ I.ofTerm Γ₄₂Id 0 _ :=
    (Category.assoc d₄₂Id σ₄₂ happly₄).symm ▸ I.mem_ofTerm_wk (l' := 0) (by get_elem_tactic) (X := Idfg₄₂) hhap₄₂
  have hp₄₂Id : p₄₂Id ∈ I.ofTerm Γ₄₂Id 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) Idfg₄₂
  have hinv₁₄₂Id : d₄₂Id ≫ inv₁₄₂ ∈ I.ofTerm Γ₄₂Id 0 (.bvar 2) :=
    mem_ofTerm_bvar_succ I (by get_elem_tactic) Idfg₄₂ hinv₁₄₂
  have hH₄₂Id_wk : uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) Idfg₄ (d₄₂Id ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId ∈
      I.ofType (Γ₄₂Id.snoc (by get_elem_tactic) (d₄₂Id ≫ Idfg₄₂)) 0
        (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := d₄₂Id ≫ Idfg₄₂) hH₄₂Id
    have heq : uHomSeq[0].disp (d₄₂Id ≫ Idfg₄₂) ≫ d₄₂Id ≫ H₄₂ =
        uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) Idfg₄ (d₄₂Id ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId := by
      dsimp only [HId, H₄₂]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ H₄) (substWk_disp uHomSeq[0] (d₄₂Id ≫ σ₄₂) Idfg₄ (d₄₂Id ≫ Idfg₄₂)
        (Category.assoc _ _ _)).symm).trans (Category.assoc _ _ _)
    rwa [heq] at h
  have hhap_p : happly_p₄₂ happly₄ happly₄_tp ∈ I.ofTerm Γ₄₂Id 0
      (.app 0 (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by get_elem_tactic, (d₄₂Id ≫ σ₄₂) ≫ happly₄, hhap₄₂Id,
      p₄₂Id, hp₄₂Id, d₄₂Id ≫ Idfg₄₂, uHomSeq[0].var_tp Idfg₄₂,
      uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) Idfg₄ (d₄₂Id ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId, hH₄₂Id_wk,
      (Category.assoc _ _ _).trans
        ((congrArg ((d₄₂Id ≫ σ₄₂) ≫ ·) happly₄_tp).trans
          ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂Id ≫ σ₄₂) Idfg₄ (Category.assoc _ _ _) HId).symm),
      rfl⟩
  have hIdfg₄₂Id_wk : uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅ ∈
      I.ofType (Γ₄₂Id.snoc (by get_elem_tactic) (d₄₂Id ≫ H₄₂)) 0
        (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := d₄₂Id ≫ H₄₂) hIdfg₄₂Id
    have heq : uHomSeq[0].disp (d₄₂Id ≫ H₄₂) ≫ d₄₂Id ≫ Idfg₄₂ =
        uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅ := by
      rw [K₅_eq_disp_Idfg₄]
      dsimp only [Idfg₄₂]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ Idfg₄) (substWk_disp uHomSeq[0] (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂)
        (Category.assoc _ _ _)).symm).trans (Category.assoc _ _ _)
    rwa [heq] at h
  have hinv₁_hap_p : inv₁_happly_p₄₂ happly₄ happly₄_tp ∈ I.ofTerm Γ₄₂Id 0
      (.app 0 (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (.bvar 2)
        (.app 0 (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          (((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by get_elem_tactic, d₄₂Id ≫ inv₁₄₂, hinv₁₄₂Id,
      happly_p₄₂ happly₄ happly₄_tp, hhap_p, d₄₂Id ≫ H₄₂, happly_p₄₂_tp happly₄ happly₄_tp,
      uHomSeq[0].substWk (d₄₂Id ≫ σ₄₂) H₄ (d₄₂Id ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅, hIdfg₄₂Id_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (d₄₂Id ≫ ·) inv₁₄₂_tp).trans
          ((Category.assoc _ _ _).symm.trans
            ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂Id ≫ σ₄₂) H₄ (Category.assoc _ _ _) K₅).symm)),
      rfl⟩
  let S₁Body : Γ₄₂Id.1 ⟶ uHomSeq[0].Ty :=
    (uHomSeq.idIntro 0).Id (inv₁_happly_p₄₂ happly₄ happly₄_tp) p₄₂Id
      (inv₁_happly_p₄₂_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp Idfg₄₂)
  have hS₁Body : S₁Body ∈ I.ofType Γ₄₂Id 0
      (.Id (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
        (.app 0 (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          (.bvar 2)
          (.app 0 (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
            (((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 0)))
        (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨d₄₂Id ≫ Idfg₄₂, hIdfg₄₂Id,
      inv₁_happly_p₄₂ happly₄ happly₄_tp, hinv₁_hap_p, p₄₂Id, hp₄₂Id,
      inv₁_happly_p₄₂_tp happly₄ happly₄_tp, uHomSeq[0].var_tp Idfg₄₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Idfg₄₂, hIdfg₄₂, S₁Body, hS₁Body, rfl⟩

private lemma S₂Ty_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {happlyE : SynthLean.Expr χ}
    {happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm}
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (hIdfg₄₂ : Idfg₄₂ ∈ I.ofType Γ₄₂ 0 (((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
    (hH₄₂ : H₄₂ ∈ I.ofType Γ₄₂ 0 (((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
    (hhap₄₂ : σ₄₂ ≫ happly₄ ∈ I.ofTerm Γ₄₂ 0 ((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
    (hinv₂₄₂ : inv₂₄₂ ∈ I.ofTerm Γ₄₂ 0 (.bvar 0)) :
    S₂Ty happly₄ happly₄_tp ∈ I.ofType Γ₄₂ 0
      (let wk := SynthLean.Expr.wk (χ := χ)
       let Idfg₄₂E := ((IdfgExpr4 χ).subst wk).subst wk
       let H₄₂E := ((HExpr4 χ).subst wk).subst wk
       let hap₄₂E := (happlyE.subst wk).subst wk
       .pi 0 0 H₄₂E
         (.Id (H₄₂E.subst wk)
           (.app 0 ((H₄₂E.subst wk).subst wk) (hap₄₂E.subst wk)
             (.app 0 ((Idfg₄₂E.subst wk).subst wk) (.bvar 1) (.bvar 0)))
           (.bvar 0))) := by
  have hIdfg₄₂H : d₄₂H ≫ Idfg₄₂ ∈ I.ofType Γ₄₂H 0 _ :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := H₄₂) hIdfg₄₂
  have hH₄₂H : d₄₂H ≫ H₄₂ ∈ I.ofType Γ₄₂H 0 _ :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := H₄₂) hH₄₂
  have hhap₄₂H : (d₄₂H ≫ σ₄₂) ≫ happly₄ ∈ I.ofTerm Γ₄₂H 0 _ :=
    (Category.assoc d₄₂H σ₄₂ happly₄).symm ▸ I.mem_ofTerm_wk (l' := 0) (by get_elem_tactic) (X := H₄₂) hhap₄₂
  have hk₄₂H : k₄₂H ∈ I.ofTerm Γ₄₂H 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) H₄₂
  have hinv₂₄₂H : d₄₂H ≫ inv₂₄₂ ∈ I.ofTerm Γ₄₂H 0 (.bvar 1) :=
    mem_ofTerm_bvar_succ I (by get_elem_tactic) H₄₂ hinv₂₄₂
  have hIdfg₄₂H_wk : uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅ ∈
      I.ofType (Γ₄₂H.snoc (by get_elem_tactic) (d₄₂H ≫ H₄₂)) 0
        (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := d₄₂H ≫ H₄₂) hIdfg₄₂H
    have heq : uHomSeq[0].disp (d₄₂H ≫ H₄₂) ≫ d₄₂H ≫ Idfg₄₂ =
        uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅ := by
      rw [K₅_eq_disp_Idfg₄]
      dsimp only [Idfg₄₂]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ Idfg₄) (substWk_disp uHomSeq[0] (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂)
        (Category.assoc _ _ _)).symm).trans (Category.assoc _ _ _)
    rwa [heq] at h
  have hinv₂_k : inv₂_k₄₂ ∈ I.ofTerm Γ₄₂H 0
      (.app 0 (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (.bvar 1) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨by get_elem_tactic, d₄₂H ≫ inv₂₄₂, hinv₂₄₂H,
      k₄₂H, hk₄₂H, d₄₂H ≫ H₄₂, uHomSeq[0].var_tp H₄₂,
      uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) H₄ (d₄₂H ≫ H₄₂) (Category.assoc _ _ _) ≫ K₅, hIdfg₄₂H_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (d₄₂H ≫ ·) inv₂₄₂_tp).trans
          ((Category.assoc _ _ _).symm.trans
            ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂H ≫ σ₄₂) H₄ (Category.assoc _ _ _) K₅).symm)),
      rfl⟩
  have hH₄₂H_wk : uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId ∈
      I.ofType (Γ₄₂H.snoc (by get_elem_tactic) (d₄₂H ≫ Idfg₄₂)) 0
        (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := d₄₂H ≫ Idfg₄₂) hH₄₂H
    have heq : uHomSeq[0].disp (d₄₂H ≫ Idfg₄₂) ≫ d₄₂H ≫ H₄₂ =
        uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId := by
      dsimp only [HId, H₄₂]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ H₄) (substWk_disp uHomSeq[0] (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂)
        (Category.assoc _ _ _)).symm).trans (Category.assoc _ _ _)
    rwa [heq] at h
  have hhap_inv₂_k : happly_inv₂_k₄₂ happly₄ happly₄_tp ∈ I.ofTerm Γ₄₂H 0
      (.app 0 (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
        (.app 0 (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          (.bvar 1) (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by get_elem_tactic, (d₄₂H ≫ σ₄₂) ≫ happly₄, hhap₄₂H,
      inv₂_k₄₂, hinv₂_k, d₄₂H ≫ Idfg₄₂, inv₂_k₄₂_tp,
      uHomSeq[0].substWk (d₄₂H ≫ σ₄₂) Idfg₄ (d₄₂H ≫ Idfg₄₂) (Category.assoc _ _ _) ≫ HId, hH₄₂H_wk,
      (Category.assoc _ _ _).trans
        ((congrArg ((d₄₂H ≫ σ₄₂) ≫ ·) happly₄_tp).trans
          ((uHomSeq.polyPi 0 0).Pi_comp (d₄₂H ≫ σ₄₂) Idfg₄ (Category.assoc _ _ _) HId).symm),
      rfl⟩
  let S₂Body : Γ₄₂H.1 ⟶ uHomSeq[0].Ty :=
    (uHomSeq.idIntro 0).Id (happly_inv₂_k₄₂ happly₄ happly₄_tp) k₄₂H
      (happly_inv₂_k₄₂_tp happly₄ happly₄_tp) (uHomSeq[0].var_tp H₄₂)
  have hS₂Body : S₂Body ∈ I.ofType Γ₄₂H 0
      (.Id (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk))
        (.app 0 (((((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          (((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
          (.app 0 (((((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
            (.bvar 1) (.bvar 0)))
        (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨d₄₂H ≫ H₄₂, hH₄₂H,
      happly_inv₂_k₄₂ happly₄ happly₄_tp, hhap_inv₂_k, k₄₂H, hk₄₂H,
      happly_inv₂_k₄₂_tp happly₄ happly₄_tp, uHomSeq[0].var_tp H₄₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, H₄₂, hH₄₂, S₂Body, hS₂Body, rfl⟩

/-- `funext₀₀T₀ happly₄ happly₄_tp` is the interpretation of `funext₀₀Expr happlyE`. -/
theorem funext₀₀T₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq)
    {happlyE : SynthLean.Expr χ}
    {happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm}
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄)
    (hhap : happly₄ ∈ I.ofTerm Γ₄ 0 happlyE) :
    funext₀₀T₀ happly₄ happly₄_tp ∈ I.ofType Γ₀ 1 (funext₀₀Expr happlyE) := by
  have hH₄ : H₄ ∈ I.ofType Γ₄ 0 (HExpr4 χ) := H₄_mem_ofType I
  have hIdfg₄ : Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := Idfg₄_mem_ofType I
  have hT₄ : T₄ ∈ I.ofType Γ₄ 0 (InvTyExpr4 χ) := T₄_mem_ofType I
  have hT₄₁ : T₄₁ ∈ I.ofType Γ₄₁ 0 ((InvTyExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := T₄) hT₄
  have hIdfg₄₁ := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := T₄) hIdfg₄
  have hIdfg₄₂ : Idfg₄₂ ∈ I.ofType Γ₄₂ 0 (((IdfgExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    dsimp only [Idfg₄₂, σ₄₂]
    rw [Category.assoc]
    exact I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := T₄₁) hIdfg₄₁
  have hH₄₁ := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := T₄) hH₄
  have hH₄₂ : H₄₂ ∈ I.ofType Γ₄₂ 0 (((HExpr4 χ).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    dsimp only [H₄₂, σ₄₂]
    rw [Category.assoc]
    exact I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := T₄₁) hH₄₁
  have hhap₄₁ := I.mem_ofTerm_wk (l' := 0) (by get_elem_tactic) (X := T₄) hhap
  have hhap₄₂ : σ₄₂ ≫ happly₄ ∈ I.ofTerm Γ₄₂ 0 ((happlyE.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
    dsimp only [σ₄₂]
    rw [Category.assoc]
    exact I.mem_ofTerm_wk (l' := 0) (by get_elem_tactic) (X := T₄₁) hhap₄₁
  have hinv₁₄₁ : inv₁₄₁ ∈ I.ofTerm Γ₄₁ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) T₄
  have hinv₁₄₂ : inv₁₄₂ ∈ I.ofTerm Γ₄₂ 0 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) T₄₁ hinv₁₄₁
  have hinv₂₄₂ : inv₂₄₂ ∈ I.ofTerm Γ₄₂ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) T₄₁
  have hS₁ := S₁Ty_mem_ofType I happly₄_tp hIdfg₄₂ hH₄₂ hhap₄₂ hinv₁₄₂
  have hS₂ := S₂Ty_mem_ofType I happly₄_tp hIdfg₄₂ hH₄₂ hhap₄₂ hinv₂₄₂
  have hS₂' := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := S₁Ty happly₄ happly₄_tp) hS₂
  have hSig₃ : Sig₃Ty happly₄ happly₄_tp ∈ I.ofType Γ₄₂ 0 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, S₁Ty happly₄ happly₄_tp, hS₁, _, hS₂', rfl⟩
  have hSig₂ : Sig₂Ty happly₄ happly₄_tp ∈ I.ofType Γ₄₁ 0 _ :=
    I.mem_ofType_sigma.2 ⟨rfl, T₄₁, hT₄₁, Sig₃Ty happly₄ happly₄_tp, hSig₃, rfl⟩
  have hSig₁ : isEquivTy happly₄ happly₄_tp ∈ I.ofType Γ₄ 0 (isEquivExpr4 happlyE) :=
    I.mem_ofType_sigma.2 ⟨rfl, T₄, hT₄, Sig₂Ty happly₄ happly₄_tp, hSig₂, rfl⟩
  exact wrapPi4_mem_ofType I hSig₁

/-! ### Extracting `happly₄` and `happly₄_refl` from a closed `hSem` (e.g. `HoTT0.happly`) -/

def happlyT₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi HapplyTy₄
def happlyT₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi happlyT₃
def happlyT₁ : Γ₁.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0).Pi happlyT₂
def happlyT₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 1).Pi happlyT₁

theorem happlyT₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    happlyT₀ ∈ I.ofType Γ₀ 1 (happlyT₀Expr χ) := by
  have hIdfg₄ : Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := Idfg₄_mem_ofType I
  have hH₄ : H₄ ∈ I.ofType Γ₄ 0 (HExpr4 χ) := H₄_mem_ofType I
  have hHId : HId ∈ I.ofType Γ₄Id 0 ((HExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idfg₄) hH₄
  have hHap : HapplyTy₄ ∈ I.ofType Γ₄ 0 (HapplyTyExpr4 χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Idfg₄, hIdfg₄, HId, hHId, rfl⟩
  exact wrapPi4_mem_ofType I hHap

/-- Un-lambda a closed `hSem : Γ₀ ⟶ uHomSeq[1].Tm` of type `happlyT₀` four times to `Γ₄`. -/
def happly₄OfClosed (hSem : Γ₀.1 ⟶ uHomSeq[1].Tm)
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀) : Γ₄.1 ⟶ uHomSeq[0].Tm :=
  let h₁ := (uHomSeq.polyPi 1 1).unLam happlyT₁ hSem hSem_tp
  let h₂ := (uHomSeq.polyPi 1 0).unLam happlyT₂ h₁ ((uHomSeq.polyPi 1 1).unLam_tp ..)
  let h₃ := (uHomSeq.polyPi 0 0).unLam happlyT₃ h₂ ((uHomSeq.polyPi 1 0).unLam_tp ..)
  (uHomSeq.polyPi 0 0).unLam HapplyTy₄ h₃ ((uHomSeq.polyPi 0 0).unLam_tp ..)

lemma happly₄OfClosed_tp (hSem : Γ₀.1 ⟶ uHomSeq[1].Tm)
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀) :
    happly₄OfClosed hSem hSem_tp ≫ uHomSeq[0].tp = HapplyTy₄ :=
  (uHomSeq.polyPi 0 0).unLam_tp ..

/-- Closed expression `fun A B f => hVal A B f f (refl f)` and `fun A B f a => refl (f a)`. -/
def happlyT₃Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 0 0 (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) (HapplyTyExpr4 χ)

def happlyT₂Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) (happlyT₃Expr χ)

def happlyT₁Expr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (happlyT₂Expr χ)

/-- Apply a closed `hVal` (weakened to `Γ₄`) to `A, B, f, g` (`bvar 3, 2, 1, 0`). -/
def happlyApp4Expr {χ : Type*} (hVal : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let h1 := SynthLean.Expr.app 1 ((happlyT₁Expr χ).subst (SynthLean.Expr.up wk)) (hVal.subst wk) (.bvar 0)
  let h2 := SynthLean.Expr.app 1 ((happlyT₂Expr χ).subst (SynthLean.Expr.up wk)) (h1.subst wk) (.bvar 0)
  let h3 := SynthLean.Expr.app 0 ((happlyT₃Expr χ).subst (SynthLean.Expr.up wk)) (h2.subst wk) (.bvar 0)
  SynthLean.Expr.app 0 ((HapplyTyExpr4 χ).subst (SynthLean.Expr.up wk)) (h3.subst wk) (.bvar 0)

/-- `happly₄OfClosed hSem hSem_tp` is the interpretation of `happlyApp4Expr hVal` over `Γ₄`. -/
theorem happly₄OfClosed_mem {χ : Type*} (I : Interpretation χ uHomSeq)
    {hVal : SynthLean.Expr χ} {hSem : Γ₀.1 ⟶ uHomSeq[1].Tm}
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀)
    (hSem_mem : hSem ∈ I.ofTerm Γ₀ 1 hVal) :
    happly₄OfClosed hSem hSem_tp ∈ I.ofTerm Γ₄ 0 (happlyApp4Expr hVal) := by
  have hIdfg₄ : Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := Idfg₄_mem_ofType I
  have hH₄ : H₄ ∈ I.ofType Γ₄ 0 (HExpr4 χ) := H₄_mem_ofType I
  have hHId : HId ∈ I.ofType Γ₄Id 0 ((HExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idfg₄) hH₄
  have hHap : HapplyTy₄ ∈ I.ofType Γ₄ 0 (HapplyTyExpr4 χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Idfg₄, hIdfg₄, HId, hHId, rfl⟩
  have hPiB₂ := PiB₂_mem_ofType I
  have hPiB₃ : PiB₃ ∈ I.ofType Γ₃ 0
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₂) hPiB₂
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hT₃ : happlyT₃ ∈ I.ofType Γ₃ 0 (happlyT₃Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, HapplyTy₄, hHap, rfl⟩
  have hT₂ : happlyT₂ ∈ I.ofType Γ₂ 0 (happlyT₂Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, happlyT₃, hT₃, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, U₁A, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, rfl⟩
  have hT₁ : happlyT₁ ∈ I.ofType Γ₁ 1 (happlyT₁Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, happlyT₂, hT₂, rfl⟩
  have h1 := unLam_mem_ofTerm_app I (l := 1) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) hSem_tp hSem_mem hT₁
  have h2 := unLam_mem_ofTerm_app I (l := 1) (l' := 0) (by get_elem_tactic) (by get_elem_tactic)
    ((uHomSeq.polyPi 1 1).unLam_tp ..) h1 hT₂
  have h3 := unLam_mem_ofTerm_app I (l := 0) (l' := 0) (by get_elem_tactic) (by get_elem_tactic)
    ((uHomSeq.polyPi 1 0).unLam_tp ..) h2 hT₃
  exact unLam_mem_ofTerm_app I (l := 0) (l' := 0) (by get_elem_tactic) (by get_elem_tactic)
    ((uHomSeq.polyPi 0 0).unLam_tp ..) h3 hHap

/-! ### Closed `happly_refl` bridge: reduces `reflF₃ ≫ hpId = rfl_uf₃` to a closed `EqTm` -/

/-- Closed expression `fun (A : Type) (B : A → Type) (f : ∀ a, B a) => hVal A B f f (refl f)`. -/
def happlyReflClosedExpr {χ : Type*} (hVal : SynthLean.Expr χ) : SynthLean.Expr χ :=
  let wk := SynthLean.Expr.wk (χ := χ)
  let h1 := SynthLean.Expr.app 1 ((happlyT₁Expr χ).subst (SynthLean.Expr.up wk)) (hVal.subst wk) (.bvar 0)
  let h2 := SynthLean.Expr.app 1 ((happlyT₂Expr χ).subst (SynthLean.Expr.up wk)) (h1.subst wk) (.bvar 0)
  let h3 := SynthLean.Expr.app 0 ((happlyT₃Expr χ).subst (SynthLean.Expr.up wk)) (h2.subst wk) (.bvar 0)
  let h3f := SynthLean.Expr.app 0 (HapplyTyExpr4 χ) h3 (.bvar 0)
  let H3 := (HExpr4 χ).subst (SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0))
  let body := SynthLean.Expr.app 0 (H3.subst wk) h3f (.refl (.bvar 0))
  .lam 1 1 (.univ 0) <|
    .lam 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) <|
      .lam 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) <|
        body

/-- Closed expression `fun (A : Type) (B : A → Type) (f : ∀ a, B a) (a : A) => refl (f a)`. -/
def rflUf₃ClosedExpr (χ : Type*) : SynthLean.Expr χ :=
  .lam 1 1 (.univ 0) <|
    .lam 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) <|
      .lam 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) <|
        .lam 0 0 (.el (.bvar 2)) <|
          .refl (.app 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (.bvar 1) (.bvar 0))

/-- Closed type `∀ (A : Type) (B : A → Type) (f : ∀ a, B a), ∀ a, Id (f a) (f a)`. -/
def H₃ClosedExpr (χ : Type*) : SynthLean.Expr χ :=
  let H3 := (HExpr4 χ).subst (SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0))
  .pi 1 1 (.univ 0) <|
    .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) <|
      .pi 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) <|
        H3

private def wrapLam3 (t₃ : Γ₃.1 ⟶ uHomSeq[0].Tm) (ht₃ : t₃ ≫ uHomSeq[0].tp = H₃) :
    Γ₀.1 ⟶ uHomSeq[1].Tm :=
  let t₂ := (uHomSeq.polyPi 0 0).lam H₃ t₃ ht₃
  let t₁ := (uHomSeq.polyPi 1 0).lam ((uHomSeq.polyPi 0 0).Pi H₃) t₂ ((uHomSeq.polyPi 0 0).lam_tp ..)
  (uHomSeq.polyPi 1 1).lam ((uHomSeq.polyPi 1 0).Pi ((uHomSeq.polyPi 0 0).Pi H₃)) t₁
    ((uHomSeq.polyPi 1 0).lam_tp ..)

private lemma polyPi_lam_eq_rfl {U V W : Model.UnstructuredUniverse Ctx.{4}}
    (P : PolymorphicPi U V W) {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty}
    {B : U.ext A ⟶ V.Ty} (b : U.ext A ⟶ V.Tm) (hb : b ≫ V.tp = B) :
    P.lam B b hb = P.lam (b ≫ V.tp) b rfl := by
  subst hb; rfl

private lemma unLam_congr {U V W : Model.UnstructuredUniverse Ctx.{4}}
    (P : PolymorphicPi U V W) {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} {B : U.ext A ⟶ V.Ty}
    {f g : Γ ⟶ W.Tm} (hf : f ≫ W.tp = P.Pi B) (hg : g ≫ W.tp = P.Pi B) (h : f = g) :
    P.unLam B f hf = P.unLam B g hg := by
  subst h; rfl

private lemma wrapLam3_injective {t₃ t₃' : Γ₃.1 ⟶ uHomSeq[0].Tm}
    (ht₃ : t₃ ≫ uHomSeq[0].tp = H₃) (ht₃' : t₃' ≫ uHomSeq[0].tp = H₃)
    (heq : wrapLam3 t₃ ht₃ = wrapLam3 t₃' ht₃') : t₃ = t₃' := by
  have h1 := unLam_congr (uHomSeq.polyPi 1 1)
    ((uHomSeq.polyPi 1 1).lam_tp ((uHomSeq.polyPi 1 0).Pi ((uHomSeq.polyPi 0 0).Pi H₃)) _ _)
    ((uHomSeq.polyPi 1 1).lam_tp ((uHomSeq.polyPi 1 0).Pi ((uHomSeq.polyPi 0 0).Pi H₃)) _ _) heq
  have h1' : (uHomSeq.polyPi 1 0).lam ((uHomSeq.polyPi 0 0).Pi H₃)
        ((uHomSeq.polyPi 0 0).lam H₃ t₃ ht₃) ((uHomSeq.polyPi 0 0).lam_tp ..) =
      (uHomSeq.polyPi 1 0).lam ((uHomSeq.polyPi 0 0).Pi H₃)
        ((uHomSeq.polyPi 0 0).lam H₃ t₃' ht₃') ((uHomSeq.polyPi 0 0).lam_tp ..) :=
    (PolymorphicPi.unLam_lam ..).symm.trans (h1.trans (PolymorphicPi.unLam_lam ..))
  have h2 := unLam_congr (uHomSeq.polyPi 1 0)
    ((uHomSeq.polyPi 1 0).lam_tp ((uHomSeq.polyPi 0 0).Pi H₃) _ _)
    ((uHomSeq.polyPi 1 0).lam_tp ((uHomSeq.polyPi 0 0).Pi H₃) _ _) h1'
  have h2' : (uHomSeq.polyPi 0 0).lam H₃ t₃ ht₃ = (uHomSeq.polyPi 0 0).lam H₃ t₃' ht₃' :=
    (PolymorphicPi.unLam_lam ..).symm.trans (h2.trans (PolymorphicPi.unLam_lam ..))
  have h3 := unLam_congr (uHomSeq.polyPi 0 0)
    ((uHomSeq.polyPi 0 0).lam_tp H₃ t₃ ht₃)
    ((uHomSeq.polyPi 0 0).lam_tp H₃ t₃' ht₃') h2'
  exact (PolymorphicPi.unLam_lam ..).symm.trans (h3.trans (PolymorphicPi.unLam_lam ..))

private lemma wrapLam3_mem_ofTerm {χ : Type*} (I : Interpretation χ uHomSeq)
    {t₃ : Γ₃.1 ⟶ uHomSeq[0].Tm} (ht₃ : t₃ ≫ uHomSeq[0].tp = H₃)
    {e₃ : SynthLean.Expr χ} (he₃ : t₃ ∈ I.ofTerm Γ₃ 0 e₃) :
    wrapLam3 t₃ ht₃ ∈ I.ofTerm Γ₀ 1
      (.lam 1 1 (.univ 0) (.lam 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0))
        (.lam 0 0 (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) e₃))) := by
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, U₁A, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, rfl⟩
  have hPiB₂ := PiB₂_mem_ofType I
  refine I.mem_ofTerm_lam.2 ⟨rfl, A₀, hA₀, _, ?_, polyPi_lam_eq_rfl (uHomSeq.polyPi 1 1) _ _⟩
  refine I.mem_ofTerm_lam.2 ⟨rfl, Bty₁, hBty₁, _, ?_, polyPi_lam_eq_rfl (uHomSeq.polyPi 1 0) _ _⟩
  exact I.mem_ofTerm_lam.2 ⟨rfl, PiB₂, hPiB₂, t₃, he₃, polyPi_lam_eq_rfl (uHomSeq.polyPi 0 0) t₃ ht₃⟩

private lemma idIntro_refl_eq_rfl {U : Model.UnstructuredUniverse Ctx.{4}}
    (IdI : PolymorphicIdIntro U U) {Γ : Ctx.{4}} {A : Γ ⟶ U.Ty} (t : Γ ⟶ U.Tm) (ht : t ≫ U.tp = A) :
    IdI.refl t ht = IdI.refl t rfl := by
  subst ht; rfl

private lemma rfl_uf₃_mem_ofTerm {χ : Type*} (I : Interpretation χ uHomSeq) :
    rfl_uf₃ ∈ I.ofTerm Γ₃ 0
      (.lam 0 0 (.el (.bvar 2))
        (.refl (.app 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (.bvar 1) (.bvar 0)))) := by
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hv₂ : d₂ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := mem_ofTerm_bvar_succ I (by get_elem_tactic) Bty₁ hv₁
  have hv₃ : d₃ ≫ d₂ ≫ vA₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := mem_ofTerm_bvar_succ I (by get_elem_tactic) PiB₂ hv₂
  have hA₃ : A₃ ∈ I.ofType Γ₃ 0 (.el (.bvar 2)) := by
    have hv₃' : (d₃ ≫ d₂) ≫ vA₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := by
      rw [Category.assoc]; exact hv₃
    have h := mem_ofType_el_bvar I (σ := d₃ ≫ d₂) hv₃'
    dsimp only [A₃, A₂]; rw [← Category.assoc]; exact h
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) Bty₁
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  have ha₃A : uHomSeq[0].var A₃ ∈ I.ofTerm Γ₃A 0 (.bvar 0) :=
    mem_ofTerm_bvar_zero I (by get_elem_tactic) A₃
  have hB₃ : B₃ ∈ I.ofType Γ₃A 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) := by
    have hsb : ∃ hsb : I.CSb Γ₃A Γ₂A (uHomSeq[0].substWk d₃ A₂ A₃ rfl) false,
        hsb.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
      let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ₂) (by get_elem_tactic) PiB₂ false
      let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk (by get_elem_tactic) A₃ false) hwk
      let hsn := Interpretation.CSb.snoc' hwk2 (by get_elem_tactic) A₂ (.bvar 0)
        (fun _ => ⟨0, rfl⟩) ((uHomSeq[0].var_tp A₃).trans (Category.assoc _ _ _).symm) ha₃A
      have heq : uHomSeq[0].substCons (uHomSeq[0].disp A₃ ≫ d₃) A₂ (uHomSeq[0].var A₃)
          ((uHomSeq[0].var_tp A₃).trans (Category.assoc _ _ _).symm) =
          uHomSeq[0].substWk d₃ A₂ A₃ rfl := by
        apply (uHomSeq[0].disp_pullback A₂).hom_ext
        · rw [substCons_var, substWk_var]
        · rw [substCons_disp, substWk_disp]
      cases heq
      refine ⟨hsn, ?_⟩
      funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)
    obtain ⟨hsb, hsb_eq⟩ := hsb
    have hB₂ : B₂ ∈ I.ofType Γ₂A 0 (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) := by
      have hb₂ : b₂ ∈ I.ofTerm Γ₂A 1 (.app 0 (.univ 0) (.bvar 1) (.bvar 0)) := by
        have h := unLam_mem_ofTerm_app I (l := 0) (l' := 1) (by get_elem_tactic) (by get_elem_tactic)
          vB₂_tp hvB₂ (I.mem_ofType_univ.2 ⟨rfl, rfl⟩)
        have he : SynthLean.Expr.app 0
            ((SynthLean.Expr.univ (χ := χ) 0).subst (SynthLean.Expr.up SynthLean.Expr.wk))
            ((SynthLean.Expr.bvar 0).subst SynthLean.Expr.wk) (.bvar 0) =
            .app 0 (.univ 0) (.bvar 1) (.bvar 0) := rfl
        rwa [he] at h
      exact I.mem_ofType_el.2 ⟨by get_elem_tactic, b₂, hb₂, b₂_tp, rfl⟩
    have h := (I.mem_ofType_ofTerm_subst (by get_elem_tactic) hsb hsb_eq).1 hB₂
    have he : SynthLean.Expr.subst (SynthLean.Expr.up SynthLean.Expr.wk)
        (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0))) =
        (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up_eq_snoc, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.comp]
      rfl
    rwa [he] at h
  have huf₃ : uf₃ ∈ I.ofTerm Γ₃A 0 (.app 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (.bvar 1) (.bvar 0)) := by
    have h := unLam_mem_ofTerm_app I (l := 0) (l' := 0) (by get_elem_tactic) (by get_elem_tactic)
      f₃_tp' hf₃ hB₃
    have he : SynthLean.Expr.app 0
        ((SynthLean.Expr.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))).subst (SynthLean.Expr.up SynthLean.Expr.wk))
        ((SynthLean.Expr.bvar 0).subst SynthLean.Expr.wk) (.bvar 0) =
        (.app 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) (.bvar 1) (.bvar 0) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up_eq_snoc, SynthLean.Expr.wk,
        SynthLean.Expr.snoc, SynthLean.Expr.comp]
      rfl
    rwa [he] at h
  exact I.mem_ofTerm_lam.2 ⟨rfl, A₃, hA₃, (uHomSeq.idIntro 0).refl uf₃ uf₃_tp,
    I.mem_ofTerm_refl.2 ⟨uf₃, huf₃, idIntro_refl_eq_rfl (uHomSeq.idIntro 0) uf₃ uf₃_tp⟩,
    polyPi_lam_eq_rfl (uHomSeq.polyPi 0 0) ((uHomSeq.idIntro 0).refl uf₃ uf₃_tp)
      ((uHomSeq.idIntro 0).refl_tp uf₃ uf₃_tp)⟩

private lemma app_secF₃_refl_eq_reflF₃_hpId (happly₄ : Γ₄.1 ⟶ uHomSeq[0].Tm)
    (happly₄_tp : happly₄ ≫ uHomSeq[0].tp = HapplyTy₄) :
    (uHomSeq.polyPi 0 0).app
      (uHomSeq[0].substWk secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl ≫ HId)
      (secF₃ ≫ happly₄)
      ((Category.assoc _ _ _).trans
        ((congrArg (secF₃ ≫ ·) happly₄_tp).trans
          ((uHomSeq.polyPi 0 0).Pi_comp secF₃ Idfg₄ rfl HId).symm))
      ((uHomSeq.idIntro 0).refl f₃ f₃_tp)
      (((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp).trans secF₃_comp_Idfg₄.symm) =
    reflF₃ ≫ hpId happly₄ happly₄_tp := by
  dsimp only [PolymorphicPi.app, hpId]
  have hsec : uHomSeq[0].sec (secF₃ ≫ Idfg₄) ((uHomSeq.idIntro 0).refl f₃ f₃_tp)
      (((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp).trans secF₃_comp_Idfg₄.symm) ≫
      uHomSeq[0].substWk secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl = reflF₃ := by
    apply (uHomSeq[0].disp_pullback Idfg₄).hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_var uHomSeq[0] secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl)).trans
          ((sec_var uHomSeq[0] (secF₃ ≫ Idfg₄) _ _).trans reflF₃_comp_pId.symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (substWk_disp uHomSeq[0] secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ secF₃) (sec_disp uHomSeq[0] (secF₃ ≫ Idfg₄) _ _)).trans
              ((Category.id_comp _).trans reflF₃_comp_dId.symm))))
  exact (congrArg (uHomSeq[0].sec (secF₃ ≫ Idfg₄) ((uHomSeq.idIntro 0).refl f₃ f₃_tp)
        (((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp).trans secF₃_comp_Idfg₄.symm) ≫ ·)
      ((uHomSeq.polyPi 0 0).unLam_comp (B := HId) secF₃ rfl happly₄ happly₄_tp)).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (uHomSeq.polyPi 0 0).unLam HId happly₄ happly₄_tp) hsec))

/-- If `happlyReflClosedExpr hVal` and `rflUf₃ClosedExpr` have the same interpretation in `I`,
then `reflF₃ ≫ hpId (happly₄OfClosed hSem hSem_tp) _ = rfl_uf₃`. -/
theorem reflF₃_comp_hpId_of_closed_eq {χ : Type*} (I : Interpretation χ uHomSeq)
    {hVal : SynthLean.Expr χ} {hSem : Γ₀.1 ⟶ uHomSeq[1].Tm}
    (hSem_tp : hSem ≫ uHomSeq[1].tp = happlyT₀)
    (hSem_mem : hSem ∈ I.ofTerm Γ₀ 1 hVal)
    (heq : I.ofTerm Γ₀ 1 (happlyReflClosedExpr hVal) = I.ofTerm Γ₀ 1 (rflUf₃ClosedExpr χ)) :
    reflF₃ ≫ hpId (happly₄OfClosed hSem hSem_tp) (happly₄OfClosed_tp hSem hSem_tp) = rfl_uf₃ := by
  have hLHS_tp : (reflF₃ ≫ hpId (happly₄OfClosed hSem hSem_tp) (happly₄OfClosed_tp hSem hSem_tp)) ≫
      uHomSeq[0].tp = H₃ :=
    (Category.assoc _ _ _).trans
      ((congrArg (reflF₃ ≫ ·) (hpId_tp _ _)).trans reflF₃_comp_HId)
  -- Show `wrapLam3 (reflF₃ ≫ hpId ...) ∈ I.ofTerm Γ₀ 1 (happlyReflClosedExpr hVal)`
  have hIdfg₄ : Idfg₄ ∈ I.ofType Γ₄ 0 (IdfgExpr4 χ) := Idfg₄_mem_ofType I
  have hH₄ : H₄ ∈ I.ofType Γ₄ 0 (HExpr4 χ) := H₄_mem_ofType I
  have hHId : HId ∈ I.ofType Γ₄Id 0 ((HExpr4 χ).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := Idfg₄) hH₄
  have hHap : HapplyTy₄ ∈ I.ofType Γ₄ 0 (HapplyTyExpr4 χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Idfg₄, hIdfg₄, HId, hHId, rfl⟩
  have hPiB₂ := PiB₂_mem_ofType I
  have hPiB₃ : PiB₃ ∈ I.ofType Γ₃ 0
      (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0)))) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := PiB₂) hPiB₂
    have he : SynthLean.Expr.subst SynthLean.Expr.wk
        (.pi 0 0 (.el (.bvar 1)) (.el (.app 0 (.univ 0) (.bvar 1) (.bvar 0)))) =
        (.pi 0 0 (.el (.bvar 2)) (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) : SynthLean.Expr χ) := by
      simp only [SynthLean.Expr.subst, SynthLean.Expr.up, SynthLean.Expr.wk, SynthLean.Expr.ofRen,
        SynthLean.Expr.snoc, SynthLean.Expr.rename, Function.comp_apply]
    rwa [he] at h
  have hT₃ : happlyT₃ ∈ I.ofType Γ₃ 0 (happlyT₃Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, PiB₃, hPiB₃, HapplyTy₄, hHap, rfl⟩
  have hT₂ : happlyT₂ ∈ I.ofType Γ₂ 0 (happlyT₂Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, PiB₂, hPiB₂, happlyT₃, hT₃, rfl⟩
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) A₀
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) :=
    I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, U₁A, I.mem_ofType_univ.2 ⟨rfl, rfl⟩, rfl⟩
  have hT₁ : happlyT₁ ∈ I.ofType Γ₁ 1 (happlyT₁Expr χ) :=
    I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, happlyT₂, hT₂, rfl⟩
  have h1 := unLam_mem_ofTerm_app I (l := 1) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) hSem_tp hSem_mem hT₁
  have h2 := unLam_mem_ofTerm_app I (l := 1) (l' := 0) (by get_elem_tactic) (by get_elem_tactic)
    ((uHomSeq.polyPi 1 1).unLam_tp ..) h1 hT₂
  have h3 := unLam_mem_ofTerm_app I (l := 0) (l' := 0) (by get_elem_tactic) (by get_elem_tactic)
    ((uHomSeq.polyPi 1 0).unLam_tp ..) h2 hT₃
  have hf₃ : f₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := mem_ofTerm_bvar_zero I (by get_elem_tactic) PiB₂
  -- `secF₃ ≫ happly₄OfClosed hSem hSem_tp ∈ I.ofTerm Γ₃ 0 h3f`
  have h3f_mem : secF₃ ≫ happly₄OfClosed hSem hSem_tp ∈ I.ofTerm Γ₃ 0 _ :=
    I.mem_ofTerm_app.2 ⟨by get_elem_tactic, _, h3, f₃, hf₃, PiB₃, f₃_tp, HapplyTy₄, hHap,
      ((uHomSeq.polyPi 0 0).unLam_tp ..), rfl⟩
  -- `H₃ ∈ I.ofType Γ₃ 0 H3` via CSb for `secF₃`
  have hsb_secF₃ : ∃ hsb : I.CSb Γ₃ Γ₄ secF₃ false,
      hsb.toSb = SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0) := by
    let hid := Interpretation.CSb.id (I := I) Γ₃ false
    let hsn := Interpretation.CSb.snoc' hid (by get_elem_tactic) PiB₃ (.bvar 0)
      (fun _ => ⟨0, rfl⟩) (f₃_tp.trans (Category.id_comp _).symm) hf₃
    have heq_sec : uHomSeq[0].substCons (𝟙 Γ₃.1) PiB₃ f₃ (f₃_tp.trans (Category.id_comp _).symm) = secF₃ := by
      apply (uHomSeq[0].disp_pullback PiB₃).hom_ext
      · rw [substCons_var, sec_var]
      · rw [substCons_disp, sec_disp]
    cases heq_sec
    exact ⟨hsn, rfl⟩
  obtain ⟨hsb3, hsb3_eq⟩ := hsb_secF₃
  have hH₃_mem : H₃ ∈ I.ofType Γ₃ 0 ((HExpr4 χ).subst (SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0))) := by
    have h := (I.mem_ofType_ofTerm_subst (by get_elem_tactic) hsb3 hsb3_eq).1 hH₄
    rwa [secF₃_comp_H₄] at h
  have hH₃_wk : uHomSeq[0].substWk secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl ≫ HId ∈
      I.ofType (Γ₃.snoc (by get_elem_tactic) (secF₃ ≫ Idfg₄)) 0
        (((HExpr4 χ).subst (SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0))).subst SynthLean.Expr.wk) := by
    have h := I.mem_ofType_wk (l' := 0) (by get_elem_tactic) (X := secF₃ ≫ Idfg₄) hH₃_mem
    have heq : uHomSeq[0].disp (secF₃ ≫ Idfg₄) ≫ H₃ =
        uHomSeq[0].substWk secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl ≫ HId := by
      rw [← secF₃_comp_H₄]
      dsimp only [HId]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ H₄) (substWk_disp uHomSeq[0] secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl).symm).trans
          (Category.assoc _ _ _))
    rwa [heq] at h
  have hrefl_mem : (uHomSeq.idIntro 0).refl f₃ f₃_tp ∈ I.ofTerm Γ₃ 0 (.refl (.bvar 0)) :=
    I.mem_ofTerm_refl.2 ⟨f₃, hf₃, idIntro_refl_eq_rfl (uHomSeq.idIntro 0) f₃ f₃_tp⟩
  let wk := SynthLean.Expr.wk (χ := χ)
  let h1E := SynthLean.Expr.app 1 ((happlyT₁Expr χ).subst (SynthLean.Expr.up wk)) (hVal.subst wk) (.bvar 0)
  let h2E := SynthLean.Expr.app 1 ((happlyT₂Expr χ).subst (SynthLean.Expr.up wk)) (h1E.subst wk) (.bvar 0)
  let h3E := SynthLean.Expr.app 0 ((happlyT₃Expr χ).subst (SynthLean.Expr.up wk)) (h2E.subst wk) (.bvar 0)
  let h3fE := SynthLean.Expr.app 0 (HapplyTyExpr4 χ) h3E (.bvar 0)
  let H3E := (HExpr4 χ).subst (SynthLean.Expr.snoc SynthLean.Expr.bvar (.bvar 0))
  have hLHS_mem3 : reflF₃ ≫ hpId (happly₄OfClosed hSem hSem_tp) (happly₄OfClosed_tp hSem hSem_tp) ∈
      I.ofTerm Γ₃ 0 (SynthLean.Expr.app 0 (H3E.subst wk) h3fE (.refl (.bvar 0))) :=
    I.mem_ofTerm_app.2 ⟨by get_elem_tactic, secF₃ ≫ happly₄OfClosed hSem hSem_tp, h3f_mem,
      (uHomSeq.idIntro 0).refl f₃ f₃_tp, hrefl_mem, secF₃ ≫ Idfg₄,
      ((uHomSeq.idIntro 0).refl_tp f₃ f₃_tp).trans secF₃_comp_Idfg₄.symm,
      uHomSeq[0].substWk secF₃ Idfg₄ (secF₃ ≫ Idfg₄) rfl ≫ HId, hH₃_wk,
      (Category.assoc _ _ _).trans
        ((congrArg (secF₃ ≫ ·) (happly₄OfClosed_tp hSem hSem_tp)).trans
          ((uHomSeq.polyPi 0 0).Pi_comp secF₃ Idfg₄ rfl HId).symm),
      (app_secF₃_refl_eq_reflF₃_hpId (happly₄OfClosed hSem hSem_tp) (happly₄OfClosed_tp hSem hSem_tp)).symm⟩
  have hLHS_closed := wrapLam3_mem_ofTerm I hLHS_tp hLHS_mem3
  have hRHS_closed := wrapLam3_mem_ofTerm I rfl_uf₃_tp (rfl_uf₃_mem_ofTerm I)
  have hclosed_eq : wrapLam3 (reflF₃ ≫ hpId (happly₄OfClosed hSem hSem_tp) (happly₄OfClosed_tp hSem hSem_tp)) hLHS_tp =
      wrapLam3 rfl_uf₃ rfl_uf₃_tp :=
    Part.mem_unique (heq ▸ hLHS_closed) hRHS_closed
  exact wrapLam3_injective hLHS_tp rfl_uf₃_tp hclosed_eq

end FunextEquivBridge

end GroupoidModel
